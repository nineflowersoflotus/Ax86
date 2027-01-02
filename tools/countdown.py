"""Untrusted proof search for descending word stores. Every hint, including
the candidate stride and back edge, must elaborate against the actual sites."""
def natural_loops(nodes, entry):
    pred = {p: set() for p in nodes}
    for p, i in nodes.items():
        for q in i["edges"]:
            if q in pred:
                pred[q].add(p)
    dom = {p: ({p} if p == entry else set(nodes)) for p in nodes}
    while True:
        old = dom.copy()
        for p in nodes:
            if p != entry and pred[p]:
                dom[p] = {p} | set.intersection(*(dom[q] for q in pred[p]))
        if dom == old:
            break
    loops = []
    for end, i in nodes.items():
        for header in i["edges"]:
            if header not in dom[end]:
                continue
            body, todo = {header}, [end]
            while todo:
                x = todo.pop()
                if x not in body:
                    body.add(x)
                    todo.extend(pred[x])
            exits = sorted({q for x in body for q in nodes[x]["edges"] if q not in body})
            loops.append(dict(header=header,latch=end,body=sorted(body),exits=exits))
    return loops


OPS = {"85d2":".testD","85c0":".testA","f6c201":".oddD","8d42ff":".leaPrev",
       "89c2":".copyA","4a":".decD","8d742600":"(.pad 0)","8d7600":"(.pad 0)",
       "2e8db42600000000":"(.pad 0)"}


def synthesize(report, fuel):
    nodes = {i["pc"]:i for i in report["instructions"]}
    entry = report["function"]
    loops = natural_loops(nodes,entry)
    if len(loops) != 1:
        raise ValueError("descending proof needs one natural loop with one latch")
    loop = loops[0]
    head = loop["header"]
    stride = sum(nodes[x]["hex"] in ("890481","891491") for x in loop["body"])
    if stride not in (1,2):
        raise ValueError("unsupported number of stores")
    # A bottom-tested loop needs a positive count. The paired store
    # candidate also requires even remaining length.
    needs = ([] if head == entry else ["n ≠ 0"]) + (["n &&& 1 = 0"] if stride == 2 else [])
    prop = "".join(f"{c} → " for c in needs)
    lines = ["set_option maxHeartbeats 4000000", "set_option maxRecDepth 4096",
             "theorem verified (s : State) (h : Pre s) : Total (Post s) s := by",
             f"  have loop : ∀ n a : Word32, {prop}Goal s target {head} n n a none := by",
             "    intro n", "    induction n using (measure BitVec.toNat).wf.induction with",
             "    | h n ih =>", "      intro a"+"".join(f" bound{x}" for x in range(len(needs)))]
    def emit(pc, depth, indent, in_loop, start=False):
        put = lambda x: lines.append(" "*indent+x)
        if pc == head and not start:
            put("refine forget ?_ ?_")
            put("· discharge_bv")
            put("apply "+("ih" if in_loop else "loop"))
            if in_loop:
                put("· change BitVec.toNat _ < BitVec.toNat n; apply BitVec.lt_def.mp; discharge_bv")
            for _ in needs:
                put("· discharge_bv")
            return
        if depth <= 0 or len(lines) > 4096:
            raise ValueError("proof expansion limit")
        i = nodes[pc]
        bs, size, edges = i["hex"], i["length"], i["edges"]
        arg = f"h site{pc}"
        at = f"member{pc} (by rfl)"
        if bs == "c3":
            put(f"refine finish {arg} {at} rfl ?_ ?_ <;> discharge_bv")
            return
        if bs[:2] in ("74","75"):
            put(f"refine fork {arg} {str(bs[:2]=='74').lower()} {at} {size} {i['delta']} rfl rfl ?_ ?_")
            for side in [1,0]:
                put(f"· intro branch{pc}")
                emit(edges[side],depth-1,indent+2,in_loop)
            return
        if bs[:2] == "eb":
            put(f"refine jump {arg} {at} {size} {i['delta']} rfl ?_")
        elif bs in ("890481","891491"):
            put(f"refine writeStep {arg} {str(bs=='890481').lower()} {at} {size} rfl ?_ ?_ ?_")
            put("· discharge_bv")
            put("· discharge_bv")
        else:
            op = OPS.get(bs)
            if bs.startswith("83ea"):
                op = f"(.subD {int.from_bytes(bytes.fromhex(bs[4:]),'little',signed=True) % 2**32})"
            if not op:
                raise ValueError("no transfer for "+bs)
            put(f"refine updateStep {arg} {op} {at} {size} rfl ?_")
        emit(edges[0],depth-1,indent,in_loop)
    emit(head,fuel,6,True,True)
    lines.append("  apply beginRun h")
    emit(entry,fuel,2,False)
    return lines


def call_summary(report, fuel):
    """Propose the registered ECX+1 callee. Lean checks every binding."""
    nodes = {i["pc"]:i for i in report["instructions"]}
    if fuel < 3:
        raise ValueError("insufficient call expansion depth")
    try:
        call = nodes[report["function"]]
        first, bump = (nodes[p] for p in call["edges"])
        last = nodes[first["edges"][0]]
        ret = nodes[bump["edges"][0]]
        op = {"40":".inc", "83c001":"(.add 1)", "81c001000000":"(.add 1)"}[bump["hex"]]
    except (KeyError, IndexError, ValueError):
        raise ValueError("no matching increment summary") from None
    path = [call,first,last,bump,ret]
    sites = " ".join(f"site{i['pc']}" for i in path)
    refs = " ".join(f"member{i['pc']}" for i in path)
    return ["theorem verified (s : State) (h : Pre s) : Total (Post s) s := by",
            f"  exact Examples.PairFamily.verify h {sites} {refs} {call['delta']} {bump['length']} {op}",
            "    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl"]


# Select constructors of the independent grammar. Only enabled for fully
# covered sites. In particular, do not concatenate across unvisited padding.
FIXED = {"85d2":"testEDX", "85c0":"testEAX", "8911":"storeEDX", "891491":"sibIndex",
         "890481":"sibEAX", "89c2":"copyEAX", "40":"incEAX", "4a":"decEDX", "c3":"ret"}
IMMEDIATE = {"74":"jz", "75":"jnz", "eb":"jmp", "e8":"nearCall",
             "8d41":"leaECX", "8d42":"leaEDX", "8d7426":"leaESIsib", "8d76":"leaESI",
             "2e8db426":"csLeaESI", "83c0":"addEAXi8", "83ea":"subEDXi8",
             "f6c2":"testDL", "833d":"cmpAbsolute8", "813d":"cmpAbsolute32"}


def encoding_proofs(instructions):
    if not 0 < len(instructions) <= 64:
        return []
    groups = []
    end = None
    for i in sorted(instructions, key=lambda x: x["pc"]):
        bs = i["hex"]
        if bs in FIXED:
            rule = "." + FIXED[bs]
        else:
            key = next((k for k in IMMEDIATE if bs.startswith(k)), None)
            if key is None:
                return []
            args = " ".join(map(str, bytes.fromhex(bs[len(key):])))
            rule = f"(.{IMMEDIATE[key]} {args})"
        if end != i["pc"]:
            groups.append([])
        groups[-1].append((bs, f"site{i['pc']}.packet", rule))
        end = i["pc"] + i["length"]
    lines = []
    for n, group in enumerate(groups):
        bs = list(bytes.fromhex("".join(row[0] for row in group)))
        packets = ",".join(row[1] for row in group)
        deriv = ".nil"
        for _, _, rule in reversed(group):
            deriv = f"(.integer {rule} {deriv})"
        lines += [f"theorem layout{n} : EncodedSequence {bs} [{packets}] :=", f"  {deriv}",
                  f"theorem decodeLayout{n} (tail : List Word8) :",
                  f"    decodeSequence {len(group)} ({bs} ++ tail) = .ok ([{packets}], tail) :=",
                  f"  layout{n}.correct tail"]
    return lines
