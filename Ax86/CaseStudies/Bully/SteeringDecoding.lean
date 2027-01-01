import Ax86.CaseStudies.Bully.SteeringBranch
import Ax86.Verification.EncodingSequence

namespace Ax86.CaseStudies.Bully.Steering

theorem forward_encoding : ∃ ps, EncodedSequence forward ps ∧ ps.length = 13 := by
  refine ⟨_, .floating (.loadESP 0x24)
    (.floating .fld1 (.floating .fsubrp1 (.floating .fmulp1
    (.floating (.fmul64abs 0x50 0x0d 0x90 0)
    (.floating (.storeESP 0x24) (.floating (.loadESP 0x24)
    (.floating .fabs (.floating (.storeESP 0x24)
    (.floating (.loadESP 0x24) (.floating (.storeESP 0x24)
    (.floating (.fildESP 0x20) (.integer (.jmp 0x61) .nil)))))))))))), rfl⟩

theorem backward_encoding : ∃ ps, EncodedSequence backward ps ∧ ps.length = 12 := by
  refine ⟨_, .floating (.loadESP 0x24)
    (.floating .fld1 (.floating .fsubrp1 (.floating .fmulp1
    (.floating (.fmul64abs 0xf8 0x16 0x93 0)
    (.floating (.storeESP 0x24) (.floating (.loadESP 0x24)
    (.floating .fabs (.floating (.storeESP 0x24)
    (.floating (.loadESP 0x24) (.floating (.storeESP 0x24)
    (.floating (.fildESP 0x20) .nil))))))))))), rfl⟩

theorem common_encoding : ∃ ps, EncodedSequence common ps ∧ ps.length = 4 :=
  ⟨_, .floating (.mulESP 0x24) (.integer (.addESPi8 0x10)
      (.floating (.addESP 0x6c) (.floating (.storeESP 0x6c) .nil))), rfl⟩

theorem select_encoding : ∃ ps, EncodedSequence selectCode ps ∧ ps.length = 9 :=
  ⟨_, .floating .fldz (.floating .fcom1 (.integer (.addESPi8 8)
    (.floating .fnstsw (.floating .fstp1 (.floating (.compESP 0x6c)
    (.integer (.testAH 5) (.floating .fnstsw (.integer (.jp 0x63) .nil)))))))), rfl⟩

theorem sign_encoding : ∃ ps, EncodedSequence signCode ps ∧ ps.length = 4 :=
  ⟨_, .integer (.testAH 0x41) (.integer (.movEBPESP 0x10)
    (.integer (.jz 8) (.integer (.movImmESP 0x10 1 0 0 0) .nil))), rfl⟩

theorem verified_block_decoding : ∀ code ∈ [forward, backward, common, selectCode, signCode],
    ∃ ps, EncodedSequence code ps ∧
      decodeSequence ps.length code = .ok (ps,[]) ∧
      (ps.map Packet.length).sum = code.length := by
  intro code h
  have existsCert : ∃ ps, EncodedSequence code ps := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨ps,e,_⟩ := forward_encoding; exact ⟨ps,e⟩
    · obtain ⟨ps,e,_⟩ := backward_encoding; exact ⟨ps,e⟩
    · obtain ⟨ps,e,_⟩ := common_encoding; exact ⟨ps,e⟩
    · obtain ⟨ps,e,_⟩ := select_encoding; exact ⟨ps,e⟩
    · obtain ⟨ps,e,_⟩ := sign_encoding; exact ⟨ps,e⟩
  obtain ⟨ps,e⟩ := existsCert
  exact ⟨ps,e,by simpa using e.correct [],e.lengths.symm⟩

#print axioms verified_block_decoding
#print axioms X87.fromInt32_exact
end Ax86.CaseStudies.Bully.Steering
