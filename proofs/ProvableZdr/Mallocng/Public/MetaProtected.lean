import ProvableZdr.Mallocng.Public.Dedicated

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

/-- R31 supplies the byte frames and R32 supplies placement on the same
returned heap. Each returning play keeps its original instruction budget. -/
theorem am_frame : RefineCall "__malloc_alloc_meta" amDFSpec metaCallerSpec := by
  intro limit n body
  refine ⟨n, ?_⟩
  intro d args m small pre s
  obtain ⟨rfl, rfl⟩ := pre.holds
  obtain ⟨t, entered, run⟩ := body d _ _ small pre s
  refine ⟨t, entered, fun K L tid cur alone α obs acc => ?_⟩
  apply ProvableZdr.Llama2c.Calls.mapEnd (run K L tid cur alone α obs acc)
  intro observed u last
  rcases last.returnOrStop with ⟨o, rs, ret, post, log⟩ | stop
  · obtain ⟨⟨reps, J, am⟩, df⟩ := post
    refine CallsEnd.of_returnThread ret ⟨reps, df, J, am, am.bytes.live pre.inv.1, ?_,
      fun _ issued unlisted => am.bytes.held issued unlisted, ?_⟩ log
    · intro r hr kind w hw
      obtain rfl := List.mem_singleton.mp hw
      exact am.bytes r.range (.group hr kind ⟨Nat.le_refl _, Nat.le_refl _⟩)
    · intro w _ pos rd apart r hr
      exact am.placement.apart rd pos apart hr (am.inv.regionPos hr)
  · exact .inr stop

end ProvableZdr.Mallocng.Malloc.Public
