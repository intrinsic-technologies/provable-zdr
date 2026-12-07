import P256.Proofs.Program.Fill

set_option autoImplicit false

namespace P256.Proofs.Sec1.Decode.Prepare
open P256.Proofs.Program P256.Proofs.Common.Memory.Fill P256.Spec.Program P256.Spec.Program.Routines
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- The three REP instructions each retire once for zero-length padding. -/
structure EmptyFillSchedule [Bindings] (s : RamState) (b : ReturnBoundary) : Prop where
  first : ∃ t, Advances b 14 s t ∧ t.RIP = 0x11c844 ∧ rcx.read t = 0
  words : ∃ t, Advances b 16 s t ∧ t.RIP = 0x11c849 ∧ rcx.read t = 0
  last : ∃ t, Advances b 18 s t ∧ t.RIP = 0x11c84f ∧ rcx.read t = 0
  ret : ∃ t, Advances b 20 s t ∧ t.RIP = 0x11c854 ∧ FillState s t 0

theorem empty_fill_schedule [Bindings] {s : RamState} {boundary : ReturnBoundary} {reserve : Nat}
    (hp : CalleePre s boundary 0x11c810 0 0 reserve) (hzero : (s.regValue .rsi).setWidth 32 = 0)
    (hlen : s.regValue .rdx = 0) : EmptyFillSchedule s boundary := by
  let n : Nat := 0
  have bound : n < 2^32 := by decide
  let head := min n ((8 - (s.regValue .rdi).toNat % 8) % 8)
  have headSmall : head < 8 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.mod_lt _ (by decide))
  have headBound : head ≤ n := Nat.min_le_left _ _
  obtain ⟨s1, a1, hr1, hc1, hi1, hz1, _, hx1, hs1, h81, he1⟩ := Fill.prologue
    (readyToStep hp.machine hp.bindingsSupported) (programLoaded_codeIn hp.loaded)
    hp.outerBoundary hp.rip hzero hlen bound
  have h1 : FillState s s1 0 := (FillState.start (readyToStep hp.machine hp.bindingsSupported)).registers
    hr1 he1
  have code1 := programText_slice hc1 0x1c844 [0xf3,0xaa] (by decide) (by decide +kernel)
  obtain ⟨s2, a2, h2, hi2, _, he2⟩ := h1.repStosb hp (more := head) (by omega) hi1 hx1 hz1 code1
    (by intro i hi; have ht := P256.Proofs.Program.Fill.memset_inProgram (52+i) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at ht; exact ht)
    (boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0x1c846 (by decide)))
  have h2' : FillState s s2 head := by simpa only [Nat.zero_add] using h2
  have hs2 : s2.regValue .rsi = BitVec.ofNat 64 ((n-head)/8) :=
    (he2.read (n := 64) (r := 6) (by simp)).trans hs1
  have h82 : s2.regValue .r8 = BitVec.ofNat 64 ((n-head)%8) :=
    (he2.read (n := 64) (r := 8) (by simp)).trans h81
  have hz2 : s2.regValue .rax = 0 := (he2.read (n := 64) (r := 0) (by simp)).trans hz1
  have i3 := mov_r64_r64_effect_step (σ := X86.Machine.Ram) 0x11c846 0x48 0xf1 (by simp [RexWPrefix]) (by decide)
  have code2 := programText_slice (programLoaded_codeIn (h2'.loaded hp headBound))
    0x1c846 [0x48,0x89,0xf1] (by decide) (by decide +kernel)
  obtain ⟨s3, a3, h3, e3⟩ := h2'.step i3 code2 hi2
    (boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0x1c849 (by decide)))
    (by change ∀ c ∈ [Component.reg 1, .rip], c ∈ registerComponents; simp [registerComponents])
  have hx3 : rcx.read s3 = BitVec.ofNat 64 ((n-head)/8) := e3.writes.trans hs2
  have hz3 : s3.regValue .rax = 0 :=
    (e3.agrees.read (n := 64) (r := 0) (by simp only [movR64R64Effect_components]; decide +kernel)).trans hz2
  have h83 : s3.regValue .r8 = BitVec.ofNat 64 ((n-head)%8) :=
    (e3.agrees.read (n := 64) (r := 8) (by simp only [movR64R64Effect_components]; decide +kernel)).trans h82
  have hbulk : head + 8*((n-head)/8) ≤ n := by omega
  have align3 : 0 < (n-head)/8 → (s3.regValue .rdi).toNat % 8 = 0 := by
    intro _
    have hd : (s.regValue .rdi).toNat + n < 2^32 := hp.outputBounded
    rw [h3.rdi, toNat_add_ofNat _ _ (by omega)]
    dsimp only [head]
    omega
  have code3 := programText_slice (programLoaded_codeIn (h3.loaded hp headBound))
    0x1c849 [0xf3,0x48,0xab] (by decide) (by decide +kernel)
  obtain ⟨s4, a4, h4, hi4, _, he4⟩ := h3.repStosq hp hbulk e3.rip hx3 hz3 align3 code3
    (by intro i hi; have ht := P256.Proofs.Program.Fill.memset_inProgram (57+i) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at ht; exact ht)
    (boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0x1c84c (by decide)))
  have h84 : s4.regValue .r8 = BitVec.ofNat 64 ((n-head)%8) :=
    (he4.read (n := 64) (r := 8) (by simp)).trans h83
  have hz4 : s4.regValue .rax = 0 := (he4.read (n := 64) (r := 0) (by simp)).trans hz3
  have i5 := mov_r64_r64_effect_step (σ := X86.Machine.Ram) 0x11c84c 0x4c 0xc1 (by simp [RexWPrefix]) (by decide)
  have code4 := programText_slice (programLoaded_codeIn (h4.loaded hp hbulk))
    0x1c84c [0x4c,0x89,0xc1] (by decide) (by decide +kernel)
  obtain ⟨s5, a5, h5, e5⟩ := h4.step i5 code4 hi4
    (boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0x1c84f (by decide)))
    (by change ∀ c ∈ [Component.reg 1, .rip], c ∈ registerComponents; simp [registerComponents])
  have hx5 : rcx.read s5 = BitVec.ofNat 64 ((n-head)%8) := e5.writes.trans h84
  have hz5 : s5.regValue .rax = 0 :=
    (e5.agrees.read (n := 64) (r := 0) (by simp only [movR64R64Effect_components]; decide +kernel)).trans hz4
  have htotal : head + 8*((n-head)/8) + (n-head)%8 = n := by omega
  have code5 := programText_slice (programLoaded_codeIn (h5.loaded hp hbulk))
    0x1c84f [0xf3,0xaa] (by decide) (by decide +kernel)
  obtain ⟨s6, a6, h6, hi6, _, _⟩ := h5.repStosb hp (by omega) e5.rip hx5 hz5 code5
    (by intro i hi; have ht := P256.Proofs.Program.Fill.memset_inProgram (63+i) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at ht; exact ht)
    (boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0x1c851 (by decide)))
  rw [htotal] at h6
  have i7 := mov_r64_r64_effect_step (σ := X86.Machine.Ram) 0x11c851 0x48 0xd0 (by simp [RexWPrefix]) (by decide)
  have code6 := programText_slice (programLoaded_codeIn (h6.loaded hp (Nat.le_refl _)))
    0x1c851 [0x48,0x89,0xd0] (by decide) (by decide +kernel)
  obtain ⟨s7, a7, h7, e7⟩ := h6.step i7 code6 hi6
    (boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0x1c854 (by decide)))
    (by change ∀ c ∈ [Component.reg 0, .rip], c ∈ registerComponents; simp [registerComponents])
  have empty : head = 0 := Nat.min_eq_left (Nat.zero_le _)
  simp only [empty,n,Nat.zero_sub,Nat.zero_div,Nat.zero_mod] at *
  exact ⟨⟨s1,a1,hi1,hx1⟩,⟨s3,(a1.trans a2).trans a3,e3.rip,hx3⟩,
    ⟨s5,(((a1.trans a2).trans a3).trans a4).trans a5,e5.rip,hx5⟩,
    ⟨s7,(((((a1.trans a2).trans a3).trans a4).trans a5).trans a6).trans a7,e7.rip,h7⟩⟩

theorem empty_fill_return [Bindings] {s t : RamState} {b : ReturnBoundary} {reserve : Nat}
    (hp : CalleePre s b 0x11c810 0 0 reserve) (h : FillState s t 0) (ip : t.RIP = 0x11c854)
    (path : Advances b 20 s t) :
    stackPtr t = stackPtr s ∧ stackTop t = (returnBoundary s).rip ∧
    ∃ u, Advances b 21 s u ∧ CalleeResult s u b 0 reserve := by
  have preserved : t.external = s.external := h.agrees.external (by simp [fillComponents,registerComponents,Component.Covers])
  have sp : stackPtr t = stackPtr s := h.agrees.read (n := 64) (r := 4) (by simp [fillComponents,registerComponents])
  have top : stackTop t = (returnBoundary s).rip := by change memLoad t.external (stackPtr t) 64 = _; rw [sp,preserved]; rfl
  have readable : MemReadable t (stackPtr t) 8 := by
    rw [sp]; refine ⟨?_,?_⟩
    · have hb := hp.stack.1
      change (Stack.region s reserve).start + (Stack.region s reserve).size < 2^32 at hb
      rw [stack_region_end] at hb
      exact Nat.le_of_lt hb
    · rw [preserved]
      intro i hi
      apply Option.isSome_iff_exists.mpr
      apply hp.stack.2.1
      apply memoryRegion_contains_add hp.stack.1 (Nat.sub_le _ _) _ hi
      rw [stack_region_end]
      exact Nat.le_refl _
  obtain ⟨u,one,ready,held⟩ := (ret_effect_step 0x11c854).advances h.ready
    (programText_slice (programLoaded_codeIn (h.loaded hp (by decide))) 0x1c854 [0xc3] (by decide) (by decide +kernel))
    ⟨⟨ip,readable⟩,top ▸ inProgram_low hp.returnInProgram⟩
    (show stackTop t ≠ b.rip by rw [top]; exact boundary_ne_program hp.outerBoundary hp.returnInProgram)
  have both := h.agrees.trans held.agrees
  have mem : u.external = s.external := (held.agrees.external (by simp [Component.Covers])).trans preserved
  have all := path.trans one
  refine ⟨sp,top,u,all,⟨⟨21,all⟩,held.rip.trans top,?_,
    bindingsSupported_of_ready_agrees hp.bindingsSupported ready both,
    supportedMachine_of_ready_agrees hp.machine ready both,?_,?_,?_,?_,?_,?_,both.grow⟩⟩
  · exact (show stackPtr u = stackPtr t + 8 from held.writes).trans (congrArg (· + 8) sp)
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact both.read (n := 64) (r := 3) (by simp [fillComponents,registerComponents])
    · exact both.read (n := 64) (r := 5) (by simp [fillComponents,registerComponents])
    · exact both.read (n := 64) (r := 12) (by simp [fillComponents,registerComponents])
    · exact both.read (n := 64) (r := 13) (by simp [fillComponents,registerComponents])
    · exact both.read (n := 64) (r := 14) (by simp [fillComponents,registerComponents])
    · exact both.read (n := 64) (r := 15) (by simp [fillComponents,registerComponents])
  · exact both.directionFlagClear (by simp [fillComponents,registerComponents]) hp.directionFlag
  · exact both.mxcsr (by simp [fillComponents,registerComponents])
  · exact both.fcw (by simp [fillComponents,registerComponents])
  · intro a _; rw [mem]
  · simpa only [ProgramLoaded,mem] using hp.loaded

end P256.Proofs.Sec1.Decode.Prepare
