import P256.Proofs.Program.Fill
import P256.Proofs.Program.Stack

set_option autoImplicit false

namespace P256.Proofs.EcdhWrapper.Peer.Pad
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Common.Memory.Fill
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- All three REP instructions retire once with RCX zero. The intervening MOVs
restore the zero count at the head of each phase. -/
structure EmptyFillSchedule [Bindings] (b : ReturnBoundary) (s : RamState) : Prop where
  head : ∃ t, Advances b 14 s t ∧ t.RIP = 0x11c844 ∧ rcx.read t = 0
  words : ∃ t, Advances b 16 s t ∧ t.RIP = 0x11c849 ∧ rcx.read t = 0
  tail : ∃ t, Advances b 18 s t ∧ t.RIP = 0x11c84f ∧ rcx.read t = 0
  ret : ∃ t, Advances b 20 s t ∧ t.RIP = 0x11c854 ∧ stackPtr t = stackPtr s ∧
    stackTop t = (returnBoundary s).rip

private theorem empty_return [bindings : Bindings] {s t : RamState} {b : ReturnBoundary}
    (pre : CalleePre s b 0x11c810 0 0 0) (st : FillState s t 0)
    (path : Advances b 20 s t) (rip : t.RIP = 0x11c854) :
    stackPtr t = stackPtr s ∧ stackTop t = (returnBoundary s).rip ∧
    ∃ u, Advances b 21 s u ∧ CalleeResult s u b 0 0 ∧ u.external = s.external := by
  have same : t.external = s.external := st.agrees.external (by simp [fillComponents,registerComponents,Component.Covers])
  have sp : stackPtr t = stackPtr s := st.agrees.read (n := 64) (r := 4) (by simp [fillComponents,registerComponents])
  have top : stackTop t = (returnBoundary s).rip := by change memLoad _ _ 64 = memLoad _ _ 64; rw [same,sp]
  have read : MemReadable t (stackPtr t) 8 := by
    rw [sp]
    have initialRead : MemReadable s (stackPtr s) 8 := by
      simpa only [BitVec.ofNat_eq_ofNat,BitVec.sub_zero] using
        (stack_sub_readable pre.stack (offset := 0) (len := 8) (by decide) (by decide))
    exact initialRead.of_external_eq same
  obtain ⟨u,one,ready,effect⟩ := (ret_effect_step 0x11c854).advances st.ready
    (programText_slice (programLoaded_codeIn (st.loaded pre (by decide))) 0x1c854 [0xc3] (by decide) (by decide +kernel))
    ⟨⟨rip,read⟩,top ▸ inProgram_low pre.returnInProgram⟩
    (by change stackTop t ≠ b.rip; rw [top]; exact boundary_ne_program pre.outerBoundary pre.returnInProgram)
  have mem : u.external = s.external := (effect.agrees.external (by simp [Component.Covers])).trans same
  have ag := st.agrees.trans effect.agrees
  refine ⟨sp,top,u,path.trans one,⟨⟨21,path.trans one⟩,effect.rip.trans top,?_,
    bindingsSupported_of_ready_agrees pre.bindingsSupported ready ag,
    supportedMachine_of_ready_agrees pre.machine ready ag,?_,
    ag.directionFlagClear (by simp [fillComponents,registerComponents]) pre.directionFlag,
    ag.mxcsr (by simp [fillComponents,registerComponents]),ag.fcw (by simp [fillComponents,registerComponents]),
    ?_,?_,ag.grow⟩,mem⟩
  · have rsp : u.regValue .rsp = stackPtr t+8 := effect.writes
    rw [rsp,sp]; rfl
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ag.read (n := 64) (r := 3) (by simp [fillComponents,registerComponents])
    · exact ag.read (n := 64) (r := 5) (by simp [fillComponents,registerComponents])
    · exact ag.read (n := 64) (r := 12) (by simp [fillComponents,registerComponents])
    · exact ag.read (n := 64) (r := 13) (by simp [fillComponents,registerComponents])
    · exact ag.read (n := 64) (r := 14) (by simp [fillComponents,registerComponents])
    · exact ag.read (n := 64) (r := 15) (by simp [fillComponents,registerComponents])
  · intro a _; rw [mem]
  · intro a byte loaded; rw [mem]; exact pre.loaded a byte loaded

theorem empty_fill [bindings : Bindings] {s : RamState} {b : ReturnBoundary}
    (pre : CalleePre s b 0x11c810 0 0 0) (zero : (s.regValue .rsi).setWidth 32 = 0)
    (len : s.regValue .rdx = 0) :
    EmptyFillSchedule b s ∧ ∃ u, Advances b 21 s u ∧ CalleeResult s u b 0 0 ∧ u.external = s.external := by
  obtain ⟨a,toA,ready,code,ipA,axA,_,cxA,siA,r8A,agA⟩ := Fill.prologue (n := 0)
    (readyToStep pre.machine pre.bindingsSupported) (programLoaded_codeIn pre.loaded)
    pre.outerBoundary pre.rip zero len (by decide)
  simp at cxA siA r8A
  have aState : FillState s a 0 := (FillState.start (readyToStep pre.machine pre.bindingsSupported)).registers ready agA
  have away (off : Nat) (small : off < 118431) := boundary_ne_program pre.outerBoundary (inProgram_of_textOffset off small)
  have prog (off len : Nat) (endAt : off+len ≤ 69) (i : Nat) (hi : i < len) :
      InProgram ((0x11c810 + BitVec.ofNat 64 off : BitVec 64)+BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact Fill.memset_inProgram (off+i) (by omega)
  obtain ⟨z,az,sz,ipZ,_,agZ⟩ := aState.repStosb pre (more := 0) (by decide) ipA cxA axA
    (programText_slice code 0x1c844 [0xf3,0xaa] (by decide) (by decide +kernel))
    (prog 52 2 (by decide)) (away 0x1c846 (by decide))
  have mov1 := mov_r64_r64_effect_step (σ := X86.Machine.Ram) 0x11c846 0x48 0xf1 (by simp [RexWPrefix]) (by decide)
  obtain ⟨w,zw,sw,ew⟩ := sz.step mov1
    (programText_slice (programLoaded_codeIn (sz.loaded pre (by decide))) 0x1c846 _ (by decide) (by decide +kernel))
    ipZ (away 0x1c849 (by decide))
    (by change ∀ c ∈ [Component.reg 1,.rip], c ∈ registerComponents; simp [registerComponents])
  have cxW : rcx.read w = 0 := ew.writes.trans ((agZ.read (n := 64) (r := 6) (by simp)).trans siA)
  have axW : w.regValue .rax = 0 := (ew.agrees.read (n := 64) (r := 0) (by simp only [movR64R64Effect_components]; decide +kernel)).trans
    ((agZ.read (n := 64) (r := 0) (by simp)).trans axA)
  have r8W : w.regValue .r8 = 0 := (ew.agrees.read (n := 64) (r := 8) (by simp only [movR64R64Effect_components]; decide +kernel)).trans
    ((agZ.read (n := 64) (r := 8) (by simp)).trans r8A)
  obtain ⟨y,wy,sy,ipY,_,agY⟩ := sw.repStosq pre (words := 0) (by decide) ew.rip cxW axW (by omega)
    (programText_slice (programLoaded_codeIn (sw.loaded pre (by decide))) 0x1c849 _ (by decide) (by decide +kernel))
    (prog 57 3 (by decide)) (away 0x1c84c (by decide))
  have mov2 := mov_r64_r64_effect_step (σ := X86.Machine.Ram) 0x11c84c 0x4c 0xc1 (by simp [RexWPrefix]) (by decide)
  obtain ⟨p,yp,ps,ep⟩ := sy.step mov2
    (programText_slice (programLoaded_codeIn (sy.loaded pre (by decide))) 0x1c84c _ (by decide) (by decide +kernel))
    ipY (away 0x1c84f (by decide))
    (by change ∀ c ∈ [Component.reg 1,.rip], c ∈ registerComponents; simp [registerComponents])
  have cxP : rcx.read p = 0 := ep.writes.trans ((agY.read (n := 64) (r := 8) (by simp)).trans r8W)
  have axP : p.regValue .rax = 0 := (ep.agrees.read (n := 64) (r := 0) (by simp only [movR64R64Effect_components]; decide +kernel)).trans
    ((agY.read (n := 64) (r := 0) (by simp)).trans axW)
  obtain ⟨q,pq,qs,ipQ,_,_⟩ := ps.repStosb pre (more := 0) (by decide) ep.rip cxP axP
    (programText_slice (programLoaded_codeIn (ps.loaded pre (by decide))) 0x1c84f _ (by decide) (by decide +kernel))
    (prog 63 2 (by decide)) (away 0x1c851 (by decide))
  have mov3 := mov_r64_r64_effect_step (σ := X86.Machine.Ram) 0x11c851 0x48 0xd0 (by simp [RexWPrefix]) (by decide)
  obtain ⟨r,qr,sr,er⟩ := qs.step mov3
    (programText_slice (programLoaded_codeIn (qs.loaded pre (by decide))) 0x1c851 _ (by decide) (by decide +kernel))
    ipQ (away 0x1c854 (by decide))
    (by change ∀ c ∈ [Component.reg 0,.rip], c ∈ registerComponents; simp [registerComponents])
  have toW := (toA.trans az).trans zw
  have toP := (toW.trans wy).trans yp
  have toR := (toP.trans pq).trans qr
  obtain ⟨sp,top,finish⟩ := empty_return pre sr toR er.rip
  exact ⟨⟨⟨a,toA,ipA,cxA⟩,⟨w,toW,ew.rip,cxW⟩,⟨p,toP,ep.rip,cxP⟩,⟨r,toR,er.rip,sp,top⟩⟩,finish⟩

end P256.Proofs.EcdhWrapper.Peer.Pad
