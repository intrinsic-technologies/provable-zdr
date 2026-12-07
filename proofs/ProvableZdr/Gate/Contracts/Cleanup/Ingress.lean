import ProvableZdr.Gate.Contracts.Cleanup.ScrubGuard
import ProvableZdr.Gate.Contracts.Cleanup.PauseEntry
import ProvableZdr.Gate.Contracts.Wire.Ordinary
import ProvableZdr.Gate.Contracts.CallSetup.Call
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

private def pivotMode := AddrMode.rip 0x4df76
private def pivotEncoding : List UInt8 := [0x48,0x8d,0x25,0x76,0xdf,4,0]

private theorem pivot_encoding :
    (0x48 : UInt8) :: 0x8d :: pivotMode.modrm 4 :: pivotMode.tail = pivotEncoding := by decide

private theorem pivot_bytes : ∀ x ∈ codeRange 0x400083 pivotEncoding, x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x83 7 <;> decide +kernel

private theorem pivot_address (s : KernelState) :
    pivotMode.addr s (0x400083 + BitVec.ofNat 64 (leaLen pivotMode)) = 0x44e000 := by
  rw [pivotMode, AddrMode.addr]; decide +kernel

private theorem pivot_next : (0x400083 : BitVec 64) + BitVec.ofNat 64 (leaLen pivotMode) = 0x40008a := by
  decide +kernel

private theorem pivot_machine {s : KernelState} (pc : s.RIP = 0x400083) (pivot : StepInputs)
    {ref} (user : s.external.userExecution? pid1 = some ref)
    (fetch : CodeIn (codeRange 0x400083 pivotEncoding) s)
    (ready : ReadyToStepAt pivot.tsc pivot.pageFaultPresent s) :
    ∃ u, Engine.step P s (.run pivot) = .next u [] ∧ u.RIP = 0x40008a ∧
      u.external = s.external ∧ stackPtr u = 0x44e000 ∧ ReadyToStepAt pivot.tsc pivot.pageFaultPresent u ∧
      fixedPart u = fixedPart s := by
  have atPc : CodeIn (codeRange s.RIP pivotEncoding) s := pc ▸ fetch
  obtain ⟨bytes,lim⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  obtain ⟨u,ran,ready',holds,same⟩ := engineStep_of_stepExact s pid1 ref pivot user ready
    (StepEffectAt.of_model (lea_r64_effect_step 0x400083 0x48 (by decide) 4 pivotMode (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (lea_r64_effect_exact 0x400083 0x48 (by decide) 4 pivotMode (by decide) (by decide) (by decide)) _ _)
    (pivot_encoding ▸ fetch) pc (refusal_of_codeAt s pivotEncoding (by decide) bytes lim)
  have frame : u.external = s.external := same
  have sp : stackPtr u = 0x44e000 := Eq.trans
    (show stackPtr u = pivotMode.addr (attemptState s pivot.bits) _ from holds.writes)
    (pivot_address _)
  have ip : u.RIP = 0x40008a := holds.rip.trans pivot_next
  exact ⟨u,ran,ip,frame,sp,ready',holds.agrees.rest⟩

private theorem pivot_step {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400083) (pivot : StepInputs) :
    ∃ u, Engine.step P s (.run pivot) = .next u [] ∧ u.RIP = 0x40008a ∧
      u.external = s.external ∧ stackPtr u = 0x44e000 ∧ ReadyToStepAt pivot.tsc pivot.pageFaultPresent u ∧
      fixedPart u = fixedPart s := by
  let m := inv.endpoint.refined.machine
  obtain ⟨ref,user,_⟩ := m.user active
  have ready := (m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready (by rw [pc]; decide) pivot
  have fetch := m.fetch active pivot_bytes
  exact pivot_machine pc pivot user fetch ready

private theorem stop_stack_writable {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) : Accessible .Memory_Write s.external 0x44dff8 8 := by
  intro j hj
  have address : (BitVec.ofNat 64 (0x44dff8 + j)).toNat = 0x44dff8 + j :=
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have valid := writable_gate_bss inv.endpoint.refined.machine.images inv.endpoint.refined.machine.privateWrites active (a := BitVec.ofNat 64 (0x44dff8+j))
    (by rw [address]; omega) (by rw [address]; omega)
  change ∃ m, (LinuxUserProofs.Memory.space s.external).mappingAt? (0x44dff8+j) = some m ∧ _
  simpa only [address,Nat.add_zero] using valid.2.1 0 (by decide)

inductive StopReturn | cleanup | wipe

def StopReturn.pc : StopReturn → BitVec 64 | .cleanup => 0x4008e5 | .wipe => 0x400082
def StopReturn.target : StopReturn → BitVec 64 | .cleanup => 0x40008f | .wipe => 0x400094

/-- Both epilogues read the slot written by their caller. The image mapping supplies
readability at that slot independently of the contents supplied by the live frame. -/
theorem stop_return_frame_with_df {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (cut : StopReturn) (pc : s.RIP = cut.pc) (slot : stackPtr s = 0x44dff8)
    (word : stackTop s = cut.target) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = cut.target ∧ stackPtr u = 0x44e000 ∧
      u.external = s.external ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧ fixedPart u = fixedPart s ∧ u.RFLAGS.DF = s.RFLAGS.DF := by
  let m := inv.endpoint.refined.machine
  obtain ⟨ref,user,_⟩ := m.user active
  have ready := (m.gateAt active (by rw [pc]; cases cut <;> decide)
    (by rw [pc]; cases cut <;> decide)).ready (by rw [pc]; cases cut <;> decide) i
  have code : ∀ x ∈ codeRange cut.pc [0xc3], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) (cut.pc.toNat-0x400000) 1
    all_goals cases cut <;> decide +kernel
  have rd : Readable s.external (stackPtr s) 8 := by
    rw [slot]
    refine ⟨by decide,?_⟩
    intro j hj
    obtain ⟨mp,found,write⟩ := stop_stack_writable inv active j hj
    exact ⟨mp,found,by change mp.pagePermissions.write = true at write
                       simp [Machine.Platform.access,AddressSpace.Permissions.allows,write]⟩
  have fetch := m.fetch active code
  have atPc : CodeIn (codeRange s.RIP [0xc3]) s := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  have pre := (forAllInputs_dataRetPre (s := attemptState s i.bits) pc).mpr
    ⟨rd,by change (stackTop s).toNat < LinuxUserProofs.Memory.userLimit; rw [word]; cases cut <;> decide⟩
  obtain ⟨u,run,next,holds,frame⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (StepEffectAt.of_models (fun _ => ret_effect_step_data cut.pc) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data cut.pc) _ _)
    fetch pre (refusal_of_codeAt s _ (by decide) bytes low)
  have sp : stackPtr u = stackPtr s + 8 := holds.writes
  exact ⟨u,run,holds.rip.trans word,by rw [sp,slot]; decide,frame,next,holds.agrees.rest,
    holds.agrees.df (by simp [retEffect_components])⟩

theorem stop_return_frame {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (cut : StopReturn) (pc : s.RIP = cut.pc) (slot : stackPtr s = 0x44dff8)
    (word : stackTop s = cut.target) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = cut.target ∧ stackPtr u = 0x44e000 ∧
      u.external = s.external ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧ fixedPart u = fixedPart s := by
  obtain ⟨u,run,ip,rsp,ext,ready,fixed,_⟩ := stop_return_frame_with_df inv active cut pc slot word i
  exact ⟨u,run,ip,rsp,ext,ready,fixed⟩


private theorem stop_stack_code_writable {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) : Writable Img.code s.external 0x44dff8 8 := by
  refine ⟨by decide,stop_stack_writable inv active,?_⟩
  intro x member i ib j jb cell code store
  let a : BitVec 64 := 0x44dff8 + BitVec.ofNat 64 j
  have idx : a.toNat = 0x44dff8 + j := by
    change ((0x44dff8 : BitVec 64) + BitVec.ofNat 64 j).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (0x44dff8 : BitVec 64).toNat = 0x44dff8 by rfl]
    omega
  have valid := writable_gate_bss inv.endpoint.refined.machine.images
    inv.endpoint.refined.machine.privateWrites active (a := a) (by rw [idx]; omega) (by rw [idx]; omega)
  exact valid.2.2 x member i ib 0 (by decide) cell code (by simpa [a] using store)

private theorem stop_call_ready {h s w u} {i : StepInputs} (inv : Invariant installed h s w) (active : Control.selected s)
    (ext : u.external = s.external) (sp : stackPtr u = 0x44e000)
    (pc : u.RIP = 0x40008a ∨ u.RIP = 0x40008f) (ready : ReadyToStepAt i.tsc i.pageFaultPresent u) :
    Control.GateInstruction u := by
  have push : pushAddr u = 0x44dff8 := by rw [pushAddr,sp]; decide
  have access : Writable Img.code u.external (pushAddr u) 8 := by rw [ext,push]; exact stop_stack_code_writable inv active
  have guard {t : KernelState} (view : Control.GuardFrame t u)
      (j : StepInputs) {addr : BitVec 64} (hit : t.RIP = addr)
      (target : KernelState → BitVec 64) (ret : BitVec 64) :
      Guard Img.code (ForAllInputs (DataPushPre addr)) (callEffect target ret)
        (attemptState t j.bits) (attemptState t j.bits).external := by
    have ok : Writable Img.code t.external (pushAddr t) 8 := by
      rw [view.pushAddr]; exact (view.writable _ _ _).mpr access
    exact ⟨(forAllInputs_dataStorePre (addr := pushAddr) (len := 8)
      (s := attemptState t j.bits) hit).mpr ⟨ok.1,ok.2.1⟩,
      (writesOk_store_iff (by simp only [callEffect,pushEffect_components]; rfl)).mpr ok.2.2⟩
  refine ⟨?_,fun _ => ready.readyMidRepAt.of_inputs, fun rep => by rw [ready.repeatClear] at rep; contradiction⟩
  rcases pc with ip | ip
  · let loc : Control.Location := ⟨⟨Img.Fn.f_400083.fn,Img.place_f_400083⟩,0,1,Img.Fn.f_400083.b0 Img.place_f_400083⟩
    refine ⟨loc,by rw [ip]; kernel_rfl,?_⟩
    intro t view j
    have same : t.RIP = u.RIP := view.rip
    have other : t.RIP ≠ Img.place_f_400083.pc Img.Fn.f_400083.code 0 := by rw [same,ip]; decide +kernel
    exact ⟨trivial,fun bad => (other bad).elim,trivial,fun hit => guard view j hit _ _,trivial,trivial⟩
  · let loc : Control.Location := ⟨⟨Img.Fn.f_400083.fn,Img.place_f_400083⟩,1,2,Img.Fn.f_400083.b1 Img.place_f_400083⟩
    refine ⟨loc,by rw [ip]; kernel_rfl,?_⟩
    intro t view j
    exact ⟨trivial,fun hit => guard view j hit _ _,trivial,trivial⟩

private theorem stop_call_predecessor_effect {h s w i u} (inv : Invariant installed h s w)
    (active : Control.selected s) (hist : h ≠ [])
    (ran : Engine.step P s (.run i) = .next u []) (next : u.RIP = 0x40008a ∨ u.RIP = 0x40008f)
    (sp : stackPtr u = 0x44e000) (ext : u.external = s.external)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent u) (fixed : fixedPart u = fixedPart s)
    (eff : KernelState → X86Proofs.Effect)
    (regs : ∀ x ∈ (eff (attemptState s i.bits)).writes, x.component.isMem = false) :
    let e := Edge.mk s (.run i) u []
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  have selected : Control.selected u := by simpa only [Control.selected,ext] using active
  have gate := stop_call_ready (i := i) inv active ext sp next ready
  have enter : enterSite u = none := by
    rcases next with ip|ip <;> simp only [enterSite,selected.1,selected.2,ip] <;> rfl
  have ref := (Successor.ordinary_registers (effect := eff) inv hist active ran
    (ext.trans (applyWrites_external_of_noMem _ s regs).symm) regs fixed gate (by rcases next with ip|ip <;> rw [ip] <;> decide) enter).2
  exact Contracts.Wire.register_effect_away inv hist active ext
    (by rcases next with ip|ip <;> rw [ip] <;> decide) ref

/-- The pivot into the gate_cleanup CALL carries the complete release invariant,
including the actual eight-byte destination of the upcoming push. -/
theorem stop_pivot_effect {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400083) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x40008a ∧ stackPtr u = 0x44e000 ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  obtain ⟨u,ran,ip,ext,sp,ready,fixed⟩ := pivot_step inv active pc i
  exact ⟨u,ran,ip,sp,stop_call_predecessor_effect inv active
    (history_nonempty_of_pc inv (by rw [pc]; decide)) ran (.inl ip) sp ext ready fixed
    (leaR64Effect 0x400083 4 pivotMode) (by simp [leaR64Effect,Component.isMem])⟩

/-- The gate_cleanup RET restores the stack for the wipe_images CALL and
preserves the release invariant at its actual successor. -/
theorem cleanup_return_effect {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x4008e5) (slot : stackPtr s = 0x44dff8) (word : stackTop s = 0x40008f) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x40008f ∧ stackPtr u = 0x44e000 ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  obtain ⟨u,ran,ip,sp,ext,ready,fixed⟩ := stop_return_frame inv active .cleanup pc slot word i
  exact ⟨u,ran,ip,sp,stop_call_predecessor_effect inv active
    (history_nonempty_of_pc inv (by rw [pc]; decide)) ran (.inr ip) sp ext ready fixed
    retEffect (by simp [retEffect,Component.isMem])⟩

end ProvableZdr.Gate.Proof.Cleanup
