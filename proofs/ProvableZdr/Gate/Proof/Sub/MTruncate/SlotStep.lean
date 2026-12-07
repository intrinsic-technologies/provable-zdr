import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotInv
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Rows
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Proof.ReceiveWeightsWord

/-! Step tools for the child-slot invariant: a conditional jump that keeps the flags, building
`CtxPos` at a literal PC, and moving `Mem` across a step that keeps the slot bytes. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.EngineProjection
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge

theorem capture_get (s : KernelState) (r : Reg) :
    (LinuxUser.Machine.ThreadContext.capture s).get r = s.regValue r := by cases r <;> rfl

/-- `jumpForm_step_exact` with the status flags kept as well. -/
theorem jcc_step {h s i u es} (f : JumpForm) (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (checked : f.check s.RIP = true) (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.GPR = s.GPR ∧
      StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS ∧
      match f with
      | .jmp8 _ | .jmp32 _ => u.RIP = f.target s.RIP
      | .jcc8 cc _ | .jcc32 cc _ =>
          u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
            then f.target s.RIP else BitVec.add s.RIP (BitVec.ofNat 64 f.length) := by
  obtain ⟨bytes, chunk, bounds, place, single, free, short, target, _, _⟩ :=
    of_decide_eq_true (show decide _ = true from checked)
  obtain ⟨ref, user, _⟩ := m.user active
  have ready := (m.gateAt active lo hi).ready single i
  have code := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ _ bytes chunk bounds place)
  obtain ⟨fetched, low⟩ := codeAt_of_codeIn code (refusalFree_ne_nil free) short
  have allowed := refusal_of_codeAt s f.bytes free fetched low
  letI := Platform.Profile.bindings i.tsc
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  have one {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect}
      (model : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange s.RIP f.bytes) eff)
      (exactModel : StepExactAt i.tsc i.pageFaultPresent pre (codeRange s.RIP f.bytes) eff)
      (guard : pre (attemptState s i.bits))
      (empty : (eff (attemptState s i.bits)).writes = [])
      (components : (eff (attemptState s i.bits)).components = [.rip]) :
      u.external = s.external ∧ u.GPR = s.GPR ∧
        StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS ∧
        u.RIP = (eff (attemptState s i.bits)).rip := by
    obtain ⟨v, ran, _, hold, mem⟩ := engineStep_of_stepExact s pid1 ref i user ready model exactModel code guard allowed
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (run.symm.trans ran)
    refine ⟨by simpa only [empty, applyWrites, List.foldl_nil] using mem, ?_,
      hold.agrees.agree .flags (by simp [components]) rfl, hold.rip⟩
    apply Vector.ext
    intro j hj
    have gr := hold.agrees.agree (.reg (BitVec.ofNat 5 j)) (by simp [components]) rfl
    change u.GPR[gprIndex (BitVec.ofNat 5 j)] = s.GPR[gprIndex (BitVec.ofNat 5 j)] at gr
    simpa [gprIndex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 32 by omega)] using gr
  cases f with
  | jmp8 d =>
    exact one (jmp_rel8_effect_step_data s.RIP d target)
      (jmp_rel8_effect_exact_data s.RIP d target) rfl rfl rfl
  | jmp32 d =>
    exact one (jmp_rel32_effect_step_data s.RIP d target)
      (jmp_rel32_effect_exact_data s.RIP d target) rfl rfl rfl
  | jcc8 cc d =>
    exact one (jcc_rel8_effect_step s.RIP cc d)
      (jcc_rel8_effect_exact s.RIP cc d) ⟨rfl, fun _ => target⟩ rfl rfl
  | jcc32 cc d =>
    exact one (jcc_rel32_effect_step s.RIP cc d)
      (jcc_rel32_effect_exact s.RIP cc d) ⟨rfl, fun _ => target⟩ rfl rfl

/-! ### Building positions -/

theorem none_imp {α : Type} {o : Option α} (h : o = none) {P : α → Prop} : ∀ r, o = some r → P r :=
  fun r e => nomatch h.symm.trans e

theorem some_imp {α : Type} {o : Option α} {a : α} (h : o = some a) {P : α → Prop} (pa : P a) :
    ∀ r, o = some r → P r := fun r e => by cases h.symm.trans e; exact pa

/-- The facts at a PC with no clause. -/
theorem facts_none {n : Nat} {tid : Tid} {ctx : LinuxUser.Machine.ThreadContext} (c : carrier n = none) (k : killCall n = none)
    (r : rdiTid n = false) (z1 : n ≠ 0x40060e) (z0 : n ≠ 0x40061e) : Facts n tid ctx :=
  ⟨none_imp c, none_imp k, fun e => (nomatch r.symm.trans e), fun e => absurd e z1, fun e => absurd e z0⟩

/-- The facts at a PC whose only clause is its carrier. -/
theorem facts_carrier {n : Nat} {tid : Tid} {ctx : LinuxUser.Machine.ThreadContext} {r : Reg} (c : carrier n = some r)
    (v : ctx.get r = tidV tid) (k : killCall n = none)
    (d : rdiTid n = false) (z1 : n ≠ 0x40060e) (z0 : n ≠ 0x40061e) : Facts n tid ctx :=
  ⟨some_imp c v, none_imp k, fun e => (nomatch d.symm.trans e), fun e => absurd e z1, fun e => absurd e z0⟩

theorem ctxPos_mem {head s tid ctx} (n : Nat) (pc : ctx.RIP.toNat = n) (dead : deadPC n = false)
    (tail : tailPC n = false) (fork : forkPC n = false) (mem : Mem s tid) (facts : Facts n tid ctx) :
    CtxPos head s tid ctx := by
  subst pc
  exact ⟨dead, fun _ f => absurd f (by simp [fork]), fun _ _ _ => mem, facts⟩

theorem ctxPos_lane {head s tid ctx} (n : Nat) (pc : ctx.RIP.toNat = n) (dead : deadPC n = false)
    (tail : tailPC n = false) (fork : forkPC n = false) (lane : lanePC n = true) (facts : Facts n tid ctx) :
    CtxPos head s tid ctx := by
  subst pc
  exact ⟨dead, fun _ f => absurd f (by simp [fork]), fun _ _ l => absurd l (by simp [lane]), facts⟩

theorem ctxPos_fork {head s tid ctx} (n : Nat) (pc : ctx.RIP.toNat = n) (dead : deadPC n = false)
    (tail : tailPC n = false) (fork : forkPC n = true) (win : ForkWin n tid ctx s head)
    (facts : Facts n tid ctx) : CtxPos head s tid ctx := by
  subst pc
  exact ⟨dead, fun _ _ => win, fun _ f => absurd fork (by simp [f]), facts⟩

theorem ctxPos_tail {head s tid ctx} (n : Nat) (pc : ctx.RIP.toNat = n) (dead : deadPC n = false)
    (tail : tailPC n = true) (facts : Facts n tid ctx) : CtxPos head s tid ctx := by
  subst pc
  exact ⟨dead, fun t => absurd tail (by simp [t]), fun t => absurd tail (by simp [t]), facts⟩

/-- A PC with no class and no clause. -/
structure PlainPC (n : Nat) : Prop where
  dead : deadPC n = false
  tail : tailPC n = false
  fork : forkPC n = false
  lane : lanePC n = false
  carry : carrier n = none
  kill : killCall n = none
  rdi : rdiTid n = false
  z1 : n ≠ 0x40060e
  z0 : n ≠ 0x40061e

theorem PlainPC.of_special {n : Nat} (sp : special n = false) (lo : 0x400000 ≤ n) (hi : n < 0x407000) :
    PlainPC n := by
  have range : (decide (0x400000 ≤ n) && decide (n < 0x407000)) = true := by simp [lo, hi]
  unfold special at sp
  rw [range, Bool.true_and] at sp
  simp only [clausePC, Bool.or_eq_false_iff] at sp
  obtain ⟨⟨⟨⟨d,t⟩,f⟩,l⟩,⟨⟨⟨⟨c,k⟩,r⟩,z1⟩,z0⟩⟩ := sp
  exact ⟨d,t,f,l,Option.not_isSome_iff_eq_none.mp (by simp [c]),
    Option.not_isSome_iff_eq_none.mp (by simp [k]),r,by simpa using z1,by simpa using z0⟩

theorem PlainPC.outside {n : Nat} (out : n < 0x400000 ∨ 0x407000 ≤ n) : PlainPC n := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,by omega,by omega⟩
  · simp only [deadPC, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
      bne_eq_false_iff_eq]
    omega
  · simp only [tailPC, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    omega
  · simp only [forkPC, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    omega
  · simp only [lanePC, lanePCs, List.contains_cons, List.contains_nil, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      and_true]
    omega
  · unfold carrier
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
    split
    · omega
    split
    · omega
    split
    · omega
    split
    · omega
    rfl
  · unfold killCall
    simp only [beq_iff_eq]
    split
    · omega
    split
    · omega
    split
    · omega
    split
    · omega
    rfl
  · simp only [rdiTid, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne]
    omega

theorem ctxPos_plain {head s tid ctx} (pp : PlainPC ctx.RIP.toNat) (mem : Mem s tid) :
    CtxPos head s tid ctx :=
  ctxPos_mem _ rfl pp.dead pp.tail pp.fork mem (facts_none pp.carry pp.kill pp.rdi pp.z1 pp.z0)

/-- `Mem` across a step that keeps ACTIVE and the slot bytes. -/
theorem Mem.keep {s u : KernelState} {tid : Tid}
    (keep : ∀ a, ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a) (old : Mem s tid) :
    Mem u tid :=
  ⟨(keep _ (.inl rfl)).trans old.1, fun j hj => (keep _ (.inr ⟨by omega, by omega⟩)).trans (old.2 j hj)⟩

end ProvableZdr.Gate.Proof.Sub.MTruncate
