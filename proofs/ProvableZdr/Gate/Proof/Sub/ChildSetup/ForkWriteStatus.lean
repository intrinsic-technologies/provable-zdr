import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkWriteReturn
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFailWalk

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.WriteStatus
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Census Census.Prov Pid1Prov CryptoBridge
open X86 X86Proofs X86.UserProcess X86.Helpers Kept Kept.RegRows.R4011a0P08 Pid1OpenSites.NoChild

/-- Lift a register or flag implication at the last PID-1 instruction across
that instruction and the idle decisions that followed it. -/
theorem predecessor {h s w} {target : BitVec 64}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = target) (ok : BackOK target.toNat)
    (Q : KernelState → Prop) (view : ∀ {u}, SameProcessView u s → Q s → Q u)
    (step : ∀ {pre t v i u es}, pre.length < h.length → Invariant installed pre t v → SourceFacts pre t →
      Control.selected t → Solo pid1 t → t.RIP.toNat ∈ preds target.toNat →
      Engine.step P t (.run i) = .next u es → KernelTables t u ∧ (u.RIP = target → Q u → InputWriteOrigin pre t)) :
    Q s → InputWriteOrigin h s := by
  obtain ⟨lo,hi,saved,single,table,crypto,outside⟩ := ok
  obtain ⟨pre,e,idle,v,i,cut,before,run,on,ran,_,quiet,fromPC⟩ :=
    lastBranch inv src.extra.transfers src.prefixMachine lo hi saved single table crypto
      ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have mem : e.before.RIP.toNat ∈ preds target.toNat := by
    rcases fromPC with prev | direct
    · simp [preds, prev]
    · simp [preds, direct]
  have solo := dispatcher_solo before.endpoint on (outside _ mem)
  have len : pre.length < h.length := by simp [cut]
  obtain ⟨tables,carry⟩ := step len before (src_prefix src cut) on solo mem ran
  have next := solo.of_tables tables
  have passive : ∀ x ∈ idle, parentInstruction x = none := fun x m => (quiet x m).1
  obtain ⟨_,same,silent⟩ := passive_path (last_segment (e := e) (cut ▸ inv.reached)).2 next passive
  have atEnd : e.after.RIP = target := (congrArg (·.RIP) same.cpu).symm.trans pc
  intro q
  exact (carry atEnd (view same q)).after_run inv src cut solo next passive

abbrev FromReg (pc : BitVec 64) (r : Syntax.Reg) (F : BitVec 64 → Prop) :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP = pc →
    F (s.regValue r) → InputWriteOrigin h s

theorem keep {target p : BitVec 64} (r : Syntax.Reg) {F : BitVec 64 → Prop}
    (ok : BackOK target.toNat) (one : preds target.toNat = [p.toNat]) (keeps : KeepsReg p r)
    (prior : FromReg p r F) : FromReg target r F := by
  intro h s w inv src sel pc
  apply predecessor inv src sel pc ok (fun t => F (t.regValue r)) (regView r F)
  intro pre t v i u es _ before earlier on _ mem ran
  have ppc := pred1 mem one
  obtain ⟨tab,kept⟩ := keeps before on ppc ran
  exact ⟨tab,fun _ q => prior before earlier on ppc (by rwa [← kept])⟩

abbrev LowZero (v : BitVec 64) := v.extractLsb' 0 8 = 0

/-- A zero failure byte at 0x40338a comes from a nonnegative write result. -/
theorem dl38a : FromReg 0x40338a .rdx LowZero := by
  have p0 : FromReg 0x40337e .rax (·.msb = false) := @inputWrite_at_continuation
  have p1 : FromReg 0x403382 .rax (·.msb = false) := keep (target := 0x403382) (F := fun x => x.msb = false) .rax (by decide +kernel) (by decide +kernel)
    (keeps_fast F4011a0P08.row40337e reg40337e .rax (by decide)) @p0
  have p2 : FromReg 0x403384 .rax (·.msb = false) := keep (target := 0x403384) (F := fun x => x.msb = false) .rax (by decide +kernel) (by decide +kernel)
    (keeps_jump .rax) @p1
  have p3 : FromReg 0x403387 .rax (·.msb = false) := keep (target := 0x403387) (F := fun x => x.msb = false) .rax (by decide +kernel) (by decide +kernel)
    (keeps_fast F4011a0P08.row403384 reg403384 .rax (by decide)) @p2
  have p4 : FromReg 0x40338a .rax (·.msb = false) := keep (target := 0x40338a) (F := fun x => x.msb = false) .rax (by decide +kernel) (by decide +kernel)
    (keeps_fast F4011a0P08.row403387 reg403387 .rax (by decide)) @p3
  intro h s w inv src on pc zero
  obtain ⟨failed,st⟩ := postWriteAt inv src on (by rw [pc]; decide)
  have dl := st.hdl (by rw [pc]; decide)
  have ax := st.hrax (by rw [pc]; decide)
  have bound := (st.hr13Pos (by rw [pc]; decide)).2
  cases failed with
  | true => exact absurd (dl.symm.trans zero) (by decide)
  | false =>
    apply p4 inv src on pc
    change s.regValue .rax = s.regValue .r13 at ax
    rw [ax]
    exact BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)

/-- After OR combines the two status bytes in CL, CL = 0 implies DL was zero. -/
theorem cl392 : FromReg 0x403392 .rcx LowZero := by
  have dl38d : FromReg 0x40338d .rdx LowZero := keep (target := 0x40338d) (F := LowZero) .rdx (by decide +kernel) (by decide +kernel)
    (keeps_fast F4011a0P08.row40338a reg40338a .rdx (by decide)) @dl38a
  have dl390 : FromReg 0x403390 .rdx LowZero := keep (target := 0x403390) (F := LowZero) .rdx (by decide +kernel) (by decide +kernel)
    (keeps_fast F4011a0P08.row40338d reg40338d .rdx (by decide)) @dl38d
  intro h s w inv src on pc
  apply predecessor inv src on pc (by decide +kernel) (fun t => LowZero (t.regValue .rcx)) (regView .rcx LowZero)
  intro pre t v i u es _ before earlier sel solo mem ran
  have ip : t.RIP = 0x403390 := pred1 mem (by decide +kernel)
  obtain ⟨holds,_,ext,_,_⟩ := Launch.prep_pure_step Launch.prepRow403390 before.endpoint.refined.machine solo ip
    rfl (by decide +kernel) ran
  have write : u.regValue .rcx = mergeGPR 8
      (((Operand.reg 1 : Operand 8).read (attemptState t i.bits)) |||
       ((Operand.reg 2 : Operand 8).read (attemptState t i.bits))) (t.regValue .rcx) := holds.writes
  refine ⟨by unfold KernelTables; rw [ext],fun _ zero => dl390 before earlier sel ip ?_⟩
  unfold LowZero at *
  rw [write,Launch.mergeGPR8_extract] at zero
  have both : (t.regValue .rcx).extractLsb' 0 8 ||| (t.regValue .rdx).extractLsb' 0 8 = 0 := zero
  exact (BitVec.or_eq_zero_iff.mp both).2

end ProvableZdr.Gate.Proof.Sub.ChildSetup.WriteStatus
