import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerTrace
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Base

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Caller
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup CryptoBridge
open Sub.Kept

theorem load_view {s u : KernelState} (view : SameProcessView s u) (a : BitVec 64) (n : Nat) :
    memLoad u.external a n = memLoad s.external a n := by
  apply memLoad_congr
  intro i _
  unfold memByte
  rw [Memory.physicalRead_eq, Memory.physicalRead_eq, Memory.readByte_eq, Memory.readByte_eq,
    view.space, view.backing]

theorem byte_view {s u : KernelState} (view : SameProcessView s u) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  simp only [Control.gateByte, KernelData.task?, KernelData.space?, view.tasks, view.spaces, view.backing]

private theorem operand_view {s u : KernelState} (view : SameProcessView s u) {n} (op : Operand n) :
    op.read u = op.read s := by
  cases op <;> first | exact load_view view _ _ | rw [view.cpu]; rfl

private theorem writes_view {s u : KernelState} (view : SameProcessView s u) (writes : List Write)
    (stored : Write.AllHold s writes) : Write.AllHold u writes := by
  induction writes with
  | nil => trivial
  | cons wr ws ih =>
    cases ws with
    | nil => exact (operand_view view wr.dst).trans stored
    | cons wr' ws => exact ⟨(operand_view view wr.dst).trans stored.1, ih stored.2⟩

structure KeptMem (s t : KernelState) : Prop where
  load (a : BitVec 64) (n : Nat) : memLoad t.external a n = memLoad s.external a n
  byte (a : Nat) : Control.gateByte t a = Control.gateByte s a

theorem KeptMem.trans {a b c : KernelState} (m : KeptMem a b) (n : KeptMem b c) : KeptMem a c :=
  ⟨fun x k => (n.load x k).trans (m.load x k), fun x => (n.byte x).trans (m.byte x)⟩

theorem Trace.split {pc pcs s t} (tr : Trace (pc :: pcs) s t) :
    ∃ u, Insn pc s u ∧ Trace pcs u t := by cases tr with | cons op rest => exact ⟨_, op, rest⟩

theorem Trace.done {s t} (tr : Trace [] s t) : s = t := by cases tr; rfl

theorem regularFast (row : Census.FastEffectSite) {h s w i u es}
    (iv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = row.pc)
    (st : Engine.step P s (.run i) = .next u es) : KernelTables s u :=
  kernelTables_of_effect (row.step iv.endpoint.refined.machine sel ip st).1

theorem regularJump (f : JumpForm) {pc : BitVec 64} (check : f.check pc = true)
    (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat < 0x407000) {h s w i u es}
    (iv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (st : Engine.step P s (.run i) = .next u es) : KernelTables s u := by
  have ext := (Receive.jumpForm_step_exact f iv.endpoint.refined.machine sel (ip ▸ lo)
    (ip ▸ hi) (ip ▸ check) st).2.1
  simp [KernelTables, ext]

/-- Register and flag results after a read-only ordinary instruction. -/
theorem Insn.fast {s t} (row : Census.FastEffectSite) (atPC : Insn row.pc s t)
    (regs : List Syntax.Reg)
    (assigned : ∀ i : StepInputs, effectWithin regs (row.effect (attemptState s i.bits)) = true)
    (noStore : ∀ i : StepInputs, (row.effect (attemptState s i.bits)).writes.flatMap writeBytes = []) :
    ∃ i : StepInputs, Write.AllHold t (row.effect (attemptState s i.bits)).writes ∧
      (row.effect (attemptState s i.bits)).FlagsHold t ∧
      (∀ r ∉ regs, t.regValue r = s.regValue r) ∧ KeptMem s t := by
  obtain ⟨h,w,i,u,es,iv,sel,pc,st,view⟩ := atPC
  obtain ⟨_, ef, bytes, ext⟩ := AttestEnc.fast_step_mem row iv.endpoint.refined.machine sel pc st
  rw [noStore] at ext
  have eq : u.external = s.external := ext
  refine ⟨i, writes_view view _ ef.writes, ?_, ?_, ?_⟩
  · have flags := ef.flags
    unfold Effect.FlagsHold at flags ⊢
    rw [show t.RFLAGS = u.RFLAGS from (congrArg State.RFLAGS view.cpu).trans rfl]
    exact flags
  · intro r off
    calc t.regValue r = u.regValue r := (congrArg (fun x : KernelState => x.regValue r) view.cpu).trans rfl
         _ = s.regValue r := regValue_of_holds ef (assigned i) r off
  · refine ⟨fun a n => (load_view view a n).trans (by rw [eq]), fun a => (byte_view view a).trans ?_⟩
    unfold Control.gateByte
    rw [eq]

theorem Insn.pc {pc s t} (op : Insn pc s t) : s.RIP = pc := by
  obtain ⟨_, _, _, _, _, _, _, eq, _⟩ := op
  exact eq

theorem Insn.stack {pc s t} (op : Insn pc s t) (inside : 0x4011b1 ≤ pc.toNat ∧ pc.toNat ≤ 0x4057e4) :
    s.regValue .rsp = 0x4479d0 := by
  obtain ⟨_, _, _, _, _, iv, sel, eq, _⟩ := op
  exact Key.rsp_body iv sel (eq ▸ inside.1) (eq ▸ inside.2)

/-- A conditional jump whose next observed PC differs from the failure target fell through. -/
theorem Insn.fell {s t : KernelState} {pc next : BitVec 64} (op : Insn pc s t)
    (cc : BitVec 4) (disp : BitVec 32) (checked : (JumpForm.jcc32 cc disp).check pc = true)
    (inside : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000)
    (different : (JumpForm.jcc32 cc disp).target pc ≠ next) (nextPC : t.RIP = next) :
    condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = false ∧
    (∀ r, t.regValue r = s.regValue r) ∧ KeptMem s t := by
  obtain ⟨_, _, i, u, _, iv, sel, eq, st, view⟩ := op
  obtain ⟨_, ext, gpr, dest⟩ := Receive.jumpForm_step_exact (.jcc32 cc disp)
    iv.endpoint.refined.machine sel (eq ▸ inside.1) (eq ▸ inside.2) (eq ▸ checked) st
  refine ⟨?_, ?_, ?_⟩
  · cases test : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
    | false => rfl
    | true =>
      have zero : u.RIP = (.jcc32 cc disp : JumpForm).target pc := by simpa [test, eq] using dest
      exact (different (zero.symm.trans (((congrArg State.RIP view.cpu).trans rfl).symm.trans nextPC))).elim
  · intro r
    exact ((congrArg (fun x : KernelState => x.regValue r) view.cpu).trans rfl).trans (Key.reg_gpr gpr r)
  · exact ⟨fun a n => (load_view view a n).trans (by rw [ext]), fun a =>
      (byte_view view a).trans (by unfold Control.gateByte; rw [ext])⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Caller
