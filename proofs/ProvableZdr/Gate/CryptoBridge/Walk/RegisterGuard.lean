import ProvableZdr.Gate.CryptoBridge.Walk.Ordinary
import ProvableZdr.Gate.CryptoBridge.Walk.BlockReady
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreStep
import ProvableZdr.Gate.CryptoBridge.AesGcm.Branch
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Mov.Triple

namespace ProvableZdr.Gate.CryptoBridge
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Proof.Crypto Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Register instructions used to test, branch on and save wrapper arguments. -/
inductive GuardOp where
  | test64 (dst src : BitVec 5)
  | cmpImm (dst : BitVec 5) (value : BitVec 8)
  | mov64 (dst src : BitVec 5)
  | assign (next : BitVec 64) (dst : BitVec 5) (value : (Fin 16 → BitVec 64) → BitVec 64)
  | branch (op : AesGcm.DirectBranch) (len : Nat) (offset : BitVec 64)
  | cmov64 (cc : BitVec 4) (dst src : BitVec 5)

namespace GuardOp

def live (f : StatusFlag) : Prop := f ≠ .AF

def effect {σ} [PhysicalMemory σ] (pc : BitVec 64) : GuardOp → X86.State σ → Effect
  | .test64 dst src => testR64R64Effect pc dst src
  | .cmpImm dst val => cmpR64Imm8Effect pc dst val
  | .mov64 dst src => movR64R64Effect pc dst src
  | .assign next dst value => fun s =>
    { rip := next, writes := [⟨(Operand.reg dst : Operand 64), value (fun i => s.GPR[i])⟩] }
  | .branch op len off => op.effect pc len off
  | .cmov64 cc dst src => Lift.atFlags (condHolds cc) (cmovR64R64Effect pc 4 dst src)

def raw (pc : BitVec 64) : GuardOp → RamState → Prop
  | .branch op len off => op.guard pc len off
  | _ => fun s => s.RIP = pc

def process (pc : BitVec 64) : GuardOp → KernelState → Prop
  | .branch op len off => ForAllInputs (op.guard pc len off)
  | _ => fun s => s.RIP = pc

def CheckedOperands (pc : BitVec 64) : GuardOp → Prop
  | .branch op len off => (branchTarget pc len off).toNat < 2^32 ∧ .AF ∉ op.flags
  | .cmov64 cc _ _ => .AF ∉ Lift.condFlags cc
  | _ => True

structure Registered {text} (table : BodyTable text) (pc : BitVec 64) (op : GuardOp) : Prop where
  operands : CheckedOperands pc op
  row : ∃ row, table.lookup pc.toNat = some row ∧ BodyTable.OrdinaryRules row ∧
    row.ramGuard = op.raw pc ∧ row.guard = op.process pc ∧
    row.ramEffect = op.effect pc ∧ row.effect = op.effect pc ∧
    refusalFree row.bytes = true ∧ 0 < row.bytes.length ∧ row.bytes.length ≤ 15

theorem register {text} {table : BodyTable text} {pc op} {row}
    (found : table.lookup pc.toNat = some row) (operands : CheckedOperands pc op)
    (matchRow : (row.ramGuard, row.guard, row.ramEffect, row.effect) =
      (op.raw pc, op.process pc, op.effect pc, op.effect pc))
    (encoding : ScalarStore.ordinaryTag row && refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15) = true) :
    Registered table pc op := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at encoding
  obtain ⟨⟨tag, safe⟩, sz⟩ := encoding
  simp only [Prod.mk.injEq] at matchRow
  obtain ⟨rg, kp, re, ke⟩ := matchRow
  refine ⟨operands, row, found, ?_, rg, kp, re, ke, safe, sz⟩
  unfold ScalarStore.ordinaryTag at tag
  cases h : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs, re, ks, ke⟩
  | repeated _ _ _ _ _ _ => simp [h] at tag

private theorem guards {pc} (op : GuardOp) {r : RamState} {k : KernelState} (facts : CheckedOperands pc op)
    (rip : r.RIP = pc) (ip : k.RIP = pc) (i : StepInputs) : op.raw pc r ∧ op.process pc (attemptState k i.bits) := by
  cases op with
  | test64 | cmpImm | mov64 | assign | cmov64 => exact ⟨rip, ip⟩
  | branch op len off => exact op.pre rip ip facts.1 i

private theorem project {watch pc} (op : GuardOp) (operands : CheckedOperands pc op) {r k}
    (cpu : Ascon.AtCPU watch r k) (flags : SameFlags live r k) (i : StepInputs) :
    ProjectedEffects live r k (op.effect pc r) (op.effect pc (attemptState k i.bits)) := by
  have regs : r.GPR = (attemptState k i.bits).GPR := cpu.regs
  cases op with
  | branch op len offset =>
    exact op.projected pc len offset (fun f h => flags f (fun eq => operands.2 (eq ▸ h))) flags i
  | cmov64 cc dst src =>
    have decision : condHolds cc (StatusFlags.ofRFLAGS r.RFLAGS) =
        condHolds cc (StatusFlags.ofRFLAGS (attemptState k i.bits).RFLAGS) :=
      Lift.condHolds_congr cc (fun f h => flags f (fun eq => operands (eq ▸ h)))
    refine ⟨rfl, ?_, fun f hf => ⟨_, congrArg some (flags f hf), rfl⟩⟩
    simp only [effect, Lift.atFlags, cmovR64R64Effect, decision, Operand.read, regs]
  | mov64 d s =>
    exact ⟨rfl, by simp only [effect, movR64R64Effect, Operand.read, regs], fun f h => ⟨_, congrArg some (flags f h), rfl⟩⟩
  | assign next dst value =>
    exact ⟨rfl, by simp only [effect, regs], fun f hf => ⟨_, congrArg some (flags f hf), rfl⟩⟩
  | cmpImm d v =>
    refine ⟨rfl, rfl, fun f _ => ?_⟩
    refine ⟨(cmpSpec ((Operand.reg d : Operand 64).read (attemptState k i.bits)) (v.signExtend 64)).get f, ?_, ?_⟩ <;>
      cases f <;> simp only [effect, cmpR64Imm8Effect, Effect.flag, Operand.read, regs] <;> rfl
  | test64 d s =>
    refine ⟨rfl, rfl, fun f h => ?_⟩
    cases f <;> first | exact (h rfl).elim |
      refine ⟨_, ?_, rfl⟩; simp only [effect, testR64R64Effect, Effect.flag, Operand.read, regs]; rfl

private theorem registerWrites {pc} (op : GuardOp) (r : RamState) :
    ∀ wr ∈ (op.effect pc r).writes, wr.Full ∧ ∀ a, ¬ wr.component.Covers a := by
  cases op with
  | test64 | cmpImm => simp [effect, testR64R64Effect, cmpR64Imm8Effect]
  | branch op len off => cases op <;> simp [effect, AesGcm.DirectBranch.effect, jmpEffect, jccEffect, branchEffect]
  | cmov64 cc d src =>
    intro wr mem
    cases List.mem_singleton.mp mem
    exact ⟨by trivial, fun _ hit => hit.elim⟩
  | mov64 d s | assign _ d _ =>
    intro wr mem
    simp only [effect, movR64R64Effect, List.mem_singleton] at mem
    subst wr
    exact ⟨by trivial, fun _ hit => hit.elim⟩

theorem reachedEffect {h e ret state initial f g n m j r p k} {w : Wrapper}
    (key : (operation w).2.image ≠ .aesGcm) {args : (operation w).1}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
    {pc op} (reg : Registered (keyBodyTable w key) pc op) (ip : k.RIP = pc) (ready : KeyReady live r p k)
    (i : StepInputs) : ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      r p k i t q u ∧ KeyReady live t q u ∧ (op.effect pc r).Holds r t := by
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨row, lookup, rules, rg, kg, re, ke, free, len⟩ := reg.row
  obtain ⟨raw, kernel⟩ := op.guards reg.operands (cur.fullCPU.rip.trans ip) ip i
  have small := (op.guards reg.operands (cur.smallCPU.rip.trans ip) ip i).1
  have full := op.registerWrites (pc := pc) r
  obtain ⟨t, q, u, owned, a, b⟩ := here.ordinaryRow key v rc ep call machine valid fp src (ip ▸ lookup)
    rules free len ready.ram ready.shadow ready.kernel i (rg ▸ raw) (rg ▸ small) (kg ▸ kernel)
    (re ▸ ke ▸ op.project reg.operands cur.fullCPU ready.flags i)
    (re ▸ ke ▸ op.project reg.operands cur.smallCPU ready.shadowFlags i)
    (re ▸ fun wr mem => (full wr mem).1) (re ▸ fun wr mem a h => ((full wr mem).2 a h).elim)
  exact ⟨t, q, u, owned, ⟨a.ramReady, b.ramReady, a.kernelReady, a.flags, b.flags⟩, re ▸ a.ramHeld⟩

theorem reached {h e ret state initial f g n m j r p k} {w : Wrapper}
    (key : (operation w).2.image ≠ .aesGcm) {args : (operation w).1}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
    {pc op} (reg : Registered (keyBodyTable w key) pc op) (ip : k.RIP = pc) (ready : KeyReady live r p k)
    (i : StepInputs) : ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      r p k i t q u ∧ KeyReady live t q u := by
  obtain ⟨t, q, u, owned, next, _⟩ := reachedEffect key v rc ep call machine valid fp src here reg ip ready i
  exact ⟨t, q, u, owned, next⟩

end GuardOp
end ProvableZdr.Gate.CryptoBridge
