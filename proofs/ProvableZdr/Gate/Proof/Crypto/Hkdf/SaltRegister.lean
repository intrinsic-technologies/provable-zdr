import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractSalt
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.BlockReady

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CryptoBridge LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Hkdf.Proofs.Common.ExtractCaller.Prepare Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

/-- TEST leaves AF undefined. The remaining five status flags are available at
the next instruction, including the ZF consumed by both conditional moves. -/
abbrev saltLive := GuardOp.live

inductive SaltRegister where
  | testSaltPointer | saltAddress | selectPointer | defaultLength | selectLength
  deriving DecidableEq

namespace SaltRegister

def pc : SaltRegister → BitVec 64
  | .testSaltPointer => 0x20001469 | .saltAddress => 0x2000146c | .selectPointer => 0x20001474
  | .defaultLength => 0x20001484 | .selectLength => 0x20001489

private def effect {σ} [PhysicalMemory σ] (op : SaltRegister) : X86.State σ → X86Proofs.Effect :=
  match op with
  | .testSaltPointer => testR64R64Effect op.pc 1 1
  | .saltAddress => leaR64Effect op.pc 6 (.sib 4 none 0 (.d32 296))
  | .selectPointer => atFlags (condHolds 5) (cmovR64R64Effect op.pc 4 6 1)
  | .defaultLength => movR32Imm32Effect op.pc 5 2 32
  | .selectLength => atFlags (condHolds 5) (cmovR64R64Effect op.pc 4 2 8)

theorem classified {p} (marked : p ∈ (middleRows 0x20001445 296).map _root_.Crypto.BlockRow.pc) :
    moveAt p = true ∨ ∃ op : SaltRegister, op.pc = p := by
  simp only [middleRows, List.map_cons, List.map_nil, _root_.Crypto.BlockRow.ofStep,
    List.mem_cons, List.not_mem_nil, or_false] at marked
  rcases marked with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact .inl (by decide +kernel) | exact .inr ⟨.testSaltPointer,rfl⟩
                  | exact .inr ⟨.saltAddress,rfl⟩ | exact .inr ⟨.selectPointer,rfl⟩
                  | exact .inr ⟨.defaultLength,rfl⟩ | exact .inr ⟨.selectLength,rfl⟩

private theorem rulesOfTag {row : LinkedRule hkdfText} (tag : ScalarStore.ordinaryTag row = true) :
    BodyTable.OrdinaryRules row := by
  unfold ScalarStore.ordinaryTag at tag
  cases h : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs, re, ks, ke⟩
  | repeated _ _ _ _ _ _ => simp [h] at tag

private theorem registered (op : SaltRegister) :
    ∃ row, HkdfBody.table.lookup op.pc.toNat = some row ∧ BodyTable.OrdinaryRules row ∧
      refusalFree row.bytes = true ∧ (0 < row.bytes.length ∧ row.bytes.length ≤ 15) ∧
      row.ramGuard = (fun r => r.RIP = op.pc) ∧ row.guard = (fun k => k.RIP = op.pc) ∧
      row.ramEffect = op.effect ∧ row.effect = op.effect := by
  cases op
  all_goals
    refine ⟨_, rfl, ?_, rfl, by decide, rfl, rfl, rfl, rfl⟩
    exact rulesOfTag rfl

private theorem projected {watch r k} (op : SaltRegister) (cmov : op = .selectPointer ∨ op = .selectLength) (cpu : Ascon.AtCPU watch r k)
    (flags : SameFlags saltLive r k) (i : StepInputs) :
    ProjectedEffects saltLive r k (op.effect r) (op.effect (attemptState k i.bits)) := by
  have reg (j : BitVec 5) : (Operand.reg j : Operand 64).read r =
      (Operand.reg j : Operand 64).read (attemptState k i.bits) := by
    change r.GPR[gprIndex j] = k.GPR[gprIndex j]
    rw [cpu.regs]
    rfl
  have cond : condHolds 5 (StatusFlags.ofRFLAGS r.RFLAGS) =
      condHolds 5 (StatusFlags.ofRFLAGS (attemptState k i.bits).RFLAGS) := by
    change Bool.not (StatusFlags.ofRFLAGS r.RFLAGS).ZF = Bool.not (StatusFlags.ofRFLAGS k.RFLAGS).ZF
    exact congrArg Bool.not (flags .ZF (by intro h; cases h))
  rcases cmov with rfl | rfl
  all_goals
    refine ⟨rfl, ?_, fun f hf => ⟨_, congrArg some (flags f hf), rfl⟩⟩
    simp only [effect, atFlags, cmovR64R64Effect, cond, reg]

theorem physical {h e ret cursor initial f g n m j r p k} {args : ExtractArgs}
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before cursor)
    (call : CryptoCall .hkdf e ret) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach HkdfBody.table
      (Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
    (op : SaltRegister) (position : k.RIP = op.pc) (ready : KeyReady saltLive r p k) (i : StepInputs) :
    ∃ t q u, KeyOwned HkdfBody.table (returnBoundary initial) v.watch
      (Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      r p k i t q u ∧ KeyReady saltLive t q u := by
  by_cases cmov : op = .selectPointer ∨ op = .selectLength
  case neg =>
    have shared : ∃ g : GuardOp, g.Registered HkdfBody.table op.pc := by
      cases op with
      | testSaltPointer => exact ⟨.test64 1 1, GuardOp.register rfl trivial rfl rfl⟩
      | saltAddress => exact ⟨.assign 0x20001474 6 (fun g => g 4 + 296), GuardOp.register rfl trivial rfl rfl⟩
      | defaultLength => exact ⟨.assign 0x20001489 2 (fun _ => 32), GuardOp.register rfl trivial rfl rfl⟩
      | selectPointer => exact (cmov (.inl rfl)).elim
      | selectLength => exact (cmov (.inr rfl)).elim
    obtain ⟨_,registered⟩ := shared
    exact GuardOp.reached (w := .extract) (by decide) v dep ep call machine valid fp src here registered position ready i
  obtain ⟨row, found, rules, free, len, raw, kernel, re, ke⟩ := registered op
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  have written : ∀ w ∈ (op.effect r).writes, w.Full ∧ ∀ a, ¬ w.component.Covers a := by
    intro w mem
    cases op <;> first | exact (List.not_mem_nil mem).elim
                       | (cases List.mem_singleton.mp mem; exact ⟨by trivial, fun _ h => h.elim⟩)
  obtain ⟨t,q,u,step,big,small⟩ := here.ordinaryRow (w := .extract) (by decide) v dep ep call machine valid fp src
    (position ▸ found) rules free len ready.ram ready.shadow ready.kernel i
    (raw ▸ cur.fullCPU.rip.trans position) (raw ▸ cur.smallCPU.rip.trans position) (kernel ▸ position)
    (re ▸ ke ▸ projected op cmov cur.fullCPU ready.flags i) (re ▸ ke ▸ projected op cmov cur.smallCPU ready.shadowFlags i)
    (re ▸ fun w hw => (written w hw).1) (re ▸ fun w hw a hit => ((written w hw).2 a hit).elim)
  exact ⟨t, q, u, step, big.ramReady, small.ramReady, big.kernelReady, big.flags, small.flags⟩

end SaltRegister

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
