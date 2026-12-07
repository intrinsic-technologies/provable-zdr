import ProvableZdr.Gate.CryptoBridge.Walk.StackRow
import X86Proofs.Instructions.Pop.Triple

namespace ProvableZdr.Gate.CryptoBridge.StackPop
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Proof.Crypto Spec Spec.Gate
attribute [local instance] bodyBindings

abbrev Registered {text} (table : BodyTable text) (pc : BitVec 64) (len : Nat) (dst : BitVec 5) :=
  StackRow.Matched table pc (DataPopPre pc) (ForAllInputs (DataPopPre pc))
    (popR64Effect pc len dst) (popR64Effect pc len dst)

/-- Read the restored register, incremented stack pointer and fallthrough from
any of the three physical effects returned by the pairing. -/
theorem progress {σ} [PhysicalMemory σ] [MemoryLayout σ] {pc len dst} {s t : X86.State σ}
    (held : (popR64Effect pc len dst s).Holds s t) :
    (Operand.reg dst : Operand 64).read t = stackTop s ∧ stackPtr t = stackPtr s + 8 ∧
      t.RIP = pc + BitVec.ofNat 64 len :=
  ⟨held.writes.1, held.writes.2, held.rip⟩

private theorem project {pc len dst live} {r : RamState} {k : KernelState} {i : StepInputs}
    (sp : stackPtr (attemptState k i.bits) = stackPtr r)
    (word : memLoad r.external (stackPtr r) 64 = memLoad k.external (stackPtr r) 64)
    (flags : SameFlags live r k) : ProjectedEffects live r k (popR64Effect pc len dst r)
      (popR64Effect pc len dst (attemptState k i.bits)) := by
  refine ⟨rfl, ?_, fun f hf => ⟨_, congrArg some (flags f hf), rfl⟩⟩
  simp only [popR64Effect, sp, Operand.read]
  rw [word]

/-- POP restores the register from the old RSP and increments RSP. The
selected row gives all three effects for the same physical successors. -/
theorem reached {h e ret state initial f g n m j r p k live pc len dst} {w : Wrapper}
    (key : (operation w).2.image ≠ .aesGcm) {args : (operation w).1}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
    (row : Registered (keyBodyTable w key) pc len dst) (ip : k.RIP = pc) (ready : KeyReady live r p k)
    (readable : MemReadable r (stackPtr r) 8) (watched : ∀ j < 8, v.watch (stackPtr r + BitVec.ofNat 64 j))
    (i : StepInputs) : ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      r p k i t q u ∧ KeyReady live t q u ∧ (popR64Effect pc len dst r).Holds r t ∧
      (popR64Effect pc len dst p).Holds p q ∧ (popR64Effect pc len dst (attemptState k i.bits)).Holds k u := by
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨row, found, rules, rg, kg, re, ke, free, length⟩ := row.row
  have sp : stackPtr (attemptState k i.bits) = stackPtr r := congrArg (fun a => a[gprIndex 4]) cur.fullCPU.regs.symm
  have subSP : stackPtr p = stackPtr r := congrArg (fun a => a[gprIndex 4]) (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  obtain ⟨sub, low, canRead, word, smallWord⟩ := StackRow.readWord fp here cur.fullCPU cur.smallCPU readable watched
  have kernel : ForAllInputs (DataPopPre pc) (attemptState k i.bits) := by
    intro time pf
    letI := Platform.Profile.bindings time
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel time pf
    letI := dataModel time pf
    exact ⟨ip, sp ▸ low, sp ▸ canRead⟩
  have registers (wr : Write) (mem : wr ∈ (popR64Effect pc len dst r).writes) :
      wr.Full ∧ ∀ addr, ¬ wr.component.Covers addr := by
    simp only [popR64Effect, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨by trivial, fun _ h => h.elim⟩
  obtain ⟨t,q,u,owned,big,small⟩ := here.ordinaryRow key v rc ep call machine valid fp src (ip ▸ found)
    rules free length ready.ram ready.shadow ready.kernel i (rg ▸ ⟨cur.fullCPU.rip.trans ip, readable.low, readable.mem⟩)
    (rg ▸ ⟨cur.smallCPU.rip.trans ip, subSP ▸ sub.low, subSP ▸ sub.mem⟩) (kg ▸ kernel)
    (re ▸ ke ▸ project sp word ready.flags) (re ▸ ke ▸ project (sp.trans subSP.symm) (subSP ▸ smallWord) ready.shadowFlags)
    (re ▸ fun wr h => (registers wr h).1) (re ▸ fun wr h a cover => ((registers wr h).2 a cover).elim)
  exact ⟨t,q,u,owned,⟨big.ramReady,small.ramReady,big.kernelReady,big.flags,small.flags⟩,
    re ▸ big.ramHeld, re ▸ small.ramHeld, ke ▸ big.kernelHeld⟩

end ProvableZdr.Gate.CryptoBridge.StackPop
