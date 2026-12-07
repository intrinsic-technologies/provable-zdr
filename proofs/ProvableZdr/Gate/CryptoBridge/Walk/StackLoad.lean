import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RawBacking
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad
import ProvableZdr.Gate.CryptoBridge.Walk.PushSequence

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

private theorem physical {h e ret state initial f g n m tick live offset r p k} {w : Wrapper} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarLoad) (row : x.Registered (keyBodyTable w key))
    (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k)
    (ready : KeyReady live r p k) (ip : k.RIP = x.pc) (addr : x.addr r = stackPtr initial - BitVec.ofNat 64 offset)
    (fits : offset ≤ w.stackBudget) (top : x.bits / 8 ≤ offset + 8) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) r p k i t q u ∧ KeyReady live t q u ∧ (x.effect r).Holds r t := by
  have stack := stackOfValid w valid
  have mem := P256.Proofs.Program.stack_sub_readable stack fits top
  have read : MemReadable r (x.addr r) (x.bits/8) :=
    addr ▸ P256.Proofs.Program.readable_of_grow mem (fun a => (here.backed a).1)
  have resident := keyResidentAtCall w v rc ep call fp
  have watch (j : Nat) (hj : j < x.bits/8) : v.watch (x.addr r + BitVec.ofNat 64 j) := by
    apply ScalarStore.watchFootprint fp src resident
    · have small := read.low
      have jp : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add_of_lt (by rw [jp]; omega), jp]
      omega
    · apply stackBytesInside w v call stack fits top
      exact addr ▸ (show (Component.mem (x.addr r) (x.bits/8)).Covers _ from ⟨j, hj, rfl⟩)
  obtain ⟨t,q,u,owned,rt,rq,ru,flags,shadow,held⟩ := ScalarLoad.reached key v rc ep call machine valid fp
    src here row ip read watch ready.flags ready.shadowFlags
    ready.ram ready.shadow ready.kernel i
  exact ⟨t,q,u,owned,⟨rt,rq,ru,flags,shadow⟩,held⟩

/-- A decoded stack load preserves its input flags. The stack address comes
from the raw execution at the same tick and the bounds come from the call. -/
theorem stackLoad {h e ret state initial f g n m tick live offset} {w : Wrapper} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarLoad) (start : AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick x.pc live)
    (row : x.Registered (keyBodyTable w key))
    (position : ∃ s, Advances (returnBoundary initial) tick initial s ∧ x.addr s = stackPtr initial - BitVec.ofNat 64 offset)
    (fits : offset ≤ w.stackBudget) (top : x.bits / 8 ≤ offset + 8) :
    AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  apply start.advance src
  intro r p k here i
  obtain ⟨s, path, addr⟩ := position
  cases Option.some.inj (here.rawAdvances.1.symm.trans path)
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨t,q,u,owned,next,held⟩ := physical key v rc ep call machine valid fp src x row here (start.paired.2 here)
    (cur.fullCPU.rip.symm.trans (start.rip here)) addr fits top i
  exact ⟨t,q,u,owned,next,held.rip⟩

/-- Load from a fixed displacement of the current stack pointer. A destination other
than RSP preserves the measured stack depth for the next instruction. -/
theorem stackLoadAtDepth {h e ret state initial f g n m tick live offset depth displacement} {w : Wrapper} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarLoad) (row : x.Registered (keyBodyTable w key))
    (start : StackPush.Located (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick live x.pc depth)
    (address : ∀ s : RamState, x.addr s = stackPtr s + BitVec.ofNat 64 displacement)
    (slot : depth = offset + displacement) (other : x.dst ≠ 4)
    (fits : offset ≤ w.stackBudget) (top : x.bits / 8 ≤ offset + 8) :
    StackPush.Located (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) live (x.pc + BitVec.ofNat 64 x.length) depth := by
  let nextPC := x.pc + BitVec.ofNat 64 x.length
  have advance {r p k} (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (w.writeFootprint ((operation w).2.image.output e.after)
        (stackPtr e.after).toNat (stackPtr e.after).toNat) r p k i t q u ∧ KeyReady live t q u ∧
        t.RIP = nextPC ∧ stackPtr t = stackPtr initial - BitVec.ofNat 64 depth := by
    obtain ⟨ip,sp⟩ := start.position here
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have addr : x.addr r = stackPtr initial - BitVec.ofNat 64 offset := by
      rw [address,sp,slot,BitVec.ofNat_add,← BitVec.sub_sub]
      exact BitVec.sub_add_cancel _ _
    obtain ⟨t,q,u,owned,ready,held⟩ := physical key v rc ep call machine valid fp src x row here
      (start.paired.2 here) (cur.fullCPU.rip.symm.trans ip) addr fits top i
    refine ⟨t,q,u,owned,ready,held.rip,Eq.trans ?_ sp⟩
    exact held.agrees.read (n := 64) (r := 4) (by
      simp [ScalarLoad.effect,Effect.components]
      exact Ne.symm other)
  constructor
  · apply PairedPrefix.extend src start.paired (Nat.le_succ _)
    intro j r p k here lo hi _ i
    obtain rfl : j = tick := by omega
    obtain ⟨t,q,u,owned,ready,_⟩ := advance here i
    exact ⟨t,q,u,owned,ready⟩
  · intro r p k here
    apply here.afterOne src (fun t _ _ => t.RIP = nextPC ∧ stackPtr t = stackPtr initial - BitVec.ofNat 64 depth)
      (fun _ old => old)
    intro r p k before i
    obtain ⟨t,q,u,owned,_,pos⟩ := advance before i
    exact ⟨t,q,u,owned,pos⟩

end ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
