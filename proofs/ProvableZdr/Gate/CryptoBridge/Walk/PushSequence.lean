import ProvableZdr.Gate.CryptoBridge.Walk.StackPush
import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix
import ProvableZdr.Gate.CryptoBridge.Walk.StackBounds
import ProvableZdr.Gate.CryptoBridge.Walk.RawBacking

namespace ProvableZdr.Gate.CryptoBridge.StackPush
open Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Proof.Crypto Spec Spec.Gate
attribute [local instance] bodyBindings

/-- The RIP and stack depth at the end of a physically paired entry prefix. -/
structure Located {text} (table : BodyTable text) (inside : Nat → Prop) (b : ReturnBoundary) (watch : BitVec 64 → Prop)
    (initial small : RamState) (origin : KernelState) (tick : Nat) (live : StatusFlag → Prop) (pc : BitVec 64) (depth : Nat) : Prop where
  paired : PairedPrefix table inside b watch initial small origin tick live
  position : ∀ {r p k}, KeyReach table inside b watch initial small origin tick r p k →
    r.RIP = pc ∧ stackPtr r = stackPtr initial - BitVec.ofNat 64 depth

/-- Both instruction addresses and the source of the stored 64-bit word. -/
structure Site where
  pc : BitVec 64
  target : BitVec 64
  value : StoreSource 64

inductive Sequence {text} (table : BodyTable text) : List Site → BitVec 64 → BitVec 64 → Prop where
  | stop {pc} : Sequence table [] pc pc
  | cons {site rest finish} (head : Registered table site.pc site.target site.value)
      (tail : Sequence table rest site.target finish) : Sequence table (site :: rest) site.pc finish

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
  (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

private abbrev owned (w : Wrapper) (e : Edge) :=
  w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat

include key v rc ep call machine valid fp src in
theorem Located.atPush {tick live pc target value depth}
    (start : Located (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick live pc depth)
    (site : Registered (keyBodyTable w key) pc target value)
    (pages : (Stack.region initial w.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables)
    (fits : depth+8 ≤ w.stackBudget) (aligned : depth % 8 = 0)
    {r p k} (here : KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (owned w e) r p k i t q u ∧
      KeyReady live t q u ∧ pushAddr r = stackPtr initial - BitVec.ofNat 64 (depth+8) ∧
      (effect target value r).Holds r t ∧ (effect target value p).Holds p q ∧
      (effect target value (attemptState k i.bits)).Holds k u := by
  obtain ⟨ip, stack⟩ := start.position here
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  have addr : pushAddr r = stackPtr initial - BitVec.ofNat 64 (depth+8) := by
    rw [pushAddr, stack, BitVec.sub_sub, BitVec.ofNat_add]
    rfl
  have writable := P256.Proofs.Program.stack_sub_writable8 (stackOfValid w valid) pages fits (by omega)
  have mem := P256.Proofs.Program.writable_of_grow writable (fun a => (here.backed a).1)
  have data : DataWritable r (pushAddr r) 8 := addr ▸ ⟨mem.low, mem.mem, mem.tables⟩
  obtain ⟨t,q,u,paired,ready,held,shadow,kernel⟩ := reached key v rc ep call machine valid fp src here site
    (cur.fullCPU.rip.symm.trans ip) (start.paired.2 here) data
    (fun a hit => stackBytesInsideEntry w v (stackOfValid w valid) fits (by omega) (addr ▸ hit)) i
  exact ⟨t,q,u,paired,ready,addr,held,shadow,kernel⟩

include key v rc ep call machine valid fp src in
theorem Located.push {tick live pc target value depth}
    (start : Located (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick live pc depth)
    (site : Registered (keyBodyTable w key) pc target value)
    (pages : (Stack.region initial w.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables)
    (fits : depth+8 ≤ w.stackBudget) (aligned : depth % 8 = 0) :
    Located (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+1) live target (depth+8) := by
  have step {r p k} (here : KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (owned w e) r p k i t q u ∧
        KeyReady live t q u ∧ t.RIP = target ∧ stackPtr t = stackPtr initial - BitVec.ofNat 64 (depth+8) := by
    obtain ⟨t,q,u,paired,ready,addr,held,_⟩ :=
      start.atPush key v rc ep call machine valid fp src site pages fits aligned here i
    exact ⟨t,q,u,paired,ready,held.rip,held.writes.1.trans addr⟩
  constructor
  · apply PairedPrefix.extend src start.paired (by omega)
    intro j r p k here lo hi _ i
    obtain rfl : j = tick := by omega
    obtain ⟨t,q,u,paired,ready,_⟩ := step here i
    exact ⟨t,q,u,paired,ready⟩
  · intro r p k here
    apply here.afterOne src (fun r _ _ => r.RIP = target ∧ stackPtr r = stackPtr initial - BitVec.ofNat 64 (depth+8))
      (fun _ old => old)
    intro r p k prev i
    obtain ⟨t,q,u,paired,_,atEnd⟩ := step prev i
    exact ⟨t,q,u,paired,atEnd⟩

include key v rc ep call machine valid fp src in
theorem Sequence.run {sites pc stop tick live depth}
    (seq : Sequence (keyBodyTable w key) sites pc stop)
    (start : Located (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick live pc depth)
    (pages : (Stack.region initial w.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables)
    (fits : depth+8*sites.length ≤ w.stackBudget) (aligned : depth % 8 = 0) :
    Located (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+sites.length) live stop (depth+8*sites.length) := by
  induction seq generalizing tick depth with
  | stop => simpa using start
  | @cons site rest stop head tail ih =>
    simp only [List.length_cons] at fits ⊢
    have next := start.push key v rc ep call machine valid fp src head pages (by omega) aligned
    have fin := ih next (by omega) (by omega)
    rwa [show tick + (rest.length+1) = tick+1+rest.length by omega, show depth + 8*(rest.length+1) = depth+8+8*rest.length by omega]

end
end ProvableZdr.Gate.CryptoBridge.StackPush
