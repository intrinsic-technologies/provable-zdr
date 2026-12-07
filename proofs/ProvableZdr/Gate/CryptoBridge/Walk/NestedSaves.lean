import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.PushSequence
import P256.Proofs.Program.StackBuffer

namespace ProvableZdr.Gate.CryptoBridge.StackPush
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

private abbrev owned (w : Wrapper) (e : Edge) :=
  w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
  (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
variable {before callee reserve}
  (entry : Advances (returnBoundary initial) before initial callee)
  (stack : Stack.Valid callee reserve)
  (pages : (Stack.region callee reserve).Avoids P256.Spec.Program.Routines.InPageTables)
  (inside : ∀ a, (Stack.region callee reserve).Contains a → owned w e a)

include key v rc ep call machine valid fp src entry stack pages inside in
/-- Execute a register save or an interior CALL using the current callee's
stack contract. The outer wrapper may have reached it through any call chain. -/
theorem pushWithin {tick live pc target value depth}
    (start : RegisterEffect.AtPC (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick pc live)
    (slot : ∀ {r p k}, KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k → stackPtr r = stackPtr callee - BitVec.ofNat 64 depth)
    (site : Registered (keyBodyTable w key) pc target value) (past : before ≤ tick)
    (fits : depth+8 ≤ reserve) (aligned : depth % 8 = 0) :
    RegisterEffect.AtPC (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+1) target live ∧
    ∀ {r p k}, KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+1) r p k → stackPtr r = stackPtr callee - BitVec.ofNat 64 (depth+8) := by
  have step {r p k} (here : KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (owned w e) r p k i t q u ∧
        KeyReady live t q u ∧ t.RIP = target ∧ stackPtr t = stackPtr callee - BitVec.ofNat 64 (depth+8) := by
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have addr : pushAddr r = stackPtr callee - BitVec.ofNat 64 (depth+8) := by
      rw [pushAddr,slot here,BitVec.sub_sub,BitVec.ofNat_add]
      rfl
    have wr := writable_of_grow (stack_sub_writable8 stack pages fits (by omega)) (here.backedSince entry past)
    have data : DataWritable r (pushAddr r) 8 := addr ▸ ⟨wr.low,wr.mem,wr.tables⟩
    obtain ⟨t,q,u,paired,ready,held,_⟩ := reached key v rc ep call machine valid fp src here site
      (cur.fullCPU.rip.symm.trans (start.rip here)) (start.paired.2 here) data (fun a hit => by
        apply inside
        obtain ⟨i,short,rfl⟩ := hit
        rw [addr]
        apply stack_buffer_contains stack fits (len := 8) (by omega)
        exact memoryRegion_contains_add (stack_buffer_bounded stack fits (len := 8) (by omega))
          (Nat.le_refl _) (Nat.le_refl _) short) i
    exact ⟨t,q,u,paired,ready,held.rip,held.writes.1.trans addr⟩
  constructor
  · apply start.advance src
    intro r p k here i
    obtain ⟨t,q,u,paired,ready,ip,_⟩ := step here i
    exact ⟨t,q,u,paired,ready,ip⟩
  · intro r p k here
    apply here.afterOne src (fun r _ _ => stackPtr r = stackPtr callee - BitVec.ofNat 64 (depth+8))
      (fun _ old => old)
    intro r p k prev i
    obtain ⟨t,q,u,paired,_,_,sp⟩ := step prev i
    exact ⟨t,q,u,paired,sp⟩

include key v rc ep call machine valid fp src entry stack pages inside in
/-- Pair every save in a nested prologue using the raw callee entry's reserve
and containment in the outer invocation's owned memory. -/
theorem Sequence.runWithin {sites pc stop tick live depth}
    (seq : Sequence (keyBodyTable w key) sites pc stop)
    (start : RegisterEffect.AtPC (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick pc live)
    (slot : ∀ {r p k}, KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k → stackPtr r = stackPtr callee - BitVec.ofNat 64 depth)
    (past : before ≤ tick) (fits : depth+8*sites.length ≤ reserve) (aligned : depth % 8 = 0) :
    RegisterEffect.AtPC (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+sites.length) stop live ∧
    ∀ {r p k}, KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+sites.length) r p k →
        stackPtr r = stackPtr callee - BitVec.ofNat 64 (depth+8*sites.length) := by
  induction seq generalizing tick depth with
  | stop => simpa using And.intro start @slot
  | @cons site rest stop head tail ih =>
    simp only [List.length_cons] at fits ⊢
    obtain ⟨middle,sp⟩ := pushWithin key v rc ep call machine valid fp src entry stack pages inside start
      (@slot) head past (by omega) aligned
    have finish := ih middle (@sp) (by omega) (by omega) (by omega)
    rwa [show tick+(rest.length+1) = tick+1+rest.length by omega,
      show depth+8*(rest.length+1) = depth+8+8*rest.length by omega]

end
end ProvableZdr.Gate.CryptoBridge.StackPush
