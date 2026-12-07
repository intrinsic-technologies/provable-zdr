import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import P256.Proofs.Program.StackBuffer

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

abbrev outerFrame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

abbrev BodyAt (w : Wrapper) (key : (operation w).2.image ≠ .aesGcm) {e : Edge} {r} (v : EntryView e.after r)
    (tick : Nat) (pc : BitVec 64) (flags : StatusFlag → Prop) :=
  RegisterEffect.AtPC (keyBodyTable w key) (outerFrame w e) (returnBoundary r) v.watch r (runnerRAM v) e.after tick pc flags

structure StackAt {w key} {e : Edge} {initial} (v : EntryView e.after initial)
    (origin : RamState) (tick : Nat) (pc : BitVec 64) (live : StatusFlag → Prop) (depth : Nat) : Prop where
  atPC : BodyAt w key v tick pc live
  position : ∀ {r p k}, KeyReach (keyBodyTable w key) (outerFrame w e) (returnBoundary initial)
    v.watch initial (runnerRAM v) e.after tick r p k → stackPtr r = stackPtr origin - BitVec.ofNat 64 depth

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
  (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include key v rc ep call machine valid fp src in
theorem StackAt.push {start tick pc live depth target value s reserve} (path : Advances (returnBoundary initial) start initial s)
    (lo : start ≤ tick) (base : StackAt (w := w) (key := key) v s tick pc live depth)
    (row : StackPush.Registered (keyBodyTable w key) pc target value) (stack : Stack.Valid s reserve)
    (pages : (Stack.region s reserve).Avoids P256.Spec.Program.Routines.InPageTables)
    (inside : ∀ a, (Stack.region s reserve).Contains a → outerFrame w e a)
    (fits : depth+8 ≤ reserve) (aligned : depth%8 = 0) :
    StackAt (w := w) (key := key) v s (tick+1) target live (depth+8) := by
  obtain ⟨next,position⟩ := StackPush.pushWithin key v rc ep call machine valid fp src path stack pages inside
    base.atPC base.position row lo fits aligned
  exact ⟨next,position⟩

include key v rc ep call machine valid fp src in
theorem pushes {sites pc stop start tick live depth s reserve} (sequence : StackPush.Sequence (keyBodyTable w key) sites pc stop)
    (path : Advances (returnBoundary initial) start initial s) (lo : start ≤ tick)
    (base : StackAt (w := w) (key := key) v s tick pc live depth) (stack : Stack.Valid s reserve)
    (pages : (Stack.region s reserve).Avoids P256.Spec.Program.Routines.InPageTables)
    (inside : ∀ a, (Stack.region s reserve).Contains a → outerFrame w e a) (fits : depth+8*sites.length ≤ reserve)
    (alignment : depth%8 = 0) : StackAt (w := w) (key := key) v s (tick+sites.length) stop live (depth+8*sites.length) := by
  obtain ⟨next,position⟩ := StackPush.Sequence.runWithin key v rc ep call machine valid fp src path stack pages inside
    sequence base.atPC base.position lo fits alignment
  exact ⟨next,position⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
