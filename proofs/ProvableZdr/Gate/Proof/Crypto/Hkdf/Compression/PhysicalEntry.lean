import Hkdf.Proofs.Common.SHA256.Entry.Save
import ProvableZdr.Gate.CryptoBridge.Walk.PushSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.SHA256 Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private def saves : List StackPush.Site :=
  [⟨0x200095c9,0x200095ca,.reg 5⟩, ⟨0x200095ca,0x200095cc,.reg 15⟩,
   ⟨0x200095cc,0x200095ce,.reg 14⟩, ⟨0x200095ce,0x200095d0,.reg 13⟩,
   ⟨0x200095d0,0x200095d2,.reg 12⟩, ⟨0x200095d2,0x200095d3,.reg 3⟩]

private theorem entryRows {w} (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf) :
    RegisterEffect.Registered (keyBodyTable w key) 0x200095c0 0x200095c3 (.write GuardOp.live) ∧
    (GuardOp.branch (.conditional 4) 6 0x280f).Registered (keyBodyTable w key) 0x200095c3 ∧
    StackPush.Sequence (keyBodyTable w key) saves 0x200095c9 0x200095d3 ∧
    RegisterEffect.Registered (keyBodyTable w key) 0x200095d3 0x200095da (.write (fun _ => True)) := by
  cases w <;> try contradiction
  all_goals
    refine ⟨?_, GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl, ?_, by check_register_row⟩
    · apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) rfl
      intro r
      refine ⟨_, rfl, ?_⟩
      intro f hf
      cases f <;> first | rfl | exact False.elim (hf rfl)
    · repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
      exact .stop

/-- A nonempty compression invocation reaches the first setup row after the
count test, branch, six register saves, and allocation of its 288 local bytes. -/
theorem physicalEntry {w h e ret state initial f g n m tick s iv bytes count depth live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CompressionPre s (returnBoundary initial) iv bytes count) (positive : 0 < count)
    (path : Advances (returnBoundary initial) tick initial s) (sp : stackPtr s = stackPtr initial - BitVec.ofNat 64 depth)
    (pages : (Stack.region initial w.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables)
    (fits : depth+48 ≤ w.stackBudget) (aligned : depth % 8 = 0)
    (base : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick 0x200095c0 live) :
    RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+9) 0x200095da GuardOp.live := by
  obtain ⟨test,branch,saved,allocate⟩ := entryRows key image
  have tested := base.step key v dep ep call machine valid fp src test (after := GuardOp.live) (fun _ h => h)
  obtain ⟨first,steps,_,ip,agrees⟩ := entry_branch pre
  have atSaves : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+2) GuardOp.live 0x200095c9 depth := by
    constructor
    · apply PairedPrefix.extend src tested.paired (by omega)
      intro j r p k here lo hi rd i
      obtain rfl : j = tick+1 := by omega
      obtain ⟨_,_,_,_,cur⟩ := here.cursor src
      exact GuardOp.reached key v dep ep call machine valid fp src here branch
        (cur.fullCPU.rip.symm.trans (tested.rip here)) rd i
    · intro r p k here
      cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans steps))
      exact ⟨by simpa [Nat.ne_of_gt positive] using ip,(agrees.read (n := 64) (r := 4) (by simp)).trans sp⟩
  have atAlloc := saved.run key v dep ep call machine valid fp src atSaves pages fits aligned
  have start : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+8) 0x200095d3 GuardOp.live := ⟨atAlloc.paired,fun h => (atAlloc.position h).1⟩
  exact start.step key v dep ep call machine valid fp src allocate (fun _ _ => trivial)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
