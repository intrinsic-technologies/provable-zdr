import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyRestores

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem releaseRow {w : Wrapper} (key : (operation w).2.image ≠ .aesGcm)
    (image : (operation w).2.image = .hkdf) :
    RegisterEffect.Registered (keyBodyTable w key) 0x20016682 0x20016689 (.write (fun _ => True)) ∧
    ∃ row, (keyBodyTable w key).lookup 0x20016682 = some row ∧ ∀ r t : RamState,
      (row.ramEffect r).Holds r t → stackPtr t = stackPtr r + 336 := by
  cases w <;> try contradiction
  all_goals exact ⟨by check_register_row,_,rfl,fun _ _ held => held.writes⟩

/-- From the output-copy exit, the ADD releases 336 bytes and the five
physical POPs bring RSP back to the saved nested return address. -/
theorem keyReleaseAndRestore {h e ret state initial f g n m w depth tick} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick GuardOp.live 0x20016682 (depth+376)) (fit : depth+40 ≤ w.stackBudget) :
    StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+6) GuardOp.live 0x20016692 depth := by
  obtain ⟨reg,row,found,inc⟩ := releaseRow key image
  have physical {r p k} (here : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u ∧
        KeyReady GuardOp.live t q u ∧ t.RIP = 0x20016689 ∧ stackPtr t = stackPtr initial - BitVec.ofNat 64 (depth+40) := by
    obtain ⟨pc,sp⟩ := base.position here
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    obtain ⟨t,q,u,owned,ready,ip,theRow,lookup,held,_⟩ := RegisterEffect.reached key v dep ep call machine valid fp src here reg
      (cur.fullCPU.rip.symm.trans pc) (base.paired.2 here) (output := GuardOp.live) (fun _ _ => trivial) i
    cases Option.some.inj (lookup.symm.trans found)
    refine ⟨t,q,u,owned,ready,ip,?_⟩
    rw [inc r t held,sp,show depth+376 = (depth+40)+336 by omega,BitVec.ofNat_add,← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ (336 : BitVec 64)
  apply keyFiveRestores key image v dep ep call machine valid fp src (tick := tick+1) _ fit
  constructor
  · apply PairedPrefix.extend src base.paired (by omega)
    intro j r p k here lo hi _ i
    obtain rfl : j = tick := by omega
    obtain ⟨t,q,u,owned,ready,_⟩ := physical here i
    exact ⟨t,q,u,owned,ready⟩
  · intro r p k here
    apply here.afterOne src (fun t _ _ => t.RIP = 0x20016689 ∧ stackPtr t = stackPtr initial - BitVec.ofNat 64 (depth+40))
      (fun _ old => old)
    intro r p k before i
    obtain ⟨t,q,u,owned,_,pos⟩ := physical before i
    exact ⟨t,q,u,owned,pos⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
