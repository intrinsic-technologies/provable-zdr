import Hkdf.Proofs.Common.SHA256.Loop
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.LoopCompare
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.SHA256 Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem controlRows {w} (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf) :
    RegisterEffect.Registered (keyBodyTable w key) 0x2000bd92 0x2000bd96 (.write (fun _ => True)) ∧
    (GuardOp.branch (.conditional 5) 6 ((0xffffd86c : BitVec 32).signExtend 64)).Registered (keyBodyTable w key) 0x2000bd9e := by
  cases w <;> try contradiction
  all_goals exact ⟨by check_register_row, GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl⟩

/-- Pair the pointer increment, its comparison with the saved end pointer,
and the loop branch for the same raw iteration and every peer schedule. -/
theorem physicalControl {w h e ret state initial f g n m tick callee s iv hash bytes index count}
    {args : (operation w).1} (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CompressionPre callee (returnBoundary initial) iv bytes count) (st : LoopState callee s hash index count)
    (ip : s.RIP = 0x2000bd92) (inRange : index < count) (path : Advances (returnBoundary initial) tick initial s)
    (watch : ∀ j < 288, v.watch (stackPtr callee - 336 + BitVec.ofNat 64 j))
    (base : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick deadFlags) :
    ∃ t, Advances (returnBoundary initial) 3 s t ∧ LoopState callee t hash (index+1) count ∧
      t.RIP = (if index+1 = count then 0x2000bda4 else 0x20009610) ∧
      PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
        e.after (tick+3) GuardOp.live := by
  obtain ⟨t,steps,after,target,cmp,jump,one,_,_,ipc,read,_,_,sp⟩ := loop_control_observed pre st ip inRange
  let atSite := RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
    (runnerRAM v) e.after
  have start : atSite tick 0x2000bd92 deadFlags := by
    refine ⟨base,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    exact ip
  obtain ⟨add,branch⟩ := controlRows key image
  have atCmp : atSite (tick+1) 0x2000bd96 deadFlags := start.step key v dep ep call machine valid fp src add (fun _ _ => trivial)
  have atJump : atSite (tick+2) 0x2000bd9e GuardOp.live := by
    apply atCmp.advance src
    intro r p k here i
    cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans one))
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    apply loopCompare key image v dep ep call machine valid fp src here (cur.fullCPU.rip.symm.trans ipc)
      (atCmp.paired.2 here) read _ i
    intro j hj
    rw [sp,BitVec.add_assoc]
    simpa only [BitVec.ofNat_add,BitVec.ofNat_eq_ofNat] using watch (200+j) (by omega)
  refine ⟨t,steps,after,target,?_⟩
  apply PairedPrefix.extend src atJump.paired (by omega)
  intro j r p k here lo hi rd i
  obtain rfl : j = tick+2 := by omega
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  exact GuardOp.reached key v dep ep call machine valid fp src here branch
    (cur.fullCPU.rip.symm.trans (atJump.rip here)) rd i

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
