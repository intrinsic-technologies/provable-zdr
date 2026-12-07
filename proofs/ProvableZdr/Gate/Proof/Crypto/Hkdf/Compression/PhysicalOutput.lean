import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Output
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs.Common.SHA256 Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private def savedHash := (⟨0x2000bda4,8,.sib 4 none 0 (.d32 192),64,7⟩ : ScalarLoad)

private theorem outputPacket {w} (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf) :
    savedHash.Registered (keyBodyTable w key) ∧ ∀ j : Fin 8, ∃ (x : ScalarStore) (val : StoreSource x.bits),
      x.Registered (keyBodyTable w key) ∧ outputStorePC j = x.pc ∧ x.op = .move val := by
  have all : ∀ j : Fin 8, moveAt (outputStorePC j) = true := by decide +kernel
  cases w <;> try contradiction
  all_goals exact ⟨ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl,fun j => registeredMove (all j)⟩

/-- Restore the saved hash pointer and pair all eight 32-bit writes, including
the last write at offset zero, with their actual reached machine states. -/
theorem physicalOutput {w h e ret state initial f g n m callee tick iv hash bytes count idx s} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CompressionPre callee (returnBoundary initial) iv bytes count) (st : LoopState callee s hash idx count)
    (ip : s.RIP = 0x2000bda4) (path : Advances (returnBoundary initial) tick initial s)
    (inside : ∀ a, (Stack.region callee 336).Contains a → frame w e a)
    (hashInside : ∀ a, (Component.mem (callee.regValue .rdi) 32).Covers a → frame w e a.toNat)
    (base : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick GuardOp.live) :
    ∃ t, Advances (returnBoundary initial) 9 s t ∧ FrameState callee t ∧ t.RIP = 0x2000bdc7 ∧
      HashStateAt t (callee.regValue .rdi) hash ∧
      PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
        e.after (tick+9) GuardOp.live := by
  obtain ⟨load,stores⟩ := outputPacket key image
  obtain ⟨u,one,out,iu⟩ := restore_output_pointer pre st ip
  obtain ⟨obs,t,run,frameT,pos,words⟩ := store_output_words_observed pre out iu
  have marked : _root_.Crypto.StoreTrace (keyBodyTable w key).guardedRamWrites? (returnBoundary initial) u 8
      (fun a => frame w e a.toNat) := by
    obtain ⟨_,_,_,_,_,trace⟩ := outputTrace pre out iu
    cases w <;> first | exact trace.mono hashInside | contradiction
  have restored : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) GuardOp.live := by
    apply PairedPrefix.extend src base (by omega)
    intro j r p k here lo hi rd i
    obtain rfl : j = tick := by omega
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have read := st.toFrameState.stackOffset_readable pre (offset := 192) (len := 8) (by decide)
    have watch (j) (hj : j < 8) : v.watch (stackPtr s + 192 + BitVec.ofNat 64 j) := by
      have eq : stackPtr s + 192 + BitVec.ofNat 64 j = stackPtr s + BitVec.ofNat 64 (192+j) := by
        rw [BitVec.add_assoc,BitVec.ofNat_add]
        rfl
      rw [eq]
      have cell := st.toFrameState.stackOffset_contains pre (offset := 192+j) (by omega)
      exact ScalarStore.watchFootprint fp src (keyResidentAtEntry w v dep ep call fp) _ (Nat.lt_trans cell.2 pre.stack.1)
        (inside _ cell)
    obtain ⟨t,q,u,owned,tr,qr,kr,af,pf,_⟩ := ScalarLoad.reached key v dep ep call machine valid fp src here load
      (cur.fullCPU.rip.symm.trans ip) read watch rd.flags rd.shadowFlags rd.ram rd.shadow rd.kernel i
    exact ⟨t,q,u,owned,⟨tr,qr,kr,af,pf⟩⟩
  refine ⟨t,one.trans run,frameT,pos,words,?_⟩
  apply PairedPrefix.extend src restored (by omega)
  intro j r p k here lo hi rd i
  obtain ⟨off,rfl⟩ := Nat.exists_eq_add_of_le lo
  have limit : off < 8 := by omega
  obtain ⟨pos,_,_,_⟩ := here.blockObservation (path.trans one) (obs ⟨off,limit⟩)
  obtain ⟨x,val,registered,pc,op⟩ := stores ⟨off,limit⟩
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨t,q,u,owned,tr,qr,kr,af,pf⟩ := ScalarStore.reached w args key v dep ep call machine valid fp src
    (path.trans one) marked limit here registered (cur.fullCPU.rip.symm.trans (pos.trans pc)) (live := GuardOp.live)
    (fun f hf => rd.flags f hf.1) (fun f hf => rd.shadowFlags f hf.1)
    (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput]) (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput])
    (by simp [ScalarStore.Live,op]) rd.shadow rd.kernel i
  exact ⟨t,q,u,owned,⟨tr,qr,kr,af,pf⟩⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
