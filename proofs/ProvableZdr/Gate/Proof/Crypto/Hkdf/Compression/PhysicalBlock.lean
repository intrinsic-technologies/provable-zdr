import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.PhysicalClass
import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs.Common.SHA256.Compression Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- The complete straight-line SHA block uses its original 64 input bytes, its
288-byte local frame, and the actual reached RAM/register state for each row. -/
theorem physicalBlockOf {w h e ret state initial f g n m tick start hash block} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (registered : ∀ ins ∈ Decoded.instructions, PhysicalClass (keyBodyTable w key) ins.address)
    (path : Advances (returnBoundary initial) tick initial start)
    (ready : ReadyToStep start) (loaded : ProgramLoaded start) (outside : ¬ InProgram (returnBoundary initial).rip)
    (pre : BlockPre start hash block)
    (marked : _root_.Crypto.StoreTrace (keyBodyTable w key).guardedRamWrites? (returnBoundary initial)
      start Decoded.instructions.length (fun a => frame w e a.toNat))
    (stack : ∀ i < 288, v.watch (stackPtr start + BitVec.ofNat 64 i))
    (input : ∀ i < 64, v.watch (start.regValue .rsi + BitVec.ofNat 64 i))
    (base : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick deadFlags) :
    PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick + Decoded.instructions.length) deadFlags := by
  apply PairedPrefix.extend src base (Nat.le_add_right _ _)
  intro j r p k here lo hi rd i
  obtain ⟨off,rfl⟩ := Nat.exists_eq_add_of_le lo
  have index : off < Decoded.instructions.length := by omega
  let ins := Decoded.instructions[off]
  have atTick : Decoded.instructions[off]? = some ins := List.getElem?_eq_getElem index
  have member := List.mem_of_getElem? atTick
  obtain ⟨facts,ptr⟩ := here.blockObservation path (compressionWithPointers ready loaded outside pre atTick)
  obtain ⟨model,_,rip,_,access⟩ := facts.access
  have ip : r.RIP = ins.address := rip.symm.trans ((Compression.registered ins member).1 _ _ access)
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have kernel : k.RIP = ins.address := cur.fullCPU.rip.symm.trans ip
  cases registered ins member with
  | registers row =>
    exact row.reached key v dep ep call machine valid fp src here kernel rd i
  | store x reg pos inp =>
    obtain ⟨t,q,u,owned,tr,qr,kr,af,pf⟩ := ScalarStore.reached w args key v dep ep call machine valid fp src path
      marked index here reg (kernel.trans pos) (live := deadFlags) (fun _ h => h.1.elim) (fun _ h => h.1.elim)
      (inp r k) (inp p k) (fun _ h => h.elim) rd.shadow rd.kernel i
    exact ⟨t,q,u,owned,⟨tr,qr,kr,af,pf⟩⟩
  | read x op reg pos basis =>
    obtain ⟨row,found,_,guard,_⟩ := here.guardedAtTick path marked index
    obtain ⟨measured,lookup,_,raw,_⟩ := reg.row
    rw [ip,pos] at found
    cases Option.some.inj (lookup.symm.trans found)
    rw [raw] at guard
    exact reg.reached key v dep ep call machine valid fp src here (kernel.trans pos) ⟨guard.read.low,guard.read.mem⟩
      (basis.watched (ip.trans pos) facts.rsp ptr stack input) rd i

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
