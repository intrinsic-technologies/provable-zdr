import ProvableZdr.Gate.Proof.Crypto.Hkdf.HashSetup
import ProvableZdr.Gate.CryptoBridge.Walk.BlockSites
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Every store in a measured hash setup uses the destination bound from the
raw block. The constant IV loads use the current restricted RAM's backing. -/
theorem measuredSetupPrefix {w h e ret state initial f g n m tick start len} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (sites : List _root_.Crypto.BlockRow) (rows : SetupRowsCovered (keyBodyTable w key) sites)
    (path : Advances (returnBoundary initial) tick initial start)
    (trace : _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict sites (keyBodyTable w key).guardedRamWrites?)
      (returnBoundary initial) start len (fun a => frame w e a.toNat))
    (base : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      tick GuardOp.live) :
    PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+len) GuardOp.live := by
  apply PairedPrefix.extend src base (by omega)
  intro j r p k here lo hi rd i
  obtain ⟨off,rfl⟩ := Nat.exists_eq_add_of_le lo
  have lt : off < len := by omega
  obtain ⟨site,row,found,ready,guard,_⟩ := here.atBlockSite path trace lt
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  rw [cur.fullCPU.rip] at site found
  rcases rows _ site with ⟨x,val,reg,ip,op⟩ | ⟨x,reg,ip,floor⟩ | ⟨next,reg⟩
  · obtain ⟨t,q,u,step,tr,qr,kr,af,pf⟩ := ScalarStore.reached w args key v dep ep call machine valid fp src
      path trace.of_restrict lt here reg ip (live := GuardOp.live)
      (fun f hf => rd.flags f hf.1) (fun f hf => rd.shadowFlags f hf.1)
      (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput]) (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput])
      (by simp [ScalarStore.Live,op]) rd.shadow rd.kernel i
    exact ⟨t,q,u,step,⟨tr,qr,kr,af,pf⟩⟩
  · obtain ⟨measured,lookup,checked,_⟩ := reg.row
    change k.RIP = x.pc at ip
    have same : (keyBodyTable w key).lookup k.RIP.toNat = some measured := by rw [ip]; exact lookup
    cases Option.some.inj (same.symm.trans found)
    rw [checked.raw] at guard
    have read : MemReadable r (x.addr r) (x.bits/8) := ⟨guard.read.low,guard.read.mem⟩
    have sub := (here.rawPermissions fp _ _).1.mp read
    have watch (j) (hj : j < x.bits/8) : v.watch (x.addr r + BitVec.ofNat 64 j) := by
      have limit := read.low
      have bottom := floor r
      have eq : (x.addr r + BitVec.ofNat 64 j).toNat = (x.addr r).toNat+j := by
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega)]
      exact here.watchedOperand v fp (keyResidentAtEntry w v dep ep call fp) src (by rw [eq]; omega)
        (.inr (by rw [eq]; omega)) (sub.mem j hj)
    obtain ⟨t,q,u,owned,tr,qr,kr,af,pf,_⟩ := ScalarLoad.reached key v dep ep call machine valid fp src here reg ip read
      watch rd.flags rd.shadowFlags ready rd.shadow rd.kernel i
    exact ⟨t,q,u,owned,⟨tr,qr,kr,af,pf⟩⟩
  · obtain ⟨t,q,u,owned,after,_⟩ := RegisterEffect.reached key v dep ep call machine valid fp src here reg rfl rd
      (output := GuardOp.live) (fun _ h => h) i
    exact ⟨t,q,u,owned,after⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
