import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyOutputRows
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.StackBounds
import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

section
variable {w : Wrapper} {h e ret state initial f g n m} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
  (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include key v dep ep call machine valid fp src in
private theorem outputStep {s before tick r p k depth}
    (rows : KeyOutputRows (keyBodyTable w key)) (path : Advances (returnBoundary initial) before initial s)
    (marked : _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict Key.Tail.Copy.rows
      (keyBodyTable w key).guardedRamWrites?) (returnBoundary initial) s 17 (fun a => frame w e a.toNat))
    (index : tick < 17) (here : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (before+tick) r p k) (ready : KeyReady GuardOp.live r p k)
    (base : stackPtr r = stackPtr initial - BitVec.ofNat 64 depth) (low : depth ≤ w.stackBudget) (room : 64 ≤ depth)
    (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u ∧
      KeyReady GuardOp.live t q u ∧ stackPtr t = stackPtr initial - BitVec.ofNat 64 depth := by
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨site,row,found,rr,guard,_⟩ := here.atBlockSite path marked index
  have ip : r.RIP = k.RIP := cur.fullCPU.rip
  rw [ip] at site found
  have keep {t q u} (step : KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u) :
      stackPtr t = stackPtr initial - BitVec.ofNat 64 depth := by
    obtain ⟨_,lookup,preserves⟩ := rows.keepRSP _ site
    exact (step.keepsRegister cur.fullCPU lookup 4 (preserves _)).trans base
  rcases rows.classify _ site with ⟨x,val,reg,pos,op⟩ | ⟨off,x,reg,pos,limit,addr⟩ | reg
  · obtain ⟨t,q,u,step,tr,qr,kr,af,pf⟩ := ScalarStore.reached w args key v dep ep call machine valid fp src
      path marked.of_restrict index here reg pos (live := GuardOp.live)
      (fun f hf => ready.flags f hf.1) (fun f hf => ready.shadowFlags f hf.1)
      (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput]) (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput])
      (by simp [ScalarStore.Live,op]) ready.shadow ready.kernel i
    exact ⟨t,q,u,step,⟨tr,qr,kr,af,pf⟩,keep step⟩
  · obtain ⟨measured,lookup,checked,_⟩ := reg.row
    have atLookup : (keyBodyTable w key).lookup k.RIP.toNat = some measured := by rw [pos]; exact lookup
    cases Option.some.inj (atLookup.symm.trans found)
    rw [checked.raw] at guard
    have stack := stackOfValid w valid
    have watched (j) (hj : j < x.bits/8) : v.watch (x.addr r + BitVec.ofNat 64 j) := by
      have guardLow : (x.addr r).toNat + x.bits/8 ≤ 2^32 := guard.read.low
      have addrLow : (x.addr r + BitVec.ofNat 64 j).toNat < 2^32 := by
        rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
      apply ScalarStore.watchFootprint fp src (keyResidentAtCall w v dep ep call fp) _ addrLow
      rw [addr,base,BitVec.add_assoc,← BitVec.ofNat_add]
      exact stackBytesInside w v call stack low (by omega : 64 ≤ depth + 8) ⟨off+j,by omega,rfl⟩
    obtain ⟨t,q,u,step,tr,qr,kr,af,pf,_⟩ := ScalarLoad.reached key v dep ep call machine valid fp src here reg
      pos ⟨guard.read.low,guard.read.mem⟩ watched ready.flags ready.shadowFlags rr ready.shadow ready.kernel i
    exact ⟨t,q,u,step,⟨tr,qr,kr,af,pf⟩,keep step⟩
  · obtain ⟨t,q,u,step,rd,_⟩ := RegisterEffect.reached key v dep ep call machine valid fp src here reg rfl
      ready (output := GuardOp.live) (fun _ h => h) i
    exact ⟨t,q,u,step,rd,keep step⟩

include key v dep ep call machine valid fp src in
/-- Extend the measured physical prefix through all eight loads, eight
output stores and the final MOV. The callee's RSP identifies the watched locals. -/
theorem keyOutputPrefix {s before depth} (rows : KeyOutputRows (keyBodyTable w key))
    (path : Advances (returnBoundary initial) before initial s)
    (marked : _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict Key.Tail.Copy.rows
      (keyBodyTable w key).guardedRamWrites?) (returnBoundary initial) s 17 (fun a => frame w e a.toNat))
    (base : stackPtr s = stackPtr initial - BitVec.ofNat 64 depth) (low : depth ≤ w.stackBudget) (room : 64 ≤ depth)
    (earlier : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after before GuardOp.live) :
    PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (before+17) GuardOp.live := by
  apply PairedPrefix.extend src earlier (by omega)
  intro j r p k here lo hi rd i
  have tracked : KeyReady GuardOp.live r p k ∧ stackPtr r = stackPtr initial - BitVec.ofNat 64 depth := by
    apply here.blockInduction src (beginTick := before) (endTick := before+17)
      (fun _ r p k => KeyReady GuardOp.live r p k ∧ stackPtr r = stackPtr initial - BitVec.ofNat 64 depth)
      _ (fun view old => ⟨old.1.peer view,old.2⟩) _ lo (by omega)
    · intro r p k reached
      cases Option.some.inj (reached.rawAdvances.1.symm.trans path)
      exact ⟨earlier.2 reached,base⟩
    · intro j r p k lo hi reached old inputs
      obtain ⟨tick,rfl⟩ := Nat.exists_eq_add_of_le lo
      exact outputStep key v dep ep call machine valid fp src rows path marked (by omega) reached old.1 old.2 low room inputs
  obtain ⟨tick,rfl⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨t,q,u,owned,ready,_⟩ := outputStep key v dep ep call machine valid fp src rows path marked
    (by omega) here rd tracked.2 low room i
  exact ⟨t,q,u,owned,ready⟩
end
end ProvableZdr.Gate.Proof.Crypto.HkdfRows
