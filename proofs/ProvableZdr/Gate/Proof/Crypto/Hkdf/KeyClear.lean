import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyEntry
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Proofs.Key.Entry Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- The eight immediate stores, the CMP and the branch start at distinct raw
boundaries of the selected key invocation. -/
theorem keyClearTrace {s b key} (ctx : Key.Context s b key) :
    ∃ z u m, Advances b 7 s z ∧ Advances b 8 z u ∧
      _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict Zero.rows HkdfBody.table.guardedRamWrites?) b z 8
        (fun a => (Stack.region s Key.stackBytes).Contains a.toNat) ∧
      u.RIP = 0x2001637a ∧ Advances b 1 u m ∧ m.RIP = 0x2001637e := by
  have reg : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Zero.rows := by
    check_block_rows Zero.rows
  obtain ⟨z,u,m,_,save,_,zero,stores,cmp,_,one,branch,_⟩ := prepare_segments ctx _ _
    (_root_.Crypto.BlockRow.ignore Save.rows).checked (reg.restrictTo (fun _ h => h))
  exact ⟨z,u,m,save,zero,stores,cmp,one,branch⟩

private theorem zeroMove {pc} (site : pc ∈ Zero.rows.map _root_.Crypto.BlockRow.pc) :
    moveAt pc = true := by
  simp only [Zero.rows, List.map_cons, List.map_nil, _root_.Crypto.BlockRow.ofStep,
    List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem rows {w : Wrapper} (isHkdf : (operation w).2.image = .hkdf)
    (key : (operation w).2.image ≠ .aesGcm) :
    (∀ pc ∈ Zero.rows.map _root_.Crypto.BlockRow.pc,
      ∃ (x : ScalarStore) (val : StoreSource x.bits), x.Registered (keyBodyTable w key) ∧ pc = x.pc ∧ x.op = .move val) ∧
    (GuardOp.cmpImm 2 65).Registered (keyBodyTable w key) 0x2001637a ∧
    (GuardOp.branch (.conditional 3) 2 14).Registered (keyBodyTable w key) 0x2001637e := by
  cases w <;> try contradiction
  all_goals exact ⟨fun _ h => registeredMove (zeroMove h),GuardOp.register rfl trivial rfl rfl,
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl⟩

/-- Physically pair the eight clearing stores and the key-length dispatch,
starting with the readiness established after saving the output pointer. -/
theorem keyClearPrefix {h e ret state initial f g n m first w z u next}
    (key : (operation w).2.image ≠ .aesGcm) (isHkdf : (operation w).2.image = .hkdf) {args : (operation w).1}
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial) (valid : (operation w).2.valid initial args)
    (fp : Footprint v (operation w).2.image) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after first GuardOp.live)
    (path : Advances (returnBoundary initial) first initial z) (clear : Advances (returnBoundary initial) 8 z u)
    (marked : _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict Zero.rows (keyBodyTable w key).guardedRamWrites?)
      (returnBoundary initial) z 8 (fun a => frame w e a.toNat))
    (cmp : u.RIP = 0x2001637a) (one : Advances (returnBoundary initial) 1 u next) (branch : next.RIP = 0x2001637e) :
    PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (first+10) GuardOp.live := by
  obtain ⟨moveRow,cmpRow,branchRow⟩ := rows isHkdf key
  apply PairedPrefix.extend src base (by omega)
  intro j r p k here lo hi ready i
  obtain ⟨offset,rfl⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  by_cases mem : offset < 8
  · have site := (here.atBlockSite path marked mem).1
    rw [cur.fullCPU.rip] at site
    obtain ⟨x,val,reg,pos,op⟩ := moveRow k.RIP site
    obtain ⟨t,q,u,owned,tr,qr,kr,af,pf⟩ := ScalarStore.reached w args key v dep ep call machine valid fp src
      path marked.of_restrict mem here reg pos (live := GuardOp.live)
      (fun f hf => ready.flags f hf.1) (fun f hf => ready.shadowFlags f hf.1)
      (by simp [ScalarStore.FlagInputEq, op, ScalarStore.flagInput]) (by simp [ScalarStore.FlagInputEq, op, ScalarStore.flagInput])
      (by simp [ScalarStore.Live, op]) ready.shadow ready.kernel i
    exact ⟨t,q,u,owned,tr,qr,kr,af,pf⟩
  · rcases (show offset = 8 ∨ offset = 9 by omega) with rfl | rfl
    · cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans clear))
      exact GuardOp.reached key v dep ep call machine valid fp src here cmpRow (cur.fullCPU.rip.symm.trans cmp) ready i
    · have last : Advances (returnBoundary initial) (first+9) initial next := by
        simpa only [Nat.add_assoc] using (path.trans clear).trans one
      cases Option.some.inj (here.rawAdvances.1.symm.trans last)
      exact GuardOp.reached key v dep ep call machine valid fp src here branchRow (cur.fullCPU.rip.symm.trans branch) ready i

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
