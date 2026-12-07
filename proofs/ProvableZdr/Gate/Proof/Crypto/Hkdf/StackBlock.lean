import ProvableZdr.Gate.Proof.Crypto.Hkdf.HashSetupPrefix
import ProvableZdr.Gate.CryptoBridge.Walk.StackBounds

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Spec Spec.Gate
attribute [local instance] bodyBindings

/-- The three ordinary row classes used in SHA padding and digest serialization.
The read offset is relative to the unchanged stack pointer at block entry. -/
inductive StackBlockRow {text} (table : BodyTable text) (span : Nat) (pc : BitVec 64) : Prop where
  | move (x : ScalarStore) (val : StoreSource x.bits) (reg : x.Registered table) (ip : pc = x.pc) (op : x.op = .move val)
  | load (x : ScalarLoad) (reg : x.Registered table) (ip : pc = x.pc) (off : Nat)
      (fits : off + x.bits/8 ≤ span) (addr : ∀ r : RamState, x.addr r = stackPtr r + BitVec.ofNat 64 off)
  | registers {next action} (reg : RegisterEffect.Registered table pc next action)
      (flags : action.supplies GuardOp.live GuardOp.live)

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

theorem stackBlockPrefix {w h e ret state initial f g n m tick start len depth span} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (sites : List _root_.Crypto.BlockRow)
    (rows : ∀ pc ∈ sites.map _root_.Crypto.BlockRow.pc, StackBlockRow (keyBodyTable w key) span pc)
    (keep : ∀ pc ∈ sites.map _root_.Crypto.BlockRow.pc, ∃ row, (keyBodyTable w key).lookup pc.toNat = some row ∧
      ∀ k, .reg 4 ∉ (row.effect k).components)
    (path : Advances (returnBoundary initial) tick initial start)
    (trace : _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict sites (keyBodyTable w key).guardedRamWrites?)
      (returnBoundary initial) start len (fun a => frame w e a.toNat))
    (stack : stackPtr start = stackPtr initial - BitVec.ofNat 64 depth)
    (below : depth ≤ w.stackBudget) (above : span ≤ depth+8)
    (base : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      tick GuardOp.live) :
    PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+len) GuardOp.live := by
  let reached := KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
  let holds (r p : RamState) (k : KernelState) := KeyReady GuardOp.live r p k ∧ stackPtr r = stackPtr start
  have step {j r p k} (lo : tick ≤ j) (hi : j < tick+len) (here : reached j r p k) (st : holds r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u ∧ holds t q u := by
    obtain ⟨off,rfl⟩ := Nat.exists_eq_add_of_le lo
    have lt : off < len := by omega
    obtain ⟨site,row,found,rd,guard,_⟩ := here.atBlockSite path trace lt
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    rw [cur.fullCPU.rip] at found site
    have stackAfter {t q u} (owned : KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u) :
        stackPtr t = stackPtr start := by
      obtain ⟨_,look,preserves⟩ := keep _ site
      exact (owned.keepsRegister cur.fullCPU look 4 (preserves _)).trans st.2
    cases rows _ site with
    | move x val reg ip op =>
      obtain ⟨t,q,u,owned,tr,qr,kr,af,pf⟩ := ScalarStore.reached w args key v dep ep call machine valid fp src path
        trace.of_restrict lt here reg ip (live := GuardOp.live) (fun f h => st.1.flags f h.1)
        (fun f h => st.1.shadowFlags f h.1) (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput])
        (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput]) (by simp [ScalarStore.Live,op]) st.1.shadow st.1.kernel i
      exact ⟨t,q,u,owned,⟨tr,qr,kr,af,pf⟩,stackAfter owned⟩
    | load x reg ip offset fits addr =>
      obtain ⟨measured,lookup,checked,_⟩ := reg.row
      change k.RIP = x.pc at ip
      have same : (keyBodyTable w key).lookup k.RIP.toNat = some measured := by rw [ip]; exact lookup
      cases Option.some.inj (same.symm.trans found)
      rw [checked.raw] at guard
      have watch (a) (ha : a < x.bits/8) : v.watch (x.addr r + BitVec.ofNat 64 a) := by
        apply ScalarStore.watchFootprint fp src (keyResidentAtCall w v dep ep call fp)
        · have limit : (x.addr r).toNat + x.bits/8 ≤ 2^32 := guard.read.low
          rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a < 2^64),Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [addr,st.2,stack,BitVec.add_assoc,← BitVec.ofNat_add]
          exact stackBytesInside w v call (stackOfValid w valid) below above ⟨offset+a,by omega,rfl⟩
      obtain ⟨t,q,u,owned,tr,qr,kr,af,pf,_⟩ := ScalarLoad.reached key v dep ep call machine valid fp src here reg ip
        ⟨guard.read.low,guard.read.mem⟩ watch st.1.flags st.1.shadowFlags rd st.1.shadow st.1.kernel i
      exact ⟨t,q,u,owned,⟨tr,qr,kr,af,pf⟩,stackAfter owned⟩
    | registers reg flags =>
      obtain ⟨t,q,u,owned,after,_⟩ := RegisterEffect.reached key v dep ep call machine valid fp src here reg rfl st.1 flags i
      exact ⟨t,q,u,owned,after,stackAfter owned⟩
  have invariant {j r p k} (here : reached j r p k) (lo : tick ≤ j) (hi : j ≤ tick+len) : holds r p k := by
    apply here.blockInduction src (fun _ => holds) _ (fun same old => ⟨old.1.peer same,old.2⟩) step lo hi
    intro r p k atEntry
    cases Option.some.inj (atEntry.rawAdvances.1.symm.trans path)
    exact ⟨base.2 atEntry,rfl⟩
  refine ⟨?_,fun here => (invariant here (by omega) (Nat.le_refl _)).1⟩
  intro j r p k here hi i
  by_cases before : j < tick
  · exact base.1 here before i
  have lo : tick ≤ j := by omega
  obtain ⟨t,q,u,owned,_⟩ := step lo hi here (invariant here lo (Nat.le_of_lt hi)) i
  exact ⟨t,q,u,owned⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
