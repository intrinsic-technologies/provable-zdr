import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.SetupRows
import ProvableZdr.Gate.CryptoBridge.Walk.BlockSites
import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs.Common.SHA256 Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem setupPacket {w} (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf) :
    _root_.Crypto.BlockRow.Checked (_root_.Crypto.BlockRow.restrict setupRows (keyBodyTable w key).guardedRamWrites?) setupRows ∧
    ∀ pc ∈ setupRows.map _root_.Crypto.BlockRow.pc, SetupClass (keyBodyTable w key) pc ∧
      ∃ row, (keyBodyTable w key).lookup pc.toNat = some row ∧ ∀ k, .reg 7 ∉ (row.effect k).components := by
  cases w <;> try contradiction
  all_goals exact ⟨setupChecked,fun _ mem => ⟨setupClass mem,setupKeepsRDI mem⟩⟩

/-- Pair the fourteen setup instructions at their reached ticks. RDI remains
the callee's hash pointer across the two stores and the eight chaining-word loads. -/
theorem physicalSetup {w h e ret state initial f g n m callee tick hash bytes count live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CompressionPre callee (returnBoundary initial) hash bytes count) (pos : 0 < count)
    (path : Advances (returnBoundary initial) tick initial callee)
    (inside : ∀ a, (Stack.region callee 336).Contains a → frame w e a)
    (hashInside : ∀ a, (Component.mem (callee.regValue .rdi) 32).Covers a → frame w e a.toNat)
    (base : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+9) live) :
    ∃ t, Advances (returnBoundary initial) 23 callee t ∧ t.RIP = 0x20009610 ∧ LoopState callee t hash 0 count ∧
      PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
        (tick+23) deadFlags := by
  obtain ⟨reg,classes⟩ := setupPacket key image
  obtain ⟨s,t,saves,run,sites,ip,st⟩ := entry_initialize_traced pre pos _
    (fun row h => reg row (by simp [setupRows,h])) (fun row h => reg row (by simp [setupRows,h]))
    (fun row h => reg row (by simp [setupRows,h]))
  obtain ⟨s',steps,_,_,_,_,_,agrees⟩ := entry_save pre pos
  cases Option.some.inj (steps.symm.trans saves)
  have ptr : s.regValue .rdi = callee.regValue .rdi := agrees.read (n := 64) (r := 7) (by simp [Hkdf.Proofs.Common.Encoding.Serialize.saveFrame])
  have beginPath := path.trans saves
  let first := tick+9
  let last := tick+23
  let reach := KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
  let post := fun (r p : RamState) (k : KernelState) => KeyReady deadFlags r p k ∧ r.regValue .rdi = callee.regValue .rdi
  have start {r p k} (here : reach first r p k) : post r p k := by
    have rd := base.2 here
    cases Option.some.inj (here.rawAdvances.1.symm.trans beginPath)
    exact ⟨⟨rd.ram,rd.shadow,rd.kernel,fun _ h => h.elim,fun _ h => h.elim⟩,ptr⟩
  have step {j r p k} (lo : first ≤ j) (hi : j < last) (here : reach j r p k) (before : post r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u ∧ post t q u := by
    obtain ⟨off,rfl⟩ := Nat.exists_eq_add_of_le lo
    have index : off < 14 := by dsimp [first,last] at hi; omega
    obtain ⟨site,row,found,_,guard,_⟩ := here.atBlockSite beginPath sites index
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    rw [cur.fullCPU.rip] at site found
    obtain ⟨cls,row',found',kept⟩ := classes _ site
    cases Option.some.inj (found'.symm.trans found)
    suffices paired : ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u ∧
        KeyReady deadFlags t q u by
      obtain ⟨t,q,u,owned,rd⟩ := paired
      exact ⟨t,q,u,owned,rd,(owned.keepsRegister cur.fullCPU found 7 (kept _)).trans before.2⟩
    cases cls with
    | registers row => exact row.reached key v dep ep call machine valid fp src here rfl before.1 i
    | store x val checked ip op =>
      have marked := sites.of_restrict.mono (allowed' := fun a => frame w e a.toNat) (fun a h => inside a.toNat h)
      obtain ⟨t,q,u,owned,tr,qr,kr,af,pf⟩ := ScalarStore.reached w args key v dep ep call machine valid fp src beginPath
        marked index here checked ip (live := deadFlags) (fun _ h => h.1.elim) (fun _ h => h.1.elim)
        (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput]) (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput])
        (fun _ h => h.elim) before.1.shadow before.1.kernel i
      exact ⟨t,q,u,owned,⟨tr,qr,kr,af,pf⟩⟩
    | load x off limit ip addr checked =>
      obtain ⟨row,lookup,_,raw,_⟩ := checked.row
      rw [ip] at found
      cases Option.some.inj (lookup.symm.trans found)
      rw [raw] at guard
      apply checked.reached key v dep ep call machine valid fp src here ip ⟨guard.read.low,guard.read.mem⟩ _ before.1 i
      intro j hj
      rw [addr,before.2,BitVec.add_assoc,← BitVec.ofNat_add]
      have hit : (Component.mem (callee.regValue .rdi) 32).Covers (callee.regValue .rdi + BitVec.ofNat 64 (off+j)) :=
        ⟨off+j,by omega,rfl⟩
      apply ScalarStore.watchFootprint fp src (keyResidentAtEntry w v dep ep call fp) _ _ (hashInside _ hit)
      have low := pre.outputBounded
      change (callee.regValue .rdi).toNat + 32 < 2^32 at low
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : off+j < 2^64),Nat.mod_eq_of_lt (by omega)]
      omega
  have atTick {j r p k} (here : reach j r p k) (lo : first ≤ j) (hi : j ≤ last) : post r p k :=
    here.blockInduction src (fun _ => post) start (fun same old => ⟨old.1.peer same,old.2⟩) step lo hi
  refine ⟨t,saves.trans run,ip,st,?_,fun here => (atTick here (by dsimp [first,last]; omega) (Nat.le_refl _)).1⟩
  intro j r p k here hi i
  by_cases lo : first ≤ j
  · obtain ⟨t,q,u,owned,_⟩ := step lo hi here (atTick here lo (Nat.le_of_lt hi)) i
    exact ⟨t,q,u,owned⟩
  · exact base.1 here (Nat.lt_of_not_le lo) i

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
