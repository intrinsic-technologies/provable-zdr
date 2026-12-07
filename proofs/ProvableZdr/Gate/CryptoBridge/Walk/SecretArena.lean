import ProvableZdr.Gate.CryptoBridge.Walk.SecretInputLoads
import ProvableZdr.Gate.CryptoBridge.Walk.BlockReady

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Proofs.Program P256.Proofs.SecretKeyWrapper P256.Spec.Program.Routines
attribute [local instance] bodyBindings

private abbrev inside (e : Edge) := Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

theorem secretArenaRows : _root_.Crypto.BlockRow.Checked table.guardedRamWrites? arenaRows := by
  check_block_rows arenaRows

private theorem arenaBytesInside {r a} (hit : _root_.Crypto.WritesByte (arenaEffect r).writes a) :
    inRange Wrapper.secretKey.arena a.toNat := by
  obtain ⟨wr, member, hit⟩ := hit
  simp only [arenaEffect, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Write.component_reg, Write.component_mem, Nat.reduceDiv] at hit
  · exact hit.elim
  all_goals obtain ⟨j, hj, rfl⟩ := hit
  all_goals change 0x300000 ≤ _ ∧ _ < 0x300000 + 0x11000
  all_goals simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, BitVec.reduceToNat]; omega

theorem secret_arena_at_7 {e initial input} (machine : MachineReady initial) (valid : secretOp.valid initial input) :
    ∃ start, SavedEntry initial start ∧ _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict arenaRows
      table.guardedRamWrites?) (returnBoundary initial) start 6 (fun a => inside e a.toNat) := by
  obtain ⟨slices, call⟩ := valid
  obtain ⟨start, saved⟩ := save_correct machine.1 machine.2 call
  obtain ⟨_, _, _, _, _, trace⟩ := arena_correct_checked _ (outer_boundary call machine.2 machine.1)
    _ secretArenaRows.restrict start saved.ready (programText_slice (programLoaded_codeIn saved.loaded)
      0x1a01 arenaBytes (by decide +kernel) (by decide +kernel)) (arena_pre_of_saved call saved)
  exact ⟨start, saved, trace.mono fun a hit => Or.inr (Or.inr (arenaBytesInside hit))⟩

def secretArenaLoad : ScalarLoad := ⟨0x101a01, 8, .sib 4 none 0 (.d32 224), 64, 0⟩

private theorem arenaLoadRegistered : secretArenaLoad.Registered table :=
  ScalarLoad.register rfl ⟨rfl, rfl, rfl, rfl⟩ rfl

private theorem markedArena {pc} (hit : pc ∈ arenaRows.map _root_.Crypto.BlockRow.pc) :
    pc = secretArenaLoad.pc ∨ ∃ (x : ScalarStore) (source : StoreSource x.bits),
      scalarStoreAt? pc = some x ∧ x.op = .move source := by
  simp only [arenaRows, List.map_cons, List.map_nil, _root_.Crypto.BlockRow.ofStep,
    List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  all_goals exact .inr ⟨_, _, rfl, rfl⟩

private theorem markedStack {pc} (hit : pc ∈ arenaRows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  simp only [arenaRows, List.map_cons, List.map_nil, _root_.Crypto.BlockRow.ofStep,
    List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, fun _ => of_decide_eq_true rfl⟩

private theorem heapLengthWatch {e : Edge} {initial input} (v : EntryView e.after initial) (fp : Footprint v .p256)
    (valid : secretOp.valid initial input) (observed : secretOp.observed e.after input) :
    ∀ j < 8, v.watch (stackPtr initial + 8 + BitVec.ofNat 64 j) := by
  obtain ⟨_, call⟩ := valid
  have bound := call.stackAvailable.2
  change (stackPtr initial).toNat - 560 + ((stackPtr initial).toNat + 16 - ((stackPtr initial).toNat - 560)) < 2^32 at bound
  obtain ⟨⟨_, _, _, word⟩, _⟩ := observed
  have same : (stackPtr initial).toNat = reg e.after .rsp := congrArg BitVec.toNat (v.registers .rsp)
  have mapped := fp.coversObserved word (by rw [littleBytes_size, ← same]; omega)
  intro j hj
  have read := mapped ⟨j, by simp only [littleBytes_size]; exact hj⟩
  change v.watch (BitVec.ofNat 64 (reg e.after .rsp + 8 + j)) at read
  rw [← same, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat] at read
  exact read

/-- Every physical row between stack allocation and the first argument test,
with the incoming readiness obtained from the measured prologue. -/
theorem secret_arena_prefix {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (reached : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    let reachedAt := KeyReach table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
    (∀ {j r p k}, reachedAt j r p k → 7 ≤ j → j ≤ 13 →
      KeyReady (fun _ => True) r p k ∧ stackPtr r = stackPtr initial - 216) ∧
    (∀ {j r p k}, reachedAt j r p k → 7 ≤ j → j < 13 → ∀ i, ∃ t q u,
      KeyOwned table (returnBoundary initial) v.watch (inside e) r p k i t q u) := by
  obtain ⟨start, saved, trace⟩ := secret_arena_at_7 (e := e) machine valid
  let I := fun (r p : RamState) (k : KernelState) =>
    KeyReady (fun _ => True) r p k ∧ stackPtr r = stackPtr initial - 216
  have advance {j r p k} (lo : 7 ≤ j) (hi : j < 13)
      (here : KeyReach table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
      (inv : I r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned table (returnBoundary initial) v.watch (inside e) r p k i t q u ∧ I t q u := by
    obtain ⟨tick, rfl⟩ := Nat.exists_eq_add_of_le lo
    have index : tick < 6 := by omega
    obtain ⟨_, _, _, _, cur⟩ := here.cursor src
    obtain ⟨hit, row, found, rr, raw, _⟩ := here.atBlockSite saved.execution trace index
    rw [cur.fullCPU.rip] at hit found
    change k.RIP ∈ _ at hit
    change table.lookup k.RIP.toNat = some row at found
    have keep {t q u} (owned : KeyOwned table (returnBoundary initial) v.watch (inside e) r p k i t q u) :
        stackPtr t = stackPtr initial - 216 := by
      obtain ⟨_, pos, stable⟩ := markedStack hit
      exact (owned.keepsRegister cur.fullCPU pos 4 (stable _)).trans inv.2
    rcases markedArena hit with load | ⟨x, value, measured, op⟩
    · obtain ⟨measured, lookup, checked, _⟩ := arenaLoadRegistered.row
      cases Option.some.inj (((load.symm ▸ lookup) : table.lookup k.RIP.toNat = some measured).symm.trans found)
      rw [checked.raw] at raw
      have addr : secretArenaLoad.addr r = stackPtr initial + 8 := by
        change stackPtr r + 224 = _
        rw [inv.2]
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      have watched (a) (ha : a < secretArenaLoad.bits/8) : v.watch (secretArenaLoad.addr r + BitVec.ofNat 64 a) :=
        addr ▸ heapLengthWatch v fp valid obs a ha
      obtain ⟨t, q, u, owned, a, b, c, d, f, _⟩ := ScalarLoad.reached (w := .secretKey) (by decide)
        v reached ep call machine valid fp src here arenaLoadRegistered load ⟨raw.read.low, raw.read.mem⟩ watched
        inv.1.flags inv.1.shadowFlags rr inv.1.shadow inv.1.kernel i
      exact ⟨t, q, u, owned, ⟨a, b, c, d, f⟩, keep owned⟩
    · obtain ⟨pc, link⟩ := scalarStoreAt_registered measured
      obtain ⟨t, q, u, owned, a, b, c, d, f⟩ := ScalarStore.reached .secretKey input (by decide)
        v reached ep call machine valid fp src saved.execution trace.of_restrict index here link pc.symm
        (live := fun _ => True) (fun f _ => inv.1.flags f trivial) (fun f _ => inv.1.shadowFlags f trivial)
        (by simp [ScalarStore.FlagInputEq, op, ScalarStore.flagInput])
        (by simp [ScalarStore.FlagInputEq, op, ScalarStore.flagInput]) (by simp [op, ScalarStore.Live]) inv.1.shadow inv.1.kernel i
      exact ⟨t, q, u, owned, ⟨a, b, c, d, f⟩, keep owned⟩
  have invariant {j r p k}
      (here : KeyReach table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
      (lo : 7 ≤ j) (hi : j ≤ 13) : I r p k := by
    apply here.blockInduction src (fun _ => I) _ _ advance lo hi
    · intro r p k here
      have ready := here.readyAfterAllocation .secretKey input (by decide) v reached ep call entry machine valid fp src
      have eq := Option.some.inj (here.rawAdvances.1.symm.trans saved.execution)
      cases eq
      exact ⟨ready, saved.rsp⟩
    · intro _ r p k u same old
      exact ⟨old.1.peer same, old.2⟩
  refine ⟨fun here lo hi => invariant here lo hi, ?_⟩
  intro j r p k here lo hi i
  obtain ⟨t, q, u, owned, _⟩ := advance lo hi here (invariant here lo (by omega)) i
  exact ⟨t, q, u, owned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
