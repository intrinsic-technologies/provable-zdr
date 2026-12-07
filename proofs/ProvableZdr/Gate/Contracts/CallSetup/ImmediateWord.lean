import ProvableZdr.Gate.Contracts.CallSetup.CryptoTransfers
import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.CallSetup.StoredWord

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge

/-- The later instructions either leave all memory alone or store outside the
eight bytes at the given frame offset. The store rows have measured addresses. -/
def keepsWordPCs (rows : List DispatcherStore) (off : Nat) : List Nat :=
  abiRegisterMoves.map RegisterMove.pc ++
    (rows.filter fun r => decide (r.offset + r.width ≤ off ∨ off + 8 ≤ r.offset)).map DispatcherStore.pc

private theorem keep_word {h s i u es off} {rows : List DispatcherStore}
    (listed : ∀ r ∈ rows, r.pc ∈ dispatcherLocalStores.map DispatcherStore.pc)
    (m : Control.MachineControl h s) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP.toNat ∈ keepsWordPCs rows off) :
    KernelTables s u ∧ ∀ j : Fin 8,
      Control.gateByte u (0x4479d0+off+j.val) = Control.gateByte s (0x4479d0+off+j.val) := by
  rcases List.mem_append.mp pc with move | store
  · obtain ⟨row,mem,eq⟩ := List.mem_map.mp move
    obtain ⟨v,ran,_,_,ext,_,_⟩ := register_step m sel row mem eq.symm i
    cases (Step.Result.next.inj (ran.symm.trans step)).1
    exact ⟨by unfold KernelTables; rw [ext], fun j => by simp only [Control.gateByte,ext]⟩
  · obtain ⟨r,mem,eq⟩ := List.mem_map.mp store
    obtain ⟨known,apart⟩ := List.mem_filter.mp mem
    obtain ⟨tabs,bytes⟩ := Receive.store_keeps_window m sel r eq.symm (listed _ known) (of_decide_eq_true apart) step
    exact ⟨tabs,fun j => bytes j.val j.isLt⟩

/-- Recover the value of a measured immediate store at the CALL following
it in the same block. The suffix census excludes overlapping writes. -/
theorem stackBytes_of_reached_store_on {b : BlockSpan} (member : b ∈ callBlocks)
    (j off : Nat) (inside : j < b.steps)
    (away : ∀ t : Fin b.steps, b.pc (t.val+1) ≠ 0x400000)
    (outside : ¬ ChildWindow (b.pc j).toNat)
    (rows : List DispatcherStore) (listed : ∀ r ∈ rows, r.pc ∈ dispatcherLocalStores.map DispatcherStore.pc)
    (extra : List Nat)
    (quiet : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      s.RIP.toNat ∈ extra → Engine.step P s (.run i) = .next u es → u.external = s.external)
    (kept : ∀ p ∈ ((List.range b.steps).drop (j+1)).map (fun t => (b.pc t).toNat), p ∈ keepsWordPCs rows off ++ extra)
    (property : (Fin 8 → Option UInt8) → Prop)
    (writes : ∀ {h w s i u es}, Invariant installed h s w → Control.selected s → s.RIP = b.pc j →
      Engine.step P s (.run i) = .next u es → KernelTables s u ∧
        ∀ {hist}, Control.MachineControl hist u → Control.selected u →
          property (fun k => Control.gateByte u (0x4479d0+off+k.val)))
    {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = b.pc b.steps) :
    property (fun k => Control.gateByte s (0x4479d0+off+k.val)) := by
  let indices := List.range b.steps
  have bound : j < indices.length := by simpa [indices] using inside
  have split := (List.take_append_drop j indices).symm
  rw [List.drop_eq_getElem_cons bound] at split
  have measured := congrArg (List.map b.pc) split
  simp only [List.map_append,List.map_cons] at measured
  have index : indices[j] = j := by simp [indices]
  rw [index] at measured
  let observe (t : KernelState) (k : Fin 8) := Control.gateByte t (0x4479d0+off+k.val)
  obtain ⟨pre,x,post,_,_,_,hist,_,_,mx,selx,pos,step,mu,carry⟩ := Receive.block_after_on inv sel
    (transfers.noExceptional inv (crypto_caller_protected member) (crypto_caller_single member))
    (fun t ht => away ⟨t,ht⟩) (Nat.le_refl _) pc
    measured outside observe
    (fun m active step mem => by
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
      rcases List.mem_append.mp (kept _ (List.mem_map.mpr ⟨t,ht,congrArg BitVec.toNat eq⟩)) with ordinary | extraPC
      · obtain ⟨tabs,same⟩ := keep_word listed m active step ordinary
        exact ⟨tabs,funext same⟩
      · have ext := quiet m active extraPC step
        exact ⟨by unfold KernelTables; rw [ext],funext fun k => by simp only [observe,Control.gateByte,ext]⟩)
    (fun view => funext fun k => Receive.byte_view view _)
  obtain ⟨cursor,atStore⟩ := inv.prefix pre.length x (by simp [hist])
  rw [hist] at atStore
  have prior : Invariant installed pre x.before cursor := by simpa using atStore
  obtain ⟨tabs,word⟩ := writes prior selx pos step
  obtain ⟨active,eq⟩ := carry tabs
  change property (observe s)
  rw [eq]
  exact word mu active

theorem frameWord_of_reached_store_on {b : BlockSpan} (member : b ∈ callBlocks)
    (j off n : Nat) (inside : j < b.steps)
    (away : ∀ t : Fin b.steps, b.pc (t.val+1) ≠ 0x400000)
    (outside : ¬ ChildWindow (b.pc j).toNat)
    (rows : List DispatcherStore) (listed : ∀ r ∈ rows, r.pc ∈ dispatcherLocalStores.map DispatcherStore.pc)
    (extra : List Nat)
    (quiet : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      s.RIP.toNat ∈ extra → Engine.step P s (.run i) = .next u es → u.external = s.external)
    (kept : ∀ p ∈ ((List.range b.steps).drop (j+1)).map (fun t => (b.pc t).toNat), p ∈ keepsWordPCs rows off ++ extra)
    (bss : 0x408000 ≤ 0x4479d0 + off ∧ 0x4479d0 + off + 8 ≤ 0x554728) (small : n < 2^64)
    (writes : ∀ {h w s i u es}, Invariant installed h s w → Control.selected s → s.RIP = b.pc j →
      Engine.step P s (.run i) = .next u es →
      KernelTables s u ∧ memLoad u.external (BitVec.ofNat 64 (0x4479d0+off)) 64 = BitVec.ofNat 64 n)
    {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = b.pc b.steps) :
    Control.frameWord s (0x4479d0+off) n := by
  let observed (bytes : Fin 8 → Option UInt8) := ∀ k, bytes k = some (storedByte (BitVec.ofNat 64 n) k.val)
  have atCall := stackBytes_of_reached_store_on member j off inside away outside rows listed extra quiet kept observed
    (fun prior active atRow step => by
      obtain ⟨tables,word⟩ := writes prior active atRow step
      exact ⟨tables,fun after selected k => Receive.stored_word_bytes after selected _ _ word bss.1 bss.2 k.val k.isLt⟩)
    transfers inv sel pc
  exact StoredWord.frame (fun k hk => atCall ⟨k,hk⟩) inv sel small

theorem frameWord_of_reached_store {b : BlockSpan} (member : b ∈ callBlocks) (coverage : GateTransferCoverage)
    (j off n : Nat) (inside : j < b.steps)
    (away : ∀ t : Fin b.steps, b.pc (t.val+1) ≠ 0x400000)
    (outside : ¬ ChildWindow (b.pc j).toNat)
    (rows : List DispatcherStore) (listed : ∀ r ∈ rows, r.pc ∈ dispatcherLocalStores.map DispatcherStore.pc)
    (extra : List Nat)
    (quiet : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      s.RIP.toNat ∈ extra → Engine.step P s (.run i) = .next u es → u.external = s.external)
    (kept : ∀ p ∈ ((List.range b.steps).drop (j+1)).map (fun t => (b.pc t).toNat), p ∈ keepsWordPCs rows off ++ extra)
    (bss : 0x408000 ≤ 0x4479d0 + off ∧ 0x4479d0 + off + 8 ≤ 0x554728) (small : n < 2^64)
    (writes : ∀ {h w s i u es}, Invariant installed h s w → Control.selected s → s.RIP = b.pc j →
      Engine.step P s (.run i) = .next u es →
      KernelTables s u ∧ memLoad u.external (BitVec.ofNat 64 (0x4479d0+off)) 64 = BitVec.ofNat 64 n)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = b.pc b.steps) :
    Control.frameWord s (0x4479d0+off) n :=
  frameWord_of_reached_store_on member j off n inside away outside rows listed extra quiet kept bss small writes
    (coverage.prior inv) inv sel pc

theorem frameWord_of_store_on {b : BlockSpan} (member : b ∈ callBlocks)
    (j off n : Nat) (inside : j < b.steps)
    (away : ∀ t : Fin b.steps, b.pc (t.val+1) ≠ 0x400000)
    (outside : ¬ ChildWindow (b.pc j).toNat)
    (rows : List DispatcherStore) (listed : ∀ r ∈ rows, r.pc ∈ dispatcherLocalStores.map DispatcherStore.pc)
    (kept : ∀ p ∈ ((List.range b.steps).drop (j+1)).map (fun t => (b.pc t).toNat), p ∈ keepsWordPCs rows off)
    (bss : 0x408000 ≤ 0x4479d0 + off ∧ 0x4479d0 + off + 8 ≤ 0x554728) (small : n < 2^64)
    (writes : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = b.pc j →
      Engine.step P s (.run i) = .next u es →
      KernelTables s u ∧ memLoad u.external (BitVec.ofNat 64 (0x4479d0+off)) 64 = BitVec.ofNat 64 n)
    {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = b.pc b.steps) :
    Control.frameWord s (0x4479d0+off) n :=
  frameWord_of_reached_store_on member j off n inside away outside rows listed []
    (fun _ _ no => (List.not_mem_nil no).elim) (by simpa using kept) bss small
    (fun prior => writes prior.endpoint.refined.machine) transfers inv sel pc

end ProvableZdr.Gate.Proof.CallSetup
