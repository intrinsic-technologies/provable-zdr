import ProvableZdr.Gate.Contracts.CallSetup.ImmediateWord
import ProvableZdr.Gate.Contracts.CallSetup.MeasuredAssignment
import ProvableZdr.Gate.Contracts.CallSetup.EffectSite

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge

structure StackWordRule where
  row : GateEffectSite
  off : Nat
  src : RegisterSource
  read : ∀ (s : KernelState) bits u, (row.effect (attemptState s bits)).Holds s u →
    memLoad u.external (s.regValue .rsp + BitVec.ofNat 64 off) 64 = src.value s

macro "stack_word " r:term ", " off:num ", " src:term : term =>
  `(StackWordRule.mk $r $off $src (by intro s bits u holds; exact holds.writes))

theorem StackWordRule.at_call {b : BlockSpan} (member : b ∈ callBlocks) (coverage : GateTransferCoverage)
    (r : StackWordRule) (j n : Nat) (inside : j < b.steps) (location : b.pc j = r.row.pc)
    (phase : 0x4011b1 ≤ (b.pc j).toNat ∧ (b.pc j).toNat ≤ 0x4057e4)
    (away : ∀ t : Fin b.steps, b.pc (t.val+1) ≠ 0x400000) (outside : ¬ ChildWindow (b.pc j).toNat)
    (stores : List DispatcherStore) (listed : ∀ row ∈ stores, row.pc ∈ dispatcherLocalStores.map DispatcherStore.pc)
    (moves : List AssignmentRule)
    (kept : ∀ p ∈ ((List.range b.steps).drop (j+1)).map (fun t => (b.pc t).toNat),
      p ∈ keepsWordPCs stores r.off ++ moves.map AssignmentRule.pc)
    (bss : 0x408000 ≤ 0x4479d0+r.off ∧ 0x4479d0+r.off+8 ≤ 0x554728) (small : n < 2^64)
    (value : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = b.pc j →
      r.src.value s = BitVec.ofNat 64 n)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = b.pc b.steps) :
    Control.frameWord s (0x4479d0+r.off) n := by
  apply frameWord_of_reached_store member coverage j r.off n inside away outside stores listed
    (moves.map AssignmentRule.pc) _ kept bss small _ inv sel ip
  · intro h s i u es m active pc step
    obtain ⟨rule,_,eq⟩ := List.mem_map.mp pc
    exact (rule.run m active eq.symm step).1
  · intro h w s i u es prior active pc step
    have m := prior.endpoint.refined.machine
    have stack : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp (m.dispatcher.stack _
      (Control.activeContext active.1 active.2) (.inl
      (by change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4; rw [pc]; exact phase)))
    have result := r.row.step m active (pc.trans location) step
    refine ⟨by unfold KernelTables; rw [result.2],?_⟩
    have word := r.read s i.bits u result.1
    rw [stack,value prior active pc] at word
    rw [BitVec.ofNat_add]; exact word

/-! ### At one history, with the history split at the store

The store obligation sees where the store edge sits in the history, so a caller can supply
facts about that prefix (for instance from the archive of the history induction). -/

/-- `stackBytes_of_reached_store_on` whose store obligation sees the split of the history. -/
theorem stackBytes_of_store_split {b : BlockSpan} (member : b ∈ callBlocks)
    (j off : Nat) (inside : j < b.steps)
    (away : ∀ t : Fin b.steps, b.pc (t.val+1) ≠ 0x400000)
    (outside : ¬ ChildWindow (b.pc j).toNat)
    (rows : List DispatcherStore) (listed : ∀ r ∈ rows, r.pc ∈ dispatcherLocalStores.map DispatcherStore.pc)
    (extra : List Nat)
    (quiet : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      s.RIP.toNat ∈ extra → Engine.step P s (.run i) = .next u es → u.external = s.external)
    (kept : ∀ p ∈ ((List.range b.steps).drop (j+1)).map (fun t => (b.pc t).toNat), p ∈ keepsWordPCs rows off ++ extra)
    (property : (Fin 8 → Option UInt8) → Prop) {h s w}
    (writes : ∀ {pre x post c t i u es}, h = pre ++ x :: post → x.before = t → Invariant installed pre t c →
      Control.selected t → t.RIP = b.pc j → Engine.step P t (.run i) = .next u es → KernelTables t u ∧
        ∀ {hist}, Control.MachineControl hist u → Control.selected u →
          property (fun k => Control.gateByte u (0x4479d0+off+k.val)))
    (transfers : PriorTransfers h) (inv : Invariant installed h s w) (sel : Control.selected s)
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
      · obtain ⟨tabs,same⟩ := (privconst% ProvableZdr.Gate.Contracts.CallSetup.ImmediateWord
          ProvableZdr.Gate.Proof.CallSetup.keep_word) listed m active step ordinary
        exact ⟨tabs,funext same⟩
      · have ext := quiet m active extraPC step
        exact ⟨by unfold KernelTables; rw [ext],funext fun k => by simp only [observe,Control.gateByte,ext]⟩)
    (fun view => funext fun k => Receive.byte_view view _)
  obtain ⟨cursor,atStore⟩ := inv.prefix pre.length x (by simp [hist])
  rw [hist] at atStore
  have prior : Invariant installed pre x.before cursor := by simpa using atStore
  obtain ⟨tabs,word⟩ := writes (by rw [hist]; try simp) rfl prior selx pos step
  obtain ⟨active,eq⟩ := carry tabs
  change property (observe s)
  rw [eq]
  exact word mu active

/-- `frameWord_of_reached_store_on` whose store obligation sees the split of the history. -/
theorem frameWord_of_store_split {b : BlockSpan} (member : b ∈ callBlocks)
    (j off n : Nat) (inside : j < b.steps)
    (away : ∀ t : Fin b.steps, b.pc (t.val+1) ≠ 0x400000)
    (outside : ¬ ChildWindow (b.pc j).toNat)
    (rows : List DispatcherStore) (listed : ∀ r ∈ rows, r.pc ∈ dispatcherLocalStores.map DispatcherStore.pc)
    (extra : List Nat)
    (quiet : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      s.RIP.toNat ∈ extra → Engine.step P s (.run i) = .next u es → u.external = s.external)
    (kept : ∀ p ∈ ((List.range b.steps).drop (j+1)).map (fun t => (b.pc t).toNat), p ∈ keepsWordPCs rows off ++ extra)
    (bss : 0x408000 ≤ 0x4479d0 + off ∧ 0x4479d0 + off + 8 ≤ 0x554728) (small : n < 2^64) {h s w}
    (writes : ∀ {pre x post c t i u es}, h = pre ++ x :: post → x.before = t → Invariant installed pre t c →
      Control.selected t → t.RIP = b.pc j → Engine.step P t (.run i) = .next u es →
      KernelTables t u ∧ memLoad u.external (BitVec.ofNat 64 (0x4479d0+off)) 64 = BitVec.ofNat 64 n)
    (transfers : PriorTransfers h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = b.pc b.steps) :
    Control.frameWord s (0x4479d0+off) n := by
  let observed (bytes : Fin 8 → Option UInt8) := ∀ k, bytes k = some (storedByte (BitVec.ofNat 64 n) k.val)
  have atCall := stackBytes_of_store_split member j off inside away outside rows listed extra quiet kept observed
    (fun split eq prior active atRow step => by
      obtain ⟨tables,word⟩ := writes split eq prior active atRow step
      exact ⟨tables,fun after selected k => Receive.stored_word_bytes after selected _ _ word bss.1 bss.2 k.val k.isLt⟩)
    transfers inv sel pc
  exact StoredWord.frame (fun k hk => atCall ⟨k,hk⟩) inv sel small

/-- `StackWordRule.at_call` at one history; the stored value is supplied at the split of the
history at the store. -/
theorem StackWordRule.at_call_split {b : BlockSpan} (member : b ∈ callBlocks)
    (r : StackWordRule) (j n : Nat) (inside : j < b.steps) (location : b.pc j = r.row.pc)
    (phase : 0x4011b1 ≤ (b.pc j).toNat ∧ (b.pc j).toNat ≤ 0x4057e4)
    (away : ∀ t : Fin b.steps, b.pc (t.val+1) ≠ 0x400000) (outside : ¬ ChildWindow (b.pc j).toNat)
    (stores : List DispatcherStore) (listed : ∀ row ∈ stores, row.pc ∈ dispatcherLocalStores.map DispatcherStore.pc)
    (moves : List AssignmentRule)
    (kept : ∀ p ∈ ((List.range b.steps).drop (j+1)).map (fun t => (b.pc t).toNat),
      p ∈ keepsWordPCs stores r.off ++ moves.map AssignmentRule.pc)
    (bss : 0x408000 ≤ 0x4479d0+r.off ∧ 0x4479d0+r.off+8 ≤ 0x554728) (small : n < 2^64) {h s w}
    (value : ∀ {pre x post c}, h = pre ++ x :: post → Invariant installed pre x.before c →
      Control.selected x.before → x.before.RIP = b.pc j → r.src.value x.before = BitVec.ofNat 64 n)
    (transfers : PriorTransfers h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = b.pc b.steps) :
    Control.frameWord s (0x4479d0+r.off) n := by
  apply frameWord_of_store_split member j r.off n inside away outside stores listed
    (moves.map AssignmentRule.pc) _ kept bss small _ transfers inv sel ip
  · intro h s i u es m active pc step
    obtain ⟨rule,_,eq⟩ := List.mem_map.mp pc
    exact (rule.run m active eq.symm step).1
  · intro pre x post c t i u es split eq prior active pc step
    subst eq
    have m := prior.endpoint.refined.machine
    have stack : x.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp (m.dispatcher.stack _
      (Control.activeContext active.1 active.2) (.inl
      (by change 0x4011b1 ≤ x.before.RIP.toNat ∧ x.before.RIP.toNat ≤ 0x4057e4; rw [pc]; exact phase)))
    have result := r.row.step m active (pc.trans location) step
    refine ⟨by unfold KernelTables; rw [result.2],?_⟩
    have word := r.read x.before i.bits u result.1
    rw [stack,value split prior active pc] at word
    rw [BitVec.ofNat_add]; exact word

end ProvableZdr.Gate.Proof.CallSetup
