import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadExtractRegs

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge CallSetup

private abbrev cellAddr := privconst% ProvableZdr.Gate.Contracts.CallSetup.ExtractDescriptorWords ProvableZdr.Gate.Proof.CallSetup.addr
private abbrev cellValue := privconst% ProvableZdr.Gate.Contracts.CallSetup.ExtractDescriptorWords ProvableZdr.Gate.Proof.CallSetup.value
private abbrev moves := privconst% ProvableZdr.Gate.Contracts.CallSetup.ExtractDescriptorWords ProvableZdr.Gate.Proof.CallSetup.moves

private theorem span_sites (k : ExtractSite) (z : Fin 8) :
    ∀ a : Fin k.span.steps, k.span.steps-k.wordStores[z].1 ≤ a.val →
      ¬ ChildWindow (k.span.pc a.val).toNat ∧ k.span.pc (a.val+1) ≠ 0x400000 := by
  cases k <;> revert z <;> decide +kernel

private theorem span_later (k : ExtractSite) (z : Fin 8) :
    ∀ a : Fin k.span.steps, k.span.steps-k.wordStores[z].1 < a.val →
      (k.span.pc a.val).toNat ∈ keepsWordPCs k.localWords k.wordStores[z].2.off ++ (moves k).map AssignmentRule.pc := by
  cases k <;> revert z <;> decide +kernel

/-- The eight descriptor words at each extract CALL come from the measured stores to the
frame. The fourth EAE pointer is the sole register-valued store. -/
theorem extract_word (k : ExtractSite) (z : Fin 8) {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (sel : Control.selected s) (pc : s.RIP.toNat = k.pc) :
    Control.frameWord s (cellAddr k z) (cellValue k z) := by
  let b := k.span
  let r := k.wordStores[z].2
  let j := b.steps-k.wordStores[z].1
  let n := cellValue k z
  obtain ⟨inside,location,phase,_,_,_,bss,small,addr,source⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.CallSetup.ExtractDescriptorWords ProvableZdr.Gate.Proof.CallSetup.rows_measured) k z
  have sites := span_sites k z
  have later := span_later k z
  let F (_ : Nat) (t : KernelState) := StoredWord t (0x4479d0+r.off) n
  have block : b ∈ callBlocks := List.getElem_mem ..
  have atCall := caller_field block j F sites (fun view old l lt => (Receive.byte_view view _).trans (old l lt)) (by
    intro a ha pre t v i u es _ priorTransfers iv on ip prev step after _
    by_cases first : a.val = j
    · rw [first] at ip
      have sp : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
        (iv.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext on.1 on.2)
          (.inl (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [ip]; exact phase)))
      have fromReg : r.src.value t = BitVec.ofNat 64 n := by
        change k.wordStores[z].2.src.value t = _
        rw [source]
        cases k with
        | eae =>
          by_cases fourth : z.val = 3
          · obtain rfl : z = 3 := Fin.ext fourth
            exact extract_lea iv priorTransfers on (ip.trans (by
              change ExtractSite.eae.span.pc (ExtractSite.eae.span.steps-12) = 0x403497
              decide +kernel))
          · change (if z.val == 3 then RegisterSource.copy .rax else .immediate (cellValue .eae z)).value t = _
            simp [fourth,RegisterSource.value,n]
        | _ => rfl
      have result := r.row.step iv.endpoint.refined.machine on (ip.trans location) step
      have tabs : KernelTables t u := by unfold KernelTables; rw [result.2]
      refine ⟨tabs,?_⟩
      have word := r.read t i.bits u result.1
      rw [sp,fromReg] at word
      have active : Control.selected u := by
        unfold Control.selected
        rw [result.2]; exact on
      exact Receive.stored_word_bytes after.endpoint.refined.machine active _ _ (by rw [BitVec.ofNat_add]; exact word) bss.1 bss.2
    · have lt : j < a.val := by omega
      have known := prev lt
      rcases List.mem_append.mp (later a lt) with kept | moved
      · obtain ⟨tabs,same⟩ := (privconst% ProvableZdr.Gate.Contracts.CallSetup.ImmediateWord
          ProvableZdr.Gate.Proof.CallSetup.keep_word) k.localWords_listed iv.endpoint.refined.machine on step (ip ▸ kept)
        exact ⟨tabs,fun l hl => (same ⟨l,hl⟩).trans (known l hl)⟩
      · obtain ⟨row,_,atRow⟩ := List.mem_map.mp moved
        obtain ⟨ext,_⟩ := row.run iv.endpoint.refined.machine on ((congrArg BitVec.toNat ip).trans atRow.symm) step
        exact ⟨by unfold KernelTables; rw [ext],fun l hl => by simpa only [Control.gateByte,ext] using known l hl⟩)
    past inv (k := b.steps) inside (Nat.le_refl _) ⟨_,Control.activeContext sel.1 sel.2,
      BitVec.toNat_inj.mp (pc.trans (by cases k <;> decide +kernel))⟩
  change 0x4479d0+r.off = cellAddr k z at addr
  rw [← addr]
  exact StoredWord.frame atCall inv sel small

/-- The four HKDF extract CALLs each supply direction, all six register arguments,
and eight descriptor words from the current record and its classified prefix. -/
theorem extract_source (k : ExtractSite) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP.toNat = k.pc) : ExtractCaller k s := by
  apply extract_caller k inv src.extra.transfers sel pc
  refine ⟨src.machine.pid1Ctx.df sel,?_⟩
  intro i
  let p : Fin 8 := ⟨i.val,by have := i.isLt; omega⟩
  let l : Fin 8 := ⟨i.val+4,by have := i.isLt; omega⟩
  have left := extract_word k p inv src.extra.transfers sel pc
  have right := extract_word k l inv src.extra.transfers sel pc
  have lo : p.val < 4 := i.isLt
  have hi : ¬ l.val < 4 := by dsimp [l]; omega
  have pos : l.val-4 = i.val := by dsimp [l]; omega
  have same : l.val%4 = i.val := by dsimp [l]; have := i.isLt; omega
  unfold cellAddr cellValue at left right
  change Control.frameWord s (if p.val < 4 then 0x4479f0+8*p.val else k.lens+8*(p.val-4))
    (if p.val < 4 then (k.cells[p.val%4]'(Nat.mod_lt _ (by decide))).1
      else (k.cells[p.val%4]'(Nat.mod_lt _ (by decide))).2) at left
  change Control.frameWord s (if l.val < 4 then 0x4479f0+8*l.val else k.lens+8*(l.val-4))
    (if l.val < 4 then (k.cells[l.val%4]'(Nat.mod_lt _ (by decide))).1
      else (k.cells[l.val%4]'(Nat.mod_lt _ (by decide))).2) at right
  exact ⟨by simpa only [lo,↓reduceIte,Nat.mod_eq_of_lt lo,p,Fin.getElem_fin] using left,
    by simpa only [hi,↓reduceIte,pos,same,Fin.getElem_fin] using right⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
