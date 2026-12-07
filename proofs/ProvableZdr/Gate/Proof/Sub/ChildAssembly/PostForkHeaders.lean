import ProvableZdr.Gate.Proof.Sub.ChildAssembly.PostForkRow
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface
import ProvableZdr.Gate.Proof.Sub.Kept.Edge

/-! # The site headers of a history (moved from `PostForkNumbers.lean`)

The fold lemmas of `siteAt` and `headerAt`, the launch header PCs, and the "kept since" row
contradiction `header_of_since`, which read no machine fact. They stay below
`Machine/HistoryInduction`, so a step lemma of the history induction can use them.
`header_of_since_on` asks `EntryFirst` only at the anchor states of its own history
(`EntryFirstOn`); `header_of_since` is that form with `EntryFirst` everywhere. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov
open Sub.Kept Sub.Pid1OpenSites.Launch


/-- When PID 1 is selected at the entry point it has stood on no site header. No instruction
transfers to 0x400000, so PID 1 is there only before its first step. Proved as `entryFirst`
(`EntryFirst.lean`). -/
def EntryFirst : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400000 →
    headerAt h s = none

namespace PostFork

/-! ## Headers -/

/-- The fold of `siteAt`. -/
abbrev siteF : Site → Edge → Site := fun site e => (enterSite e.before).getD site

/-- The fold of `headerAt`. -/
abbrev hdrF : Option (BitVec 64) → Edge → Option (BitVec 64) :=
  fun pc e => if (enterSite e.before).isSome then some e.before.RIP else pc

theorem fold_pair : ∀ (l : List Edge) (a : Site) (b : Option (BitVec 64)),
    (a = .boot ∧ b = none ∨ ∃ t : KernelState, enterSite t = some a ∧ b = some t.RIP) →
    (l.foldl siteF a = .boot ∧ l.foldl hdrF b = none) ∨
      ∃ t : KernelState, enterSite t = some (l.foldl siteF a) ∧ l.foldl hdrF b = some t.RIP
  | [], _, _, P => P
  | e :: l, a, b, P => by
    simp only [List.foldl_cons]
    apply fold_pair l
    cases hE : enterSite e.before with
    | none => simpa [siteF, hdrF, hE] using P
    | some site => exact .inr ⟨e.before, by simp [siteF, hE], by simp [hdrF, hE]⟩

theorem fold_last : ∀ (l : List Edge) (b : Option (BitVec 64)),
    l.foldl hdrF b = b ∨
      ∃ x ∈ l, (enterSite x.before).isSome = true ∧ l.foldl hdrF b = some x.before.RIP
  | [], _ => .inl rfl
  | e :: l, b => by
    simp only [List.foldl_cons]
    rcases fold_last l (hdrF b e) with eq | ⟨x, mem, hx, eq⟩
    · rw [eq]
      by_cases hE : (enterSite e.before).isSome = true
      · exact .inr ⟨e, List.mem_cons_self, hE, by simp [hdrF, hE]⟩
      · left
        simp [hdrF, hE]
    · exact .inr ⟨x, List.mem_cons_of_mem _ mem, hx, eq⟩

/-- At the launch site, off a header, the last header is a launch header. -/
theorem header_of_site {h s} (site : siteAt h s = .launch) (off : (enterSite s).isSome = false) :
    ∃ t : KernelState, enterSite t = some .launch ∧ headerAt h s = some t.RIP := by
  have none_ : enterSite s = none := by
    cases hE : enterSite s with
    | none => rfl
    | some _ => simp [hE] at off
  unfold siteAt at site
  unfold headerAt
  rw [none_] at site
  simp only [Option.getD_none] at site
  simp only [off, Bool.false_eq_true, ite_false]
  rcases fold_pair h .boot none (.inl ⟨rfl, rfl⟩) with ⟨boot, _⟩ | ⟨t, hT, hd⟩
  · exact absurd (site.symm.trans boot) (by decide)
  · exact ⟨t, site ▸ hT, hd⟩

theorem launch_rip {t : KernelState} (hE : enterSite t = some .launch) :
    t.RIP.toNat = 0x400eb5 ∨ t.RIP.toNat = 0x4037a5 ∨ t.RIP.toNat = 0x403a61 := by
  unfold enterSite at hE
  split at hE
  · cases hE
  split at hE
  · cases hE
  split at hE <;> first | (cases hE; done) | omega | (split at hE <;> cases hE)

/-- The header PCs other than the fork call, the no-child cleanup and the two crypto calls. -/
def headerNats : List Nat := [0x400083, 0x400b5d, 0x400d32, 0x400d56, 0x400da8, 0x400e30,
  0x400e89, 0x400eb5, 0x400ecf, 0x400fb8, 0x40105c, 0x40114b, 0x4036db, 0x40398d, 0x403af3]

theorem header_isSome {u : KernelState} (sel : Control.selected u) {n : Nat}
    (pc : u.RIP.toNat = n) (mem : n ∈ headerNats) : (enterSite u).isSome = true := by
  obtain ⟨cur, user⟩ := sel
  unfold enterSite
  simp only [cur, user, bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ite_false]
  rw [pc]
  simp only [headerNats, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> rfl

theorem selected_of_enterSite {u : KernelState} (hdr : (enterSite u).isSome = true) :
    Control.selected u := by
  unfold enterSite at hdr
  by_cases g : (u.external.current != some pid1 ||
      !(u.external.task? pid1).any fun t => t.phase.isUser) = true
  · simp only [g, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hdr
  · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
      Decidable.not_not, Bool.not_eq_false] at g
    exact ⟨g.1, g.2⟩

/-- The contradiction of a "kept since" row whose anchors are header PCs or the entry point: the
last header of the history is neither live nor an anchor, yet the row held at `s`. -/
theorem header_of_since {r : Row} {h s val} (since : r.Since h s val)
    (anchors : ∀ p ∈ r.anchors, p.lo = p.hi ∧ ((p.lo = 0x400000 ∧ EntryFirst) ∨ p.lo ∈ headerNats))
    (noReturns : r.returns = []) (off : (enterSite s).isSome = false) {pc : BitVec 64}
    (hd : headerAt h s = some pc) (reach : ReleasePC.reached pc.toNat = true)
    (away : ∀ p ∈ r.live ++ r.anchors, ¬ (p.lo ≤ pc.toNat ∧ pc.toNat ≤ p.hi)) : False := by
  obtain ⟨h0, e0, w0, rest, i, rfl, inv0, _, sel0, anchored, _, _, stay, _⟩ := since
  obtain ⟨_, p0, mem0, lo0, hi0, _⟩ : ReleasePC.reached e0.before.RIP.toNat = true ∧
      ∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture e0.before) p := by
    rcases anchored with a | ⟨p, mem, _⟩
    · exact a
    · rw [noReturns] at mem
      cases mem
  change p0.lo ≤ e0.before.RIP.toNat at lo0
  change e0.before.RIP.toNat ≤ p0.hi at hi0
  obtain ⟨single, kind⟩ := anchors p0 mem0
  have at0 : e0.before.RIP.toNat = p0.lo := by omega
  unfold headerAt at hd
  simp only [off, Bool.false_eq_true, ite_false, List.foldl_append, List.foldl_cons] at hd
  change rest.foldl hdrF (hdrF (h0.foldl hdrF none) e0) = some pc at hd
  rcases fold_last rest (hdrF (h0.foldl hdrF none) e0) with eq | ⟨x, mem, hx, eq⟩
  · rw [eq] at hd
    by_cases hE : (enterSite e0.before).isSome = true
    · simp only [hdrF, hE, ite_true, Option.some.injEq] at hd
      subst hd
      exact away p0 (List.mem_append_right _ mem0) ⟨by omega, by omega⟩
    · simp only [hdrF, hE, Bool.false_eq_true, ite_false] at hd
      rcases kind with ⟨e, entry⟩ | hdrPC
      · have ripE : e0.before.RIP = 0x400000 := BitVec.eq_of_toNat_eq (by rw [at0, e]; rfl)
        have none_ := entry inv0 sel0 ripE
        unfold headerAt at none_
        simp only [hE, Bool.false_eq_true, ite_false] at none_
        change h0.foldl hdrF none = none at none_
        rw [none_] at hd
        cases hd
      · exact hE (header_isSome sel0 at0 hdrPC)
  · rw [eq] at hd
    cases Option.some.inj hd
    obtain ⟨pre, post, split⟩ := List.append_of_mem mem
    obtain ⟨p, memP, loP, hiP, _⟩ := stay pre x post split _
      (here_capture (selected_of_enterSite hx)) reach
    exact away p memP ⟨loP, hiP⟩

theorem sys_toNat {q : BitVec 64} (m : q ∈ syscallPCs) :
    q.toNat ∈ Coverage.syscallRows.map Prod.fst :=
  Coverage.syscallRows_pcs ▸ List.mem_map_of_mem m

/-- The callers of `record_phase` other than the launch. -/
def wrongCallers : List Nat := [0x400d48, 0x400dbe, 0x400e45, 0x400e9d, 0x400fce]

theorem wrong_cont : (successors.all fun p => !(wrongCallers.contains p.1) ||
    match p.2 with
    | .call _ c => c != 0x400ecf
    | _ => true) = true := by decide +kernel

/-! ## Decided facts about the row -/

theorem live_of_bad : ∀ x ∈ Coverage.syscallRows, x.2 ∉ [0, 3, 57, 61, 62, 230] →
    ∃ p ∈ postForkRow.live, p.chain = [] ∧ p.lo ≤ x.1 ∧ x.1 ≤ p.hi := by decide +kernel

theorem anchors_ok : ∀ p ∈ postForkRow.anchors,
    p.lo = p.hi ∧ (p.lo = 0x400000 ∨ p.lo ∈ headerNats) := by decide +kernel

theorem away_fork : ∀ p ∈ postForkRow.live ++ postForkRow.anchors,
    ¬ (p.lo ≤ 0x4037a5 ∧ 0x4037a5 ≤ p.hi) := by decide +kernel

theorem away_noChild : ∀ p ∈ postForkRow.live ++ postForkRow.anchors,
    ¬ (p.lo ≤ 0x403a61 ∧ 0x403a61 ≤ p.hi) := by decide +kernel

end PostFork

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
