import ProvableZdr.Gate.Proof.Sub.PostForkRows.LaunchReadSrc
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.LaunchActiveCore
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.PostForkNumbersSrc
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ServingModel
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActiveClose
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.AfterAnchor
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource

/-! # The post-fork close site on the source facts

Copy of `noModel_of_suffix`, `noOpen_selected`, `noModel_post`, `pipe_above_two` and
`parentCloseSite` (`Sites.lean`) with a `SourceFacts` argument in place of `inv.sourceFacts`:

* the descriptor agreement is `Pid1Table.ledgerAgrees_of_history` on the archived machine
  invariants, passed to the `_of_agreement` forms of `slotModel_step`, `loaded_no_model` and
  `word_close_bound`;
* the clock row holds by `ChildAssembly.LaunchActiveProof.clock_holds_src`, the saved sites come from
  `saved_site_mi`, and the post-fork numbers from `ChildAssembly.postForkNumbers_at`;
* the close callers come from `postForkCloseCallers_src`.

So the module stays below `Machine/HistoryInduction`. -/

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Pid1OpenSites.Launch
open LinuxUser.Machine CallSetup Census Census.Prov Kept ChildAssembly ChildAssembly.PostFork
open Pid1OpenSites Pid1FdSources ChildAssembly.LaunchActiveProof

/-- `ParentCloseSite` at a state with source facts (the type of `ParentCloseSiteSrc`). -/
def ParentCloseSiteAt : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SourceFacts h s → SavedCall h s task entry 3 →
    ¬ Prepare h s → ∀ file, savedFile s task entry = some file → ∃ id, file.target = .pipe id

private theorem agreeS : SourceAgreement := fun inv src =>
  Sub.Pid1Table.ledgerAgrees_of_history inv src.prefixMachine

private theorem noModel_of_suffixS {h s w pre e rest} (inv : Invariant installed h s w)
    (src : SourceFacts h s)
    (cut : h = pre ++ e :: rest) (initial : ¬ModelOpen.SlotModel (pid1FdLedger pre))
    (noOpen : ∀ x ∈ e :: rest, ¬ModelOpen.ModelOpenTwo x) : ¬ModelOpen.SlotModel (pid1FdLedger h) := by
  have advance {p x tail} (atX : h = p ++ x :: tail) (old : ¬ModelOpen.SlotModel (pid1FdLedger p))
      (away : ¬ModelOpen.ModelOpenTwo x) : ¬ModelOpen.SlotModel (pid1FdLedger (p ++ [x])) := by
    obtain ⟨_, prior⟩ := inv_at inv atX
    intro held
    exact away ((ModelOpen.slotModel_step_of_agreement agreeS prior (src_prefix src atX)
      (step_at inv atX) held).resolve_left old)
  apply after_anchor (C := fun g _ => ¬ModelOpen.SlotModel (pid1FdLedger g)) inv cut
    (advance cut initial (noOpen e List.mem_cons_self))
  intro p x tail split old
  exact advance (tail := tail) (by simp [cut, split]) old (noOpen x (by simp [split]))

private theorem noOpen_selectedS {e : Edge} (sel : Control.selected e.before) : ¬ModelOpen.ModelOpenTwo e := by
  rintro ⟨c, seen, pid, _⟩
  obtain ⟨task, entry, found, phase, _, _⟩ := Proof.pid1_call_entry seen pid
  obtain ⟨_, user⟩ := sel
  rw [found] at user
  rcases phase with ph | ⟨_, ph⟩ <;> simp [ph, Task.Phase.isUser] at user

/-- The last launch header traces back to the sampled clock. In between, and after the header,
PID 1 cannot reopen the model file on descriptor 2. -/
private theorem noModel_postS {h s w task entry nr} (inv : Invariant installed h s w)
    (src : SourceFacts h s)
    (saved : SavedCall h s task entry nr) (post : ¬ Prepare h s) : ¬ ModelOpen.SlotModel (pid1FdLedger h) := by
  have off : (enterSite s).isSome = false := by
    unfold enterSite
    rcases saved.saved with ph | ⟨_, ph⟩ <;> simp [saved.found, ph, Task.Phase.isUser]
  have offN : enterSite s = none := by cases x : enterSite s <;> simp_all
  obtain ⟨pre, e, tail, rfl, header, rest⟩ := last_header saved.site off
  have hd := (after_last (hA := pre) header rest offN).2
  have later : e.before.RIP ≠ 0x400eb5 := fun eq => post (by unfold Prepare; rw [hd, eq])
  obtain ⟨v, prior⟩ := inv_at inv (pre := pre) (x := e) (tail := tail) rfl
  have priorSrc : SourceFacts pre e.before := src_prefix src rfl
  have sel := PostFork.selected_of_enterSite (u := e.before) (by rw [header]; rfl)
  have atHeader : ∃ p ∈ clockRow.live, onSpan pre (ThreadContext.capture e.before) p := by
    rcases launch_rip header with setup | fork | cleanup
    · exact (later (BitVec.eq_of_toNat_eq setup)).elim
    · exact ⟨_, List.mem_cons_self, by change 0x4036e0 ≤ e.before.RIP.toNat; omega,
        by change e.before.RIP.toNat ≤ 0x4037ad; omega, List.nil_prefix⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by change 0x403a61 ≤ e.before.RIP.toNat; omega,
        by change e.before.RIP.toNat ≤ 0x403a61; omega, List.nil_prefix⟩
  obtain ⟨front, clock, _, walk, _, split, clockInv, _, clockSel, anchor, _, _, stay, _⟩ :=
    clock_holds_src prior priorSrc _ (here_capture sel) atHeader
  have clockSrc : SourceFacts front clock.before := src_prefix priorSrc split
  obtain ⟨keys, i, phase, _⟩ := (Pid1Prov.prepClockEntry_of_source clockInv clockSrc
    clockSel (anchor_rip anchor)).starting
  have initial := ModelOpen.loaded_no_model_of_agreement agreeS clockInv clockSrc (by
    change Files.Stage.of (ProvableZdr.Gate.Contracts.Reply.cls (monAt installed front).session.phase) = .loaded
    rw [phase]; rfl)
  have atCut : ¬ModelOpen.SlotModel (pid1FdLedger pre) := by
    apply noModel_of_suffixS prior priorSrc split initial
    intro x member
    rcases List.mem_cons.mp member with rfl | inside
    · exact noOpen_selectedS clockSel
    obtain ⟨p, more, eq⟩ := List.append_of_mem inside
    have atX : pre = (front ++ clock :: p) ++ x :: more := by simp [split, eq]
    have prevSrc := src_prefix priorSrc atX
    rintro ⟨c, seen, who, nr, _⟩
    obtain ⟨_, en, _, _, _, here, row⟩ := saved_site_mi prevSrc.machine seen who
    have reach := syscall_reached _ row
    obtain ⟨sp, member, onSp⟩ := stay p x more eq _ here reach
    have outside : ∀ z ∈ Coverage.syscallRows, z.2 = 2 →
        (clockRow.live ++ clockRow.anchors).all (fun span => !span.has z.1) = true := by decide +kernel
    have excluded := List.all_eq_true.mp (outside _ row nr) sp member
    simp only [has_of_on onSp, Bool.not_true] at excluded
    contradiction
  apply noModel_of_suffixS inv src (pre := pre) (e := e) (rest := tail) rfl atCut
  intro x member
  rcases List.mem_cons.mp member with rfl | inside
  · exact noOpen_selectedS sel
  obtain ⟨p, more, eq⟩ := List.append_of_mem inside
  have atX : pre ++ e :: tail = (pre ++ e :: p) ++ x :: more := by simp [eq]
  obtain ⟨_, prev⟩ := inv_at inv atX
  have prevSrc := src_prefix src atX
  rintro ⟨c, seen, who, nr, _⟩
  obtain ⟨t, en, found, saved', number, _, _⟩ := saved_site_mi prevSrc.machine seen who
  have earlier : ∀ y ∈ p, enterSite y.before = none := fun y m => rest y (eq ▸ List.mem_append_left _ m)
  have ⟨site, hd'⟩ := after_last (hA := pre) header earlier (rest x (eq ▸ List.mem_append_right _ List.mem_cons_self))
  have call : SavedCall (pre ++ e :: p) x.before t en 2 := ⟨site, found, saved', number.trans nr⟩
  exact absurd (postForkNumbers_at prev prevSrc call
    (fun prep => later (Option.some.inj (hd'.symm.trans prep)))) (by decide)

private theorem pipe_above_twoS {h s w file} {n : Nat} (inv : Invariant installed h s w)
    (src : SourceFacts h s)
    (low : 2 ≤ n) (noModel : ¬ModelOpen.SlotModel (pid1FdLedger h))
    (fd : descriptorFile? s pid1 n = some file) : ∃ id, file.target = .pipe id := by
  have agree := agreeS inv src
  obtain ⟨_, _, two, three, four, five, six, seven, high⟩ := src.machine.fds.1
  by_cases last : 8 ≤ n
  · have empty := high n last
    rw [fd] at empty
    contradiction
  have handle (slot : Pid1PipeSlot s n) : ∃ id, file.target = .pipe id := by
    rcases slot with empty | ⟨f, got, id, tgt⟩
    · simp [fd] at empty
    · cases Option.some.inj (fd.symm.trans got)
      exact ⟨id, tgt⟩
  have mem : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases two with empty | ⟨f, got, model | pipe⟩
    · simp [fd] at empty
    · cases Option.some.inj (fd.symm.trans got)
      cases lg : pid1FdLedger h 2 with
      | none =>
        have vacant := descriptor_none_of_free (agree.free 2 lg)
        rw [fd] at vacant
        contradiction
      | some g =>
        obtain ⟨actual, lookup, _, target⟩ := agree.held 2 g lg
        cases Option.some.inj (fd.symm.trans lookup)
        exact (noModel ⟨g, lg, (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelSlotHistory
          ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.old_model) target model⟩).elim
    · cases Option.some.inj (fd.symm.trans got)
      exact pipe
  all_goals apply handle <;> assumption

/-- After the fork, every descriptor PID 1 successfully resolves for close is a pipe end. -/
theorem parentCloseSite_src : ParentCloseSiteAt := by
  intro h s w task en inv src saved post file lookup
  rcases saved.saved with ph | ⟨_, ph⟩
  · have carries : Coverage.Carries task.phase en := .inl ph
    obtain ⟨ip, ret, regs, _⟩ := Pid1Stack.measured_of_carries src.machine saved.found carries
    let ctx := Pid1Prov.savedIssueContext en
    have rip : ctx.RIP = ip := by
      change en.returnPoint.rip - 2 = ip
      rw [ret]; exact BitVec.add_sub_cancel ip 2
    have number : ∀ z ∈ Coverage.syscallRows, z.2 = 3 → z.1 = 0x400232 := by decide
    have pc : ctx.RIP.toNat = 0x400232 := by rw [rip]; exact number _ regs.row saved.number
    have here : Here s ctx := .inr ⟨_, _, saved.found, carries, rfl⟩
    obtain ⟨caller, mem, chain⟩ := postForkCloseCallers_src inv src saved post
    have covered : ∀ c ∈ [0x4037d9,0x4037fd,0x403821,0x4004c7], covers MTruncate.armPath.live 0x400232 [c] = true := by decide +kernel
    obtain ⟨p, m, lo, hi, chainAt⟩ := covers_sound (covered _ mem) chain
    have active := activated_on_arm inv src here ⟨p, m, pc ▸ lo, pc ▸ hi, chainAt⟩
    have word : ∃ c : WordClose, c.caller = caller := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact ⟨.inputRead, rfl⟩
      · exact ⟨.outputWrite, rfl⟩
      · exact ⟨.markerWrite, rfl⟩
      · exact ⟨.requestLoop, rfl⟩
    obtain ⟨c, rfl⟩ := word
    have bound := word_close_bound_of_agreement agreeS
      (SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill) c inv src active here pc chain
    apply pipe_above_twoS inv src bound (noModel_postS inv src saved post)
    simp only [savedFile, ph] at lookup
    exact lookup
  · exact ((fdCallsAt inv src).notBlocked _ _ _ saved.found ph (by rw [saved.number]; decide)).elim

end ProvableZdr.Gate.Proof.Sub.PostForkRows
