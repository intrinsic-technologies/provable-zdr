import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanReset
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsWalkCore

/-! # Carrying the six cleared descriptor words through a measured scan -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude
open CallSetup Census Census.Prov Sub.Kept Sub.Kept.PhaseLoops
open Pid1Entries (intoOk selected_of_row visible_selected hidden_of_carries)
open Pid1Entries.Tail (ctxOf toNat_add_two)

/-- Each of the first `count` descriptor dwords has been set to -1. -/
def Cleared (s : KernelState) (count : Nat) : Prop :=
  ∀ k < count, ∀ j < 4, Control.gateByte s (0x451080 + 4*k+j) = some 255

theorem Cleared.keep {s u count} (old : Cleared s count) (small : count ≤ 6)
    (same : ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a) : Cleared u count := by
  intro k hk j hj
  exact (same _ (fd_pipes (a := 0x451080+4*k) (by omega) (by omega) _ hj)).trans (old k hk j hj)

theorem Cleared.reset (c : WordClose) {h s w i u es g count} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = c.reset)
    (run : Engine.step P s (.run i) = .next u es) (after : Control.MachineControl g u)
    (old : Cleared s count) (small : count < 6) (which : (c.address s).toNat = 0x451080 + 4*count) :
    Cleared u (count+1) := by
  obtain ⟨new,same,_⟩ := c.reset_bytes inv src on pc run after
  intro k hk j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with earlier | rfl
  · exact (same k (by omega) (by omega) j hj).trans (old k earlier j hj)
  · exact which ▸ new j hj

/-- A scan assertion can use both the saved registers and PID 1's private BSS. -/
def At (pcs : List Nat) (fact : ThreadContext → KernelState → Prop) (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ pcs → fact ctx s

/-- A selected instruction entering a scan row reads its own PhaseLoops.source and the
already checked rows at any earlier PhaseLoops.source, including a close caller. -/
def RowStep (pcs : List Nat) (fact : ThreadContext → KernelState → Prop) (a : Nat) : Prop :=
  ∀ {h s w i u es g}, Invariant installed h s w → SourceFacts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → At pcs fact x.before) → At pcs fact s →
    Control.selected s → Engine.step P s (.run i) = .next u es → Control.MachineControl g u →
    s.RIP.toNat = a → u.RIP.toNat ∈ pcs → fact (ctxOf u) u

/-- `landsFromS` verifies incoming CFG edges. Idle steps preserve the four
bytes even when another task runs. A returning syscall resumes outside the row. -/
theorem walk (bss : BssFdStepSrc) (pcs sources : List Nat) (fact : ThreadContext → KernelState → Prop)
    (rows : ∀ a ∈ sources, RowStep pcs fact a)
    (sweep : All.allEntries.all (intoOk sources pcs) = true)
    (calls : successors.all (callBack sources pcs) = true)
    (measured : pcs.all (fun n => ReleasePC.reached n && ReleasePC.cryptoCalls.all (fun r => r.2.2 != n)) = true)
    (returns : (Coverage.syscallRows.map Prod.fst).all (fun n =>
      decide (n+2 < 2^64) && !pcs.contains (n+2)) = true)
    (entry : 0x400000 ∉ pcs)
    (stable : ∀ {ctx s u}, (∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a) →
      fact ctx s → fact ctx u) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    At pcs fact s := by
  have bounds : ∀ n ∈ pcs, ReleasePC.reached n = true ∧ ∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ n := by
    intro n mem
    simpa only [Bool.and_eq_true,List.all_eq_true,bne_iff_ne] using List.all_eq_true.mp measured n mem
  refine (History.historyOfInvariant (A := fun h s => SourceFacts h s → ∀ v, Invariant installed h s v → At pcs fact s) ?_ ?_ inv).1 src w inv
  · intro b s _ loaded _ _ _ ctx vis inside
    have bm := boot_machine (img := Img.image) rfl loaded
    obtain ⟨ref,_,_⟩ := bm.user
    have found : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
    have user : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
    have on : Control.selected s := ⟨ref.selected,by rw [found]; simp [user,Task.Phase.isUser]⟩
    cases Option.some.inj ((Control.activeContext on.1 on.2).symm.trans vis)
    change s.RIP.toNat ∈ pcs at inside
    rw [bm.entry] at inside
    exact (entry inside).elim
  · intro hist e held prior v before step after _ endpoint
    have old := src_prefix after (pre := hist) (e := e) (tail := []) rfl
    have past : ∀ {pre x tail}, hist = pre ++ x :: tail → At pcs fact x.before :=
      fun cut => by
        obtain ⟨v,arch⟩ := inv_at before cut
        exact (prior cut).1 (src_at old cut) v arch
    obtain ⟨s,d,u,es⟩ := e
    intro ctx vis inside
    by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i,rfl,on⟩ := own
      rcases pid1_run_row_or_syscall before on step with row | ⟨t,en,found,ph,_⟩
      · have onU := selected_of_row row on
        cases visible_selected onU vis
        have source := landsFromS sources pcs sweep calls bounds before old on step onU inside
        exact rows _ source before old past (held old v before) on step endpoint.endpoint.refined.machine rfl inside
      · rw [hidden_of_carries found (.inl ph)] at vis
        cases vis
    · obtain ⟨frame,_⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers before old.machine step
        (fun i eq on => own ⟨i,eq,on⟩)
      rcases frame.visible ctx vis with shown | ⟨t,en,v,found,carries,rfl⟩
      · apply stable _ (held old v before ctx shown inside)
        exact bss before old step (fun i eq on _ => own ⟨i,eq,on⟩)
          (fun _ call _ _ _ => not_carries_of_shown shown (Option.get_mem call.present) (.inl (Cleanup.phase_of_pending call)))
      · obtain ⟨pc,rip,regs,_⟩ := Sub.Pid1Stack.measured_of_carries old.machine found carries
        obtain ⟨small,off⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp returns pc.toNat
          (List.mem_map.mpr ⟨_,regs.row,rfl⟩))
        rw [syscallComplete_rip,rip,toNat_add_two,Nat.mod_eq_of_lt (of_decide_eq_true small)] at inside
        simp [inside] at off

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan
