import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtTail
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtCreate
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FailWrite
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.MainStack
import ProvableZdr.Gate.Proof.ReceiveWeightsOrigin

/-! # The model file at the record point: the WEIGHTS arm and the assembly

The WEIGHTS arm jumps into the record scrub at `0x400e2a`. At a WEIGHTS-site state whose monitor
is in a WEIGHTS phase, PID 1's visible context is in the record scrub, or in the tail of the site
with the model file ready at the offset of the next chunk (`WTail`):

* the monitor enters a WEIGHTS phase only at the result of PID 1's chunk `write` or final
  `close`, where PID 1 is at the wrapper's RET `0x400170` with the file ready (`pending_edge`);
* an instruction of the tail keeps the file and lands in the tail, the scrub, or on a site marker
  (`tail_step`); an instruction of the scrub lands in the scrub or on the record point
  (`scrub_next`);
* other edges leave PID 1's visible context and the file alone (`idle_visible`);
* the site's entry `0x400da8` is not in a WEIGHTS phase (`marker_phase`).

That PID 1 at `0x400e2a` is in the WEIGHTS site is the premise `WeightsArmSite`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census

/-- Supplied by the WEIGHTS control (open). A selected PID 1 at the WEIGHTS arm's jump `0x400e2a` is in
the WEIGHTS site: the main path `0x400da8 .. 0x400e2a` is entered only at the marker or by the
RET of the call at `0x400dbe`, and the site is left only at `0x40114b`, `0x400b5d` or
`0x400e30`. -/
def WeightsArmSite : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400e2a →
    siteAt h s = .weights

/-- `WeightsArmSite` at a state with source facts. -/
def WeightsArmSiteSrc : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x400e2a → siteAt h s = .weights

/-- `Receive.WeightsEntryBelow n` read only at states with source facts. -/
def WeightsEntryBelowSrc (n : Nat) : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → h.length < n → Control.selected s →
    s.RIP = 0x400da8 → outstandingChild h = none ∧ WeightsEntryAt h s

/-- `Receive.weightsSiteFacts` at a state with source facts, from the WEIGHTS entry below the
level at states with source facts. -/
def WeightsSiteFactsSrc : Prop :=
  ∀ {n : Nat}, WeightsEntryBelowSrc n →
    ∀ {h s w}, Invariant installed h s w → SourceFacts h s → h.length < n →
      siteAt h s = .weights → Receive.WeightsSiteFacts h s

/-- A selected PID 1 on the record point, the ready marker or the FAIL header enters a site. -/
theorem exit_marker {u : KernelState} (sel : Control.selected u)
    (pc : u.RIP.toNat ∈ [0x400b5d, 0x400e30, 0x40114b]) : enterSite u ≠ none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  unfold enterSite
  rcases pc with a | a | a
  · have hn : u.RIP.toNat = ReleasePC.readFrame := by rw [a]
    simp [sel.1, sel.2, hn, ReleasePC.failHeaders, ReleasePC.readFrame]
  · have hn : u.RIP.toNat = ReleasePC.ready := by rw [a]
    simp [sel.1, sel.2, hn, ReleasePC.failHeaders, ReleasePC.ready]
  · simp [sel.1, sel.2, a, ReleasePC.failHeaders]

/-- The tail claim: in the WEIGHTS site and a WEIGHTS phase, PID 1's visible context is in the
record scrub, or in the tail with the model file ready at the next chunk's offset. -/
def WTail (h : List Edge) (s : KernelState) : Prop :=
  siteAt h s = .weights → ∀ kw keys j, (monAt installed h).session.phase = .weights kw keys j →
    ∀ ctx, Control.scrubContext s = some ctx →
      ctx.RIP.toNat ∈ scrubPCs ∨
        (ctx.RIP.toNat ∈ tailPCs ∧ Receive.ModelFileReady s (j * chunkSize 0))

/-- The tail claim at every reached state with source facts shorter than `n`. -/
theorem weights_walk (keeps : WeightsTailKeepsSrc) (arrival : WeightsArrivalSrc)
    (sites : WeightsSiteFactsSrc) {n : Nat} (entry : WeightsEntryBelowSrc n)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (lt : h.length < n) :
    WTail h s := by
  refine srcAlong (A := fun h s => h.length < n → WTail h s) ?_ ?_ inv src lt
  · intro b s _ loaded _ site
    have ip := (boot_machine (img := Img.image) rfl loaded).entry
    have no : enterSite s = none := by
      unfold enterSite
      rw [ip]
      split <;> rfl
    simp [siteAt, no] at site
  · intro h s w d u es v invS srcS invU srcU step ih small site kw keys j phase ctx vis
    have lt : h.length < n := by
      simp only [List.length_append, List.length_cons, List.length_nil] at small
      omega
    have mi := srcS.machine
    rw [siteAt_snoc] at site
    cases mark : enterSite u with
    | some x =>
      rw [mark] at site
      change x = .weights at site
      subst site
      obtain ⟨gu, pc⟩ := Receive.weights_marker_pc mark
      exact absurd phase (marker_phase_at (arrival invU srcU gu pc) kw keys j)
    | none =>
      rw [mark] at site
      change siteAt h s = .weights at site
      have exitOk {u' : KernelState} (eq : u' = u) (selU : Control.selected u')
          (mem : u'.RIP.toNat ∈ [0x400b5d, 0x400e30, 0x40114b]) : False := by
        subst eq
        exact exit_marker selU mem mark
      have F := sites entry invS srcS lt site
      have ihS := ih invS srcS (Nat.le_refl _) lt site
      by_cases own : ∃ i, d = .run i ∧ Control.selected s
      · obtain ⟨i, rfl, active⟩ := own
        have sess := (Launch.monAt_silent_fields invU (run_noCall s i u es)
          (Receive.pid1_run_silent mi active.1 step).2).1
        rw [sess] at phase
        rcases Census.pid1_run_row_or_syscall invS active step with
          row | ⟨task, entry', found, phase', _⟩
        · have selU := selected_of_row row active
          cases visible_selected selU vis
          rcases ihS kw keys j phase _ (selected_visible active) with sc | ⟨inside, ready⟩
          · rcases scrub_next invS active step sc with sc' | rec
            · exact .inl sc'
            · exact (exitOk rfl selU (by rw [rec]; decide)).elim
          · have notWriting : ¬ Receive.WeightsWriting h := by
              rintro ⟨kw', keys', j', writing⟩
              rw [phase] at writing
              cases writing
            obtain ⟨stores, fd, next⟩ :=
              tail_step keeps invS srcS active site F notWriting step inside
            rcases next with t | sc | ex
            · exact .inr ⟨t, ready_stores stores fd ready⟩
            · exact .inl sc
            · exact (exitOk rfl selU (List.mem_cons_of_mem _ ex)).elim
        · rw [hidden_of_carries found (.inl phase')] at vis
          cases vis
      · have notOwn : ∀ i, d = .run i → ¬ Control.selected s := fun i eq sel => own ⟨i, eq, sel⟩
        rcases F.kind with solo | pend
        · obtain ⟨nonPid1, _⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers invS mi step notOwn
          rcases nonPid1.visible ctx vis with seen | ⟨task, entry', value, found, carries, rfl⟩
          · have idle := idle_visible invS mi F.noChild step notOwn seen
            rw [idle.session] at phase
            rcases ihS kw keys j phase ctx seen with sc | ⟨inside, ready⟩
            · exact .inl sc
            · exact .inr ⟨inside, idle.files _ ready⟩
          · exact (Sub.Pid1Stack.noCarries_of_selected (Receive.selected_of_solo solo) found
              carries).elim
        · obtain ⟨selU, uRIP, ready⟩ :=
            pending_edge invS invU mi srcU.machine step site pend phase
          cases visible_selected selU vis
          exact .inr ⟨by change u.RIP.toNat ∈ tailPCs; rw [uRIP]; decide, ready⟩

/-- The weights entry below a level, from the record claim below it. -/
theorem entry_below (arrival : WeightsArrivalSrc) {n : Nat} (rec : RecBelow n) :
    WeightsEntryBelowSrc n := by
  intro h s w inv src lt sel pc
  have arr := arrival inv src sel pc
  refine ⟨marker_noChild_at inv arr, ?_⟩
  exact weightsEntryAt inv sel arr
    (fun {h0 s0 w0 kw keys j} since phase0 => by
      have short : h0.length < n := by
        obtain ⟨rest, eq, _⟩ := since.tail
        have := congrArg List.length eq
        simp only [List.length_append] at this
        omega
      exact rec.since since inv src short kw keys j phase0)
    (main_rsp_src inv src sel (by rw [pc]; exact ⟨by decide, by decide, by decide⟩))

/-- The WEIGHTS arm at its jump into the record scrub. -/
theorem weights_arm (keeps : WeightsTailKeepsSrc) (armSite : WeightsArmSiteSrc)
    (arrival : WeightsArrivalSrc) (sites : WeightsSiteFactsSrc) :
    ∀ n, RecBelow n → ArmBelow 0x400e2a n := by
  intro n rec h s w inv src lt sel pc
  have entry : WeightsEntryBelowSrc n := entry_below arrival rec
  have site := armSite inv src sel pc
  have F := sites entry inv src lt site
  refine .inr ⟨F.noChild, .inr fun kw keys j phase => ?_⟩
  rcases weights_walk keeps arrival sites entry inv src lt site kw keys j phase _
      (selected_visible sel) with sc | ⟨_, ready⟩
  · change s.RIP.toNat ∈ scrubPCs at sc
    rw [pc] at sc
    exact absurd sc (by decide)
  · exact ready

/-- `WeightsFileAtRecordSrc` from its inputs, each read only at states with source facts. -/
theorem weightsFileAtRecordSrc_of_inputs (arms : SendArmsStateSrc) (wipe : ScrubKeepsSrc)
    (keeps : WeightsTailKeepsSrc) (armSite : WeightsArmSiteSrc) (arrival : WeightsArrivalSrc)
    (sites : WeightsSiteFactsSrc) (spaces : CreateSpacesAllocatedSrc)
    (failArrival : FailArrivalSrc) (failNoChild : FailNoChildSrc) (request : RequestFailStateSrc)
    (history : PendingWriteHistorySrc) : WeightsFileAtRecordSrc :=
  weightsFileAtRecordSrc_of_arms arms wipe
    (weights_arm keeps armSite arrival sites)
    (load_arm (createOpenFrame (createResultFile spaces)))
    (fail_arm failArrival failNoChild request (failWriteFrame history))

/-- `WeightsFileAtRecord` from the global premises, through the source-local statement. -/
theorem weightsFileAtRecord (p : MainStackPremises) (extra : ExtraHeld)
    (arms : SendArmsState) (wipe : ScrubKeeps) (keeps : WeightsTailKeeps)
    (armSite : WeightsArmSite) (arrival : WeightsArrival)
    (machineStep : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    (auth : Crypto.AtCall Crypto.openOp) (spaces : CreateSpacesAllocated)
    (failArrival : FailArrival) (failNoChild : FailNoChild) (request : RequestFailState)
    (history : PendingWriteHistory) : WeightsFileAtRecord := by
  have sites : WeightsSiteFactsSrc := fun {n} entry {_ _ _} inv _ lt site =>
    Receive.weightsSiteFacts machineStep p.liveFrames p.retAligned p.machine auth
      (n := n) (fun inv' lt' sel' pc' =>
        entry inv' (sourceFacts_of_held p.machine extra inv') lt' sel' pc') inv lt site
  have file : WeightsFileAtRecordSrc :=
    weightsFileAtRecordSrc_of_inputs (fun inv _ sel pc => arms inv sel pc)
    (fun inv _ sel pc step => wipe inv sel pc step)
    (fun inv _ sel site pc step => keeps inv sel site pc step)
    (fun inv _ sel pc => armSite inv sel pc) (fun inv _ sel pc => arrival inv sel pc) sites
    (fun inv invU _ step creating call pid nr c1 c2 c3 =>
      spaces inv invU step creating call pid nr c1 c2 c3)
    (fun inv _ sel step pc site => failArrival inv sel step pc site)
    (fun inv _ sel step pc site => failNoChild inv sel step pc site)
    (fun inv _ sel pc => request inv sel pc)
    (fun inv src pend step call pid nr => history inv src.machine pend step call pid nr)
  intro h s w kw keys j inv sel pc phase
  exact file inv (sourceFacts_of_held p.machine extra inv) sel pc phase

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
