import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WriterKernel

/-! # The input pipe has one writer until its `close`

`WriterInv`: while `Prepare` holds and PID 1 is before the `close` cut, the input pipe of the
active attempt (`pipes[0]`) has a sole writer (`SoleWriter`). It holds at the launch header (no
pipes) and every edge keeps it: instructions, schedules and network events keep the kernel
(`run_kept`, `solo_quiet_kept`, `pending_quiet_kept`), the input `write` keeps it (`WriteKept`),
each `pipe2` adds a fresh pipe with one write end and leaves the old pipes' writers alone
(`PipeAllocSole`), and the `close` reply puts PID 1 past the cut.

At the pending `close` the closed descriptor is then the only writer of the input pipe, and the
reply leaves it with none (`CloseLast`): this is `PrepareLastWriter`. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CryptoBridge CallSetup Census Census.Prov
open Pid1OpenSites.Launch
open ProvableZdr.Gate.Proof.Launch (PrepStage Pipe2Which PendingPipe2 PendingPipeWrite PendingPipeClose
  PipesState HasPrepFrame monAt_starting_invariants)

/-! ## The kernel steps -/

/-- Each `pipe2` reply keeps the sole writer of every pipe but its fresh one, and gives the fresh
pipe a sole writer. -/
def PipeAllocSole : Prop :=
  ∀ {h s w u es answers} (which : Pipe2Which), Invariant installed h s w → MachineInv s →
    PendingPipe2 which.fildes which.retPC s → Engine.step P s (.reply answers) = .next u es →
    ∀ p, (p ≠ s.external.freshPipe → SoleWriter s.external p) → SoleWriter u.external p

/-- The input `write` reply adds no pipe description and keeps the tables and the in-flight set. -/
def WriteKept : Prop :=
  ∀ {h s w u es answers id0 fd0 count}, Invariant installed h s w → MachineInv s →
    PendingPipeWrite id0 fd0 count s → Engine.step P s (.reply answers) = .next u es →
    Kept s.external u.external

/-- Closing the sole writer of a pipe leaves it with none. -/
def CloseLast : Prop :=
  ∀ {h s w u es answers input fd}, Invariant installed h s w → MachineInv s →
    PendingPipeClose input fd s → SoleWriter s.external input →
    Engine.step P s (.reply answers) = .next u es → u.external.pipeHasWriter input = false

/-! ## The invariant -/

/-- The input pipe of the active attempt has a sole writer, before the `close` cut. -/
def WriterInv (h : List Edge) (s : KernelState) : Prop :=
  Prepare h s → closeCut.Before h s →
    ∀ j q p, AtPhase h j q → q.pipes[0]? = some p → SoleWriter s.external p

theorem push_first {a : Array PipeId} {x p : PipeId} (first : (a.push x)[0]? = some p) :
    a[0]? = some p ∨ p = x := by
  rw [Array.getElem?_push] at first
  split at first
  · exact .inr (Option.some.inj first).symm
  · exact .inl first

/-- One edge keeps `WriterInv`. -/
theorem writer_step (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (starting : LaunchStarting) (fresh : PrepareHeaderFresh) (alloc : PipeAllocSole)
    (write : WriteKept) {h s w d u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es) (old : WriterInv h s) :
    WriterInv (h ++ [⟨s, d, u, es⟩]) u := by
  intro prep before
  have mi : MachineInv s := (source inv).machine
  have mi' : MachineInv u := (source inv').machine
  have machine : ∀ {h s w}, Invariant installed h s w → MachineInv s := fun inv => (source inv).machine
  have prepInv : ∀ {h s w}, Invariant installed h s w → Proof.Launch.PrepInv h s :=
    fun inv => Pid1Prov.prepInv_of_source inv (source inv)
  cases hdr : (enterSite u).isSome
  case true =>
    rintro j q p ⟨keys, ph, hq⟩ first
    obtain ⟨-, act, -⟩ := monAt_starting_invariants inv'.endpoint.monitor ph
    obtain ⟨empty, -⟩ := fresh inv' (selected_of_enterSite hdr) (header_rip hdr prep) ⟨act, hq⟩
    rw [empty] at first; simp at first
  case false =>
    have prep0 : Prepare h s := by
      unfold Prepare at prep ⊢
      rwa [headerAt_snoc hdr] at prep
    have walkT := (good_all machine prepInv starting inv prep0).2
    have walkU := (good_all machine prepInv starting inv' prep).2
    have before0 : closeCut.Before h s := by
      apply Classical.byContradiction
      intro nb
      rcases PrepCut.before_back closeCut_tables inv (source inv) step before with b0 | ⟨sel, mem⟩
      · exact nb b0
      · exact Walk.not_entry walkU sel hdr mem
    have old := old prep0 before0
    have keep : (monAt installed (h ++ [⟨s, d, u, es⟩])).session = (monAt installed h).session →
        (monAt installed (h ++ [⟨s, d, u, es⟩])).attempts = (monAt installed h).attempts →
        Kept s.external u.external →
        ∀ j q p, AtPhase (h ++ [⟨s, d, u, es⟩]) j q → q.pipes[0]? = some p → SoleWriter u.external p := by
      rintro sess att kept j q p ⟨keys, ph, hq⟩ first
      rw [sess] at ph; rw [att] at hq
      exact (old j q p ⟨keys, ph, hq⟩ first).of_kept kept
    have silent : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests →
        (Edge.mk s d u es).call = none → Kept s.external u.external →
        ∀ j q p, AtPhase (h ++ [⟨s, d, u, es⟩]) j q → q.pipes[0]? = some p → SoleWriter u.external p := by
      intro nsm nc kept
      have f := Proof.Launch.monAt_silent_fields inv' nc nsm
      exact keep f.1 f.2 kept
    have pendingSilent : ∀ (c : KernelData.PendingSyscall s.external pid1),
        VM.NoExternalZombie s.external → (¬ ∃ answers, d = .reply answers) →
        ∀ j q p, AtPhase (h ++ [⟨s, d, u, es⟩]) j q → q.pipes[0]? = some p → SoleWriter u.external p := by
      intro c zombies rep
      have htask : s.external.task? pid1 = some c.task := Option.get_mem c.present
      obtain ⟨qv, nc, -⟩ := Proof.Launch.pending_nonreply_silent_prep mi c.selected htask
        (Cleanup.phase_of_pending c) zombies (fun a eq => rep ⟨a, eq⟩) step
      exact silent qv.nsm nc (pending_quiet_kept mi c.selected htask (Cleanup.phase_of_pending c)
        zombies (fun a eq => rep ⟨a, eq⟩) step)
    rcases walk_kinds walkT with solo | ⟨which, hf, pend⟩ | ⟨id0, fd0, count, -, ps, pend⟩ |
      ⟨id0, fd0, hf, ps, pend⟩
    · -- PID 1 alone in user mode
      by_cases run : ∃ i, d = .run i
      · obtain ⟨i, rfl⟩ := run
        have eq := (Proof.Launch.pid1_run_noEmission (h := h) mi solo.current step).2.2.2.2
        exact keep (by rw [eq]) (by rw [eq]) (run_kept mi solo step)
      · have nonrun : ∀ i, d ≠ .run i := fun i eq => run ⟨i, eq⟩
        obtain ⟨qv, nc, -⟩ := Proof.Launch.nonrun_solo_silent_prep mi solo nonrun step
        exact silent qv.nsm nc (solo_quiet_kept mi solo nonrun step)
    · -- pipe2
      obtain ⟨p0, -⟩ := pend.call
      by_cases rep : ∃ answers, d = .reply answers
      · obtain ⟨answers, rfl⟩ := rep
        obtain ⟨-, -, -, -, -, -, -, -, keys0, j0, q0, ph0, hq0, room0, -, -⟩ :=
          Proof.Launch.pipe2_reply_step inv mi inv' mi' which.fildes_cases pend step
        obtain ⟨c, n, seen, who, nr, flag, res, peer, log, -, kind⟩ :=
          prepare_pipe_frame inv mi mi' which pend step
        obtain ⟨-, act, -⟩ := monAt_starting_invariants inv.endpoint.monitor ph0
        let e : Edge := ⟨s, .reply answers, u, es⟩
        have cs : CallStep h e c j0 q0 := ⟨seen, who, act, hq0⟩
        have snt : Silent h e c j0 q0 := ⟨cs, by rw [peer.events]; rfl, log⟩
        have sole := alloc which inv mi pend step
        have ofOld : ∀ p, q0.pipes[0]? = some p → SoleWriter u.external p :=
          fun p first => sole p (fun _ => old j0 q0 p ⟨keys0, ph0, hq0⟩ first)
        rcases kind with fail | ⟨zero, made, -⟩
        · have row := pipe2_failed_outcome snt nr res ph0 room0 flag fail
          rintro j q p ⟨keys, ph, hq⟩ first
          have ph' := ph
          rw [row.session_kept, ph0] at ph'
          have hj : j = j0 := by cases ph'; rfl
          subst hj
          cases attempt_modify row.attempts hq0 hq
          exact ofOld p first
        · have row := pipe2_created_outcome snt nr res ph0 room0 flag (by omega) made
          rintro j q p ⟨keys, ph, hq⟩ first
          have ph' := ph
          rw [row.session_kept, ph0] at ph'
          have hj : j = j0 := by cases ph'; rfl
          subst hj
          cases attempt_modify row.attempts hq0 hq
          rcases push_first first with first | rfl
          · exact ofOld p first
          · exact sole _ (fun ne => (ne rfl).elim)
      · exact pendingSilent p0 pend.zombies rep
    · -- the input write
      obtain ⟨c0, -⟩ := pend.call
      by_cases rep : ∃ answers, d = .reply answers
      · obtain ⟨answers, rfl⟩ := rep
        obtain ⟨c, seen, who, nr, arg, _, ⟨n, result, kind⟩, peers, log, -⟩ :=
          prepare_write_frame inv mi pend step
        let e : Edge := ⟨s, .reply answers, u, es⟩
        obtain ⟨keys0, j0, q0, ph0, hq0, _, _, full⟩ := ps
        obtain ⟨_, act, q1, found, child, _, time, _⟩ := monAt_starting_invariants inv.endpoint.monitor ph0
        cases Option.some.inj (found.symm.trans hq0)
        have cs : CallStep h e c j0 q0 := ⟨seen, who, act, found⟩
        have snt : Silent h e c j0 q0 := ⟨cs, by rw [peers.events]; rfl, log⟩
        obtain ⟨g, slot, target, writable⟩ := pend.pipe0.wrExist
        have atFile : e.callFile c = some g := by
          change descriptorFile? s c.tid _ = _
          rw [who, arg]
          have fdEq : ((BitVec.ofNat 64 fd0).setWidth 32).toNat = fd0 := by
            have := pend.pipe0.fd0Lt
            simp [BitVec.toNat_ofNat]
            omega
          rw [fdEq]; exact slot
        have args : InputEnd e c q0 id0 g := ⟨atFile, target, (full rfl).2, writable, time, child⟩
        have kept := write inv mi pend step
        have same : ∀ {f : Attempt → Attempt}, Pid1OpenSites.Launch.Outcome h e j0 f none false →
            (∀ x, (f x).pipes = x.pipes) →
            ∀ j q p, AtPhase (h ++ [e]) j q → q.pipes[0]? = some p → SoleWriter u.external p := by
          intro f row pipes j q p ⟨keys, ph, hq⟩ first
          have ph' := ph
          rw [row.session_kept, ph0] at ph'
          have hj : j = j0 := by cases ph'; rfl
          subst hj
          cases attempt_modify row.attempts found hq
          rw [pipes] at first
          exact (old j q0 p ⟨keys0, ph0, found⟩ first).of_kept kept
        rcases kind with fail | written
        · exact same (input_failed_outcome snt (.inl nr) result args (.inl fail)) (fun _ => rfl)
        · exact same (input_written_outcome snt nr result args (.inl written)) (fun _ => rfl)
      · exact pendingSilent c0 pend.zombies rep
    · -- the input close: its reply is past the cut
      obtain ⟨c0, -⟩ := pend.call
      by_cases rep : ∃ answers, d = .reply answers
      · obtain ⟨answers, rfl⟩ := rep
        obtain ⟨keys0, j0, q0, ph0, hq0, _, _, full⟩ := ps
        obtain ⟨soloU, ripU, -, rspU, slotU, sc, -⟩ :=
          Proof.Launch.pipe_close_reply_step inv mi inv' ph0 hq0 (full rfl).2 pend step
        exact ((replied_close (hf.of_keep sc) soloU ripU rspU slotU).not_before closeCut_tables
          before).elim
      · exact pendingSilent c0 pend.zombies rep

/-- `WriterInv` at every reached state. -/
theorem writer_all (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (starting : LaunchStarting) (fresh : PrepareHeaderFresh) (alloc : PipeAllocSole)
    (write : WriteKept) {h s w} (inv : Invariant installed h s w) : WriterInv h s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    intro prep
    exfalso
    have rip := (GateContract.bootEntry ok loaded).1
    unfold Prepare headerAt at prep
    split at prep
    · have g := Option.some.inj prep
      rw [rip] at g; cases g
    · simp at prep
  | @snoc pre t d u es _ step ih =>
    let e : Edge := ⟨t, d, u, es⟩
    obtain ⟨v, archive⟩ := inv.prefix pre.length e (by simp [e])
    have old : Invariant installed pre t v := by simpa using archive
    exact writer_step source starting fresh alloc write old inv step (ih old)

/-- **`PrepareLastWriter`** from the three kernel steps. -/
theorem prepareLastWriter_of (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (starting : LaunchStarting) (fresh : PrepareHeaderFresh) (alloc : PipeAllocSole)
    (write : WriteKept) (close : CloseLast) : PrepareLastWriter := by
  intro h s w input fd answers u es inv mi prep pend step
  obtain ⟨-, walk⟩ := good_all (fun inv => (source inv).machine)
    (fun inv => Pid1Prov.prepInv_of_source inv (source inv)) starting inv prep
  obtain ⟨c, hp, num, a1, -⟩ := pend.call
  have ns := not_solo_of_pending c
  rcases walk_kinds walk with solo | ⟨_, _, pend'⟩ | ⟨_, _, _, _, _, pend'⟩ | ⟨id0, fd0, hf, ps, pend'⟩
  · exact (ns solo).elim
  · obtain ⟨c', hp', num', -⟩ := pend'.call
    cases Option.some.inj (hp.symm.trans hp')
    rw [num] at num'; exact absurd num' (by decide)
  · obtain ⟨c', hp', num', -⟩ := pend'.call
    cases Option.some.inj (hp.symm.trans hp')
    rw [num] at num'; exact absurd num' (by decide)
  · obtain ⟨c', hp', -, a1', -⟩ := pend'.call
    cases Option.some.inj (hp.symm.trans hp')
    have fdEq : fd = fd0 := by
      have e := congrArg BitVec.toNat (a1.symm.trans a1')
      have l1 := pend.fd0Lt
      have l2 := pend'.fd0Lt
      simp [BitVec.toNat_ofNat] at e
      omega
    subst fdEq
    have same : input = id0 := by
      obtain ⟨f1, at1, t1, -⟩ := pend.wrExist
      obtain ⟨f2, at2, t2, -⟩ := pend'.wrExist
      cases Option.some.inj (at1.symm.trans at2)
      rw [t1] at t2
      cases t2; rfl
    subst same
    have before : closeCut.Before h s := before_of_frame hf ns (.inl (by decide))
    obtain ⟨keys, j, q, ph, hq, _, _, full⟩ := ps
    have sole := writer_all source starting fresh alloc write inv prep before j q input
      ⟨keys, ph, hq⟩ (full rfl).2
    exact close inv mi pend sole step

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
