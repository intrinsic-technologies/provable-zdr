import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepCutTables
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PreClockCalls
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareSource

/-! # Room for each pipe and the open input, by counting cuts

While `Prepare` holds, the active attempt has at most as many pipes as the `pipe2` cuts PID 1 is
past, and its input is closed only once PID 1 is past the `close` cut (`Count`). The bound holds
at the launch header (`PrepareHeaderFresh`) and every edge keeps it: a cut PID 1 is past stays
passed (`PrepCut.before_back`, the `gate_main` arms being outside the walk), the edges that change
the attempt are the three replies, and each reply puts PID 1 past its own cut.

At a pending `pipe2` PID 1 is before its own cut and the later ones, so the attempt has room
(`prepareRoom_of`). At the pending `close` it is before the `close` cut, so the input is open
(`prepareInputOpen_of`). -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CryptoBridge CallSetup Census Census.Prov
open Pid1OpenSites.Launch
open ProvableZdr.Gate.Proof.Launch (PrepStage Pipe2Which PendingPipe2 PendingPipeWrite PendingPipeClose
  PipesState HasPrepFrame monAt_starting_invariants rbxEntryPCs SlotWord)

/-! ## Program counters outside the `gate_main` arms -/

theorem rip_not_entry {r : BitVec 64} {L : List (BitVec 64)} (m : r ∈ L)
    (hL : L.all (fun x => !rbxEntryPCs.contains x.toNat) = true) : r.toNat ∉ rbxEntryPCs := by
  intro e
  have := List.all_eq_true.mp hL r m
  simp [e] at this

theorem nat_not_entry {r : Nat} {L : List Nat} (m : r ∈ L)
    (hL : L.all (fun x => !rbxEntryPCs.contains x) = true) : r ∉ rbxEntryPCs := by
  intro e
  have := List.all_eq_true.mp hL r m
  simp [e] at this

theorem not_selected_of_pending {s : KernelState} (c : KernelData.PendingSyscall s.external pid1)
    (sel : Control.selected s) : False := by
  have ht : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have hsel := sel.2
  rw [ht] at hsel
  simp [Cleanup.phase_of_pending c, Task.Phase.isUser] at hsel

theorem not_solo_of_pending {s : KernelState} (c : KernelData.PendingSyscall s.external pid1) :
    ¬ Solo pid1 s := fun solo =>
  not_selected_of_pending c (Proof.Launch.selected_of_solo_prep solo)

set_option maxRecDepth 8192 in
/-- No selected state of `PrepStage` is at an arm of `gate_main`. -/
theorem PrepStage.not_entry {h s} (st : PrepStage h s) (sel : Control.selected s) :
    s.RIP.toNat ∉ rbxEntryPCs := by
  cases st with
  | pipes p =>
    cases p with
    | prePipe1 _ _ inP _ _ _ _ _ _ _ => exact rip_not_entry inP (by decide)
    | inMemset1 _ _ ms _ _ _ _ _ => cases ms <;> simp_all [Proof.Launch.rbxEntryPCs]
    | inPipe2Pre _ _ _ pre _ _ => exact rip_not_entry pre.pc (by decide)
    | inPipe2Pending _ _ pend _ =>
      obtain ⟨c, -⟩ := pend.call
      exact (not_selected_of_pending c sel).elim
    | inPipe2Ret _ _ _ rip _ _ _ _ _ => rw [rip]; decide
    | postPipe which _ _ _ _ _ body =>
      cases which
      · exact rip_not_entry body.1 (by decide)
      · exact rip_not_entry body.1 (by decide)
      · exact rip_not_entry body.1 (by decide)
    | inMemset2 _ _ ms _ _ _ _ _ => cases ms <;> simp_all [Proof.Launch.rbxEntryPCs]
  | format f =>
    cases f with
    | f1 s1 => exact rip_not_entry s1.inPCs (by decide +kernel)
    | f2 s2 => exact rip_not_entry s2.inPCs (by decide +kernel)
  | writeSetup ws => exact rip_not_entry ws.inPCs (by decide +kernel)
  | inWritePre _ _ ex =>
    obtain ⟨_, _, _, _, _, _, _, wp, _⟩ := ex
    exact rip_not_entry wp.pc (by decide)
  | inWritePending _ ex =>
    obtain ⟨_, _, _, _, pend⟩ := ex
    obtain ⟨c, -⟩ := pend.call
    exact (not_selected_of_pending c sel).elim
  | inWriteRet _ _ _ rip _ _ _ _ _ _ => rw [rip]; decide
  | postWrite _ pw => exact rip_not_entry pw.inPCs (by decide +kernel)
  | wipeClose _ wc => exact rip_not_entry wc.inPCs (by decide +kernel)
  | inClosePre _ _ ex =>
    obtain ⟨_, _, _, _, _, cp, _⟩ := ex
    exact rip_not_entry cp.pc (by decide)
  | inClosePending _ ex =>
    obtain ⟨_, _, _, pend⟩ := ex
    obtain ⟨c, -⟩ := pend.call
    exact (not_selected_of_pending c sel).elim
  | inCloseRet _ _ rip _ _ _ => rw [rip]; decide
  | toClock tc => exact rip_not_entry tc.inPCs (by decide +kernel)

/-- Off the launch header, no selected state of the walk is at an arm of `gate_main`. -/
theorem Walk.not_entry {h s} (walk : Walk h s) (sel : Control.selected s)
    (hdr : (enterSite s).isSome = false) : s.RIP.toNat ∉ rbxEntryPCs := by
  cases walk with
  | pre _ _ _ pc _ =>
    by_cases e : s.RIP = 0x400eb5
    · rw [enterSite_selected sel (.inr (.inr e))] at hdr; cases hdr
    · exact rip_not_entry (L := launchPrePCs.filter (· != 0x400eb5))
        (List.mem_filter.mpr ⟨pc, by simpa using e⟩) (by decide)
  | body _ body => exact nat_not_entry body.inPCs (by decide)
  | prep st => exact PrepStage.not_entry st sel
  | panic _ pc => exact rip_not_entry pc (by decide)

/-- Where PID 1 is in the walk, with the frame of each pending PendingPipe2.call. -/
theorem walk_kinds {h s} (walk : Walk h s) :
    Solo pid1 s ∨
      (∃ which : Pipe2Which, HasPrepFrame h which.retPC ∧ PendingPipe2 which.fildes which.retPC s) ∨
      (∃ id0 fd0 count, HasPrepFrame h 0x40337e ∧ PipesState h 3 id0 ∧
        PendingPipeWrite id0 fd0 count s) ∨
      (∃ id0 fd0, HasPrepFrame h 0x40340e ∧ PipesState h 3 id0 ∧ PendingPipeClose id0 fd0 s) := by
  cases walk with
  | pre solo | panic solo => exact .inl solo
  | body _ body => exact .inl body.solo
  | prep st =>
    cases st with
    | pipes p =>
      cases p with
      | inPipe2Pending which hf pend _ => exact .inr (.inl ⟨which, hf, pend⟩)
      | prePipe1 solo | inMemset1 solo | inPipe2Pre _ solo | inPipe2Ret _ solo
      | postPipe _ solo | inMemset2 solo => exact .inl solo
    | format p => cases p with
      | f1 x => exact .inl x.solo
      | f2 x => exact .inl x.solo
    | inWritePending hf data =>
      obtain ⟨id, fd, count, pipes, pend⟩ := data
      exact .inr (.inr (.inl ⟨id, fd, count, hf, pipes, pend⟩))
    | inClosePending hf data =>
      obtain ⟨id, fd, pipes, pend⟩ := data
      exact .inr (.inr (.inr ⟨id, fd, hf, pipes, pend⟩))
    | writeSetup p | postWrite _ p | wipeClose _ p | toClock p => exact .inl p.solo
    | inWritePre solo | inWriteRet _ solo | inClosePre solo | inCloseRet solo => exact .inl solo

/-! ## Being before a cut -/

/-- A frame of the cut's PendingPipe2.call, or of an earlier PendingPipe2.call, with PID 1 inside a pending PendingPipe2.call. -/
theorem before_of_frame {c : PrepCut} {h s} {ret : BitVec 64} (hf : HasPrepFrame h ret)
    (ns : ¬ Solo pid1 s) (hr : ret.toNat = c.ret ∨ ret.toNat ∈ c.conts) : c.Before h s := by
  obtain ⟨f, tail, cs, cont, -⟩ := hf
  have mem : f ∈ callStack h := by rw [cs]; simp
  rcases hr with e | e
  · exact .inr (.inr ⟨⟨f, mem, by rw [cont, e]⟩, fun r => ns r.solo⟩)
  · exact .inl ⟨f, mem, by rw [cont]; exact e⟩

/-- Once PID 1 has the reply of the cut's PendingPipe2.call, it is past the cut. -/
theorem PrepCut.Replied.not_before {c : PrepCut} (tab : c.Tables) {h s} (r : c.Replied h s) :
    ¬ c.Before h s := by
  obtain ⟨f, tail, cs, cont, clean⟩ := r.frame
  intro b
  rcases b with ⟨g, mem, gc⟩ | ⟨pc, at_, mem⟩ | ⟨-, nr⟩
  · rw [cs] at mem
    have gc' := List.mem_filter.mp gc
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [cont, BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab.small] at gc'
      simp at gc'
    · exact clean g mem gc'.1
  · have := parentAt_selected_eq (Proof.Launch.selected_of_solo_prep r.solo) at_
    subst this
    rw [r.rip] at mem
    simp only [PrepCut.pcs, List.mem_append, List.mem_filter] at mem
    rcases tab.wrap with w | w | w <;> rw [w] at mem <;>
      rcases mem with (m | m) | ⟨m, -⟩ <;> exact absurd m (by decide)
  · exact nr r

/-! ## The count -/

open Classical in
/-- One if PID 1 is past the cut. -/
noncomputable def cutPast (c : PrepCut) (h : List Edge) (s : KernelState) : Nat :=
  if c.Before h s then 0 else 1

/-- The number of `pipe2` cuts PID 1 is past. -/
noncomputable def pastPipes (h : List Edge) (s : KernelState) : Nat :=
  cutPast (pipeCut .first) h s + cutPast (pipeCut .second) h s + cutPast (pipeCut .third) h s

/-- The attempt `q` of the starting phase at `j`. -/
def AtPhase (h : List Edge) (j : Nat) (q : Attempt) : Prop :=
  ∃ keys, (monAt installed h).session.phase = .starting keys j ∧ (monAt installed h).attempts[j]? = some q

/-- The bound on the attempt. -/
def Bound (h : List Edge) (s : KernelState) (q : Attempt) : Prop :=
  q.pipes.size ≤ pastPipes h s ∧ (q.inputClosed = true → ¬ closeCut.Before h s)

/-- The invariant of the induction. -/
def Count (h : List Edge) (s : KernelState) : Prop :=
  Prepare h s → ∀ j q, AtPhase h j q → Bound h s q

theorem cutPast_le {c h s h' u} (stay : ¬ c.Before h s → ¬ c.Before h' u) :
    cutPast c h s ≤ cutPast c h' u := by
  unfold cutPast
  by_cases b : c.Before h s <;> by_cases b' : c.Before h' u <;> simp [b, b']
  exact stay b b'

theorem cutPast_succ {c h s h' u} (b : c.Before h s) (nb : ¬ c.Before h' u) :
    cutPast c h s + 1 ≤ cutPast c h' u := by
  unfold cutPast; simp [b, nb]

theorem cutPast_zero {c h s} (b : c.Before h s) : cutPast c h s = 0 := by
  unfold cutPast; simp [b]

theorem cutPast_one {c h s} : cutPast c h s ≤ 1 := by
  unfold cutPast; split <;> omega

theorem pastPipes_le {h s h' u} (stay : ∀ which, ¬ (pipeCut which).Before h s → ¬ (pipeCut which).Before h' u) :
    pastPipes h s ≤ pastPipes h' u := by
  have := cutPast_le (stay .first)
  have := cutPast_le (stay .second)
  have := cutPast_le (stay .third)
  unfold pastPipes; omega

theorem pastPipes_succ {h s h' u} (which : Pipe2Which)
    (stay : ∀ which, ¬ (pipeCut which).Before h s → ¬ (pipeCut which).Before h' u)
    (b : (pipeCut which).Before h s) (nb : ¬ (pipeCut which).Before h' u) :
    pastPipes h s + 1 ≤ pastPipes h' u := by
  have := cutPast_le (stay .first)
  have := cutPast_le (stay .second)
  have := cutPast_le (stay .third)
  have := cutPast_succ b nb
  unfold pastPipes; cases which <;> omega

/-- The monitor's starting phase and attempts are kept. -/
theorem bound_keep {h s h' u} (old : ∀ j q, AtPhase h j q → Bound h s q)
    (mono : pastPipes h s ≤ pastPipes h' u) (cst : ¬ closeCut.Before h s → ¬ closeCut.Before h' u)
    (sess : (monAt installed h').session = (monAt installed h).session)
    (att : (monAt installed h').attempts = (monAt installed h).attempts) :
    ∀ j q, AtPhase h' j q → Bound h' u q := by
  rintro j q ⟨keys, ph, hq⟩
  rw [sess] at ph; rw [att] at hq
  obtain ⟨size, closed⟩ := old j q ⟨keys, ph, hq⟩
  exact ⟨Nat.le_trans size mono, fun c => cst (closed c)⟩

/-- The attempt after an update of the attempt `j0`. -/
theorem attempt_modify {a a' : Array Attempt} {j0 : Nat} {f : Attempt → Attempt} {q0 q : Attempt} (att : a' = a.modify j0 f)
    (hq0 : a[j0]? = some q0) (hq : a'[j0]? = some q) : q = f q0 := by
  rw [att, Array.getElem?_modify] at hq
  simp [hq0] at hq
  exact hq.symm

/-- An edge with an outcome on the attempt `j0` of the starting phase. -/
theorem bound_update {h h' : List Edge} {u : KernelState} {keys0 j0 q0} {f : Attempt → Attempt}
    (ph0 : (monAt installed h).session.phase = .starting keys0 j0)
    (hq0 : (monAt installed h).attempts[j0]? = some q0)
    (sess : (monAt installed h').session = (monAt installed h).session)
    (att : (monAt installed h').attempts = (monAt installed h).attempts.modify j0 f)
    (good : ∀ q, AtPhase h' j0 q → q = f q0 → Bound h' u q) :
    ∀ j q, AtPhase h' j q → Bound h' u q := by
  rintro j q ⟨keys, ph, hq⟩
  have ph' := ph
  rw [sess, ph0] at ph'
  have hj : j = j0 := by cases ph'; rfl
  subst hj
  exact good q ⟨keys, ph, hq⟩ (attempt_modify att hq0 hq)

/-! ## One edge -/

theorem replied_pipe {which : Pipe2Which} {h s}
    (hf : HasPrepFrame h which.retPC) (solo : Solo pid1 s) (rip : s.RIP = 0x400117)
    (rsp : s.regValue .rsp = 0x4479c8) (slot : SlotWord s which.retPC) :
    (pipeCut which).Replied h s := by
  have eq : BitVec.ofNat 64 (pipeCut which).ret = which.retPC := by cases which <;> rfl
  exact ⟨eq ▸ hf, solo, rip, rsp, eq ▸ slot⟩

theorem replied_close {h s}
    (hf : HasPrepFrame h 0x40340e) (solo : Solo pid1 s) (rip : s.RIP = 0x400234)
    (rsp : s.regValue .rsp = 0x4479c8) (slot : SlotWord s 0x40340e) : closeCut.Replied h s :=
  ⟨hf, solo, rip, rsp, slot⟩

/-- One edge keeps `Count`. -/
theorem count_step (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (starting : LaunchStarting) (fresh : PrepareHeaderFresh) {h s w d u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es) (cnt : Count h s) :
    Count (h ++ [⟨s, d, u, es⟩]) u := by
  intro prep
  have mi : MachineInv s := (source inv).machine
  have mi' : MachineInv u := (source inv').machine
  have machine : ∀ {h s w}, Invariant installed h s w → MachineInv s := fun inv => (source inv).machine
  have prepInv : ∀ {h s w}, Invariant installed h s w → Proof.Launch.PrepInv h s :=
    fun inv => Pid1Prov.prepInv_of_source inv (source inv)
  cases hdr : (enterSite u).isSome
  case true =>
    have rip := header_rip hdr prep
    rintro j q ⟨keys, ph, hq⟩
    obtain ⟨-, act, -⟩ := monAt_starting_invariants inv'.endpoint.monitor ph
    obtain ⟨empty, open_⟩ := fresh inv' (selected_of_enterSite hdr) rip ⟨act, hq⟩
    refine ⟨by simp [empty], fun g => ?_⟩
    rw [open_] at g; cases g
  case false =>
    have prep0 : Prepare h s := by
      unfold Prepare at prep ⊢
      rwa [headerAt_snoc hdr] at prep
    have old := cnt prep0
    have walkT := (good_all machine prepInv starting inv prep0).2
    have walkU := (good_all machine prepInv starting inv' prep).2
    have stay : ∀ {c : PrepCut}, c.Tables → ¬ c.Before h s → ¬ c.Before (h ++ [⟨s, d, u, es⟩]) u := by
      intro c tab nb b
      rcases PrepCut.before_back tab inv (source inv) step b with b0 | ⟨sel, mem⟩
      · exact nb b0
      · exact Walk.not_entry walkU sel hdr mem
    have stayP : ∀ which, ¬ (pipeCut which).Before h s → ¬ (pipeCut which).Before (h ++ [⟨s, d, u, es⟩]) u :=
      fun which => stay (pipeCut_tables which)
    have mono := pastPipes_le stayP
    have cst := stay closeCut_tables
    have silent : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests →
        (Edge.mk s d u es).call = none → ∀ j q, AtPhase (h ++ [⟨s, d, u, es⟩]) j q →
          Bound (h ++ [⟨s, d, u, es⟩]) u q := by
      intro nsm nc
      have f := Proof.Launch.monAt_silent_fields inv' nc nsm
      exact bound_keep old mono cst f.1 f.2
    have pendingSilent : ∀ (c : KernelData.PendingSyscall s.external pid1),
        s.external.pendingSyscall? pid1 = some c → VM.NoExternalZombie s.external →
        (¬ ∃ answers, d = .reply answers) →
        ∀ j q, AtPhase (h ++ [⟨s, d, u, es⟩]) j q → Bound (h ++ [⟨s, d, u, es⟩]) u q := by
      intro c _ zombies rep
      have htask : s.external.task? pid1 = some c.task := Option.get_mem c.present
      obtain ⟨qv, nc, -⟩ := Proof.Launch.pending_nonreply_silent_prep mi c.selected htask
        (Cleanup.phase_of_pending c) zombies (fun a eq => rep ⟨a, eq⟩) step
      exact silent qv.nsm nc
    rcases walk_kinds walkT with solo | ⟨which, hf, pend⟩ | ⟨id0, fd0, count, -, ps, pend⟩ |
      ⟨id0, fd0, hf, ps, pend⟩
    · -- PID 1 alone in user mode
      by_cases run : ∃ i, d = .run i
      · obtain ⟨i, rfl⟩ := run
        have eq := (Proof.Launch.pid1_run_noEmission (h := h) mi solo.current step).2.2.2.2
        exact bound_keep old mono cst (by rw [eq]) (by rw [eq])
      · obtain ⟨qv, nc, -⟩ := Proof.Launch.nonrun_solo_silent_prep mi solo (fun i eq => run ⟨i, eq⟩) step
        exact silent qv.nsm nc
    · -- pipe2
      obtain ⟨p0, hp, -⟩ := pend.call
      by_cases rep : ∃ answers, d = .reply answers
      · obtain ⟨answers, rfl⟩ := rep
        obtain ⟨soloU, ripU, -, -, rspU, slotU, sc, -, keys0, j0, q0, ph0, hq0, room0, -, -⟩ :=
          Proof.Launch.pipe2_reply_step inv mi inv' mi' which.fildes_cases pend step
        obtain ⟨c, n, seen, who, nr, flag, res, peer, log, -, kind⟩ :=
          prepare_pipe_frame inv mi mi' which pend step
        obtain ⟨-, act, -⟩ := monAt_starting_invariants inv.endpoint.monitor ph0
        let e : Edge := ⟨s, .reply answers, u, es⟩
        have cs : CallStep h e c j0 q0 := ⟨seen, who, act, hq0⟩
        have snt : Silent h e c j0 q0 := ⟨cs, by rw [peer.events]; rfl, log⟩
        have b : (pipeCut which).Before h s :=
          before_of_frame hf (not_solo_of_pending p0) (.inl (by cases which <;> rfl))
        have nb : ¬ (pipeCut which).Before (h ++ [e]) u :=
          (replied_pipe (hf.of_keep sc) soloU ripU rspU slotU).not_before (pipeCut_tables which)
        have grow := pastPipes_succ which stayP b nb
        obtain ⟨size0, closed0⟩ := old j0 q0 ⟨keys0, ph0, hq0⟩
        rcases kind with fail | ⟨zero, made, -⟩
        · have row := pipe2_failed_outcome snt nr res ph0 room0 flag fail
          refine bound_update ph0 hq0 row.session_kept row.attempts ?_
          rintro q - rfl
          exact ⟨by simp only; omega, fun g => cst (closed0 g)⟩
        · have row := pipe2_created_outcome snt nr res ph0 room0 flag (by omega) made
          refine bound_update ph0 hq0 row.session_kept row.attempts ?_
          rintro q - rfl
          exact ⟨by simp only [Array.size_push]; omega, fun g => cst (closed0 g)⟩
      · exact pendingSilent p0 hp pend.zombies rep
    · -- the input write
      obtain ⟨c0, hp, -⟩ := pend.call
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
        obtain ⟨size0, closed0⟩ := old j0 q0 ⟨keys0, ph0, found⟩
        rcases kind with fail | written
        · have row := input_failed_outcome snt (.inl nr) result args (.inl fail)
          refine bound_update ph0 found row.session_kept row.attempts ?_
          rintro q - rfl
          exact ⟨Nat.le_trans size0 mono, fun g => cst (closed0 g)⟩
        · have row := input_written_outcome snt nr result args (.inl written)
          refine bound_update ph0 found row.session_kept row.attempts ?_
          rintro q - rfl
          exact ⟨Nat.le_trans size0 mono, fun g => cst (closed0 g)⟩
      · exact pendingSilent c0 hp pend.zombies rep
    · -- the input close
      obtain ⟨c0, hp, -⟩ := pend.call
      by_cases rep : ∃ answers, d = .reply answers
      · obtain ⟨answers, rfl⟩ := rep
        obtain ⟨keys0, j0, q0, ph0, hq0, _, _, full⟩ := ps
        obtain ⟨soloU, ripU, -, rspU, slotU, sc, -, ph0', q', hq', pipesEq, -, -⟩ :=
          Proof.Launch.pipe_close_reply_step inv mi inv' ph0 hq0 (full rfl).2 pend step
        have nb : ¬ closeCut.Before (h ++ [⟨s, .reply answers, u, es⟩]) u :=
          (replied_close (hf.of_keep sc) soloU ripU rspU slotU).not_before closeCut_tables
        obtain ⟨size0, -⟩ := old j0 q0 ⟨keys0, ph0, hq0⟩
        rintro j q ⟨keys, ph, hq⟩
        rw [ph0'] at ph
        cases ph
        cases Option.some.inj (hq.symm.trans hq')
        exact ⟨by rw [pipesEq]; exact Nat.le_trans size0 mono, fun _ => nb⟩
      · exact pendingSilent c0 hp pend.zombies rep

/-- `Count` at every reached state. -/
theorem count_all (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (starting : LaunchStarting) (fresh : PrepareHeaderFresh) {h s w}
    (inv : Invariant installed h s w) : Count h s := by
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
    exact count_step source starting fresh old inv step (ih old)

/-! ## Room and the open input -/

private theorem bound_at {h s w i q} (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (starting : LaunchStarting) (fresh : PrepareHeaderFresh) (inv : Invariant installed h s w)
    (prep : Prepare h s) (act : Active h i q) : Bound h s q ∧ Walk h s := by
  obtain ⟨⟨keys, j, ph⟩, walk⟩ := good_all (fun inv => (source inv).machine)
    (fun inv => Pid1Prov.prepInv_of_source inv (source inv)) starting inv prep
  obtain ⟨-, actJ, -⟩ := monAt_starting_invariants inv.endpoint.monitor ph
  cases Option.some.inj (act.1.symm.trans actJ)
  exact ⟨count_all source starting fresh inv prep i q ⟨keys, ph, act.2⟩, walk⟩

/-- **`PreparePipeRoom`**: at each `pipe2` the attempt has room for the pipe. -/
theorem prepareRoom_of (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (starting : LaunchStarting) (fresh : PrepareHeaderFresh) : PreparePipeRoom := by
  intro h s w i q which inv prep pend act
  obtain ⟨⟨size, -⟩, walk⟩ := bound_at source starting fresh inv prep act
  obtain ⟨c, hp, num, a1, -⟩ := pend.call
  have ns := not_solo_of_pending c
  rcases walk_kinds walk with solo | ⟨w', hf, pend'⟩ | ⟨_, _, _, _, _, pend'⟩ | ⟨_, _, _, _, pend'⟩
  · exact (ns solo).elim
  · obtain ⟨c', hp', -, a1', -⟩ := pend'.call
    cases Option.some.inj (hp.symm.trans hp')
    have same : w' = which := by
      have := a1'.symm.trans a1
      cases w' <;> cases which <;> first | rfl | exact absurd this (by decide)
    subst same
    have before : ∀ v : Pipe2Which, (pipeCut v).ret ≥ (pipeCut w').ret → (pipeCut v).Before h s := by
      intro v ge
      by_cases eq : v = w'
      · subst eq; exact before_of_frame hf ns (.inl (by cases v <;> rfl))
      · refine before_of_frame hf ns (.inr ?_)
        cases v <;> cases w' <;> first | exact absurd rfl eq | (revert ge; decide)
    have z1 := cutPast_one (c := pipeCut .first) (h := h) (s := s)
    have z2 := cutPast_one (c := pipeCut .second) (h := h) (s := s)
    unfold pastPipes at size
    cases w'
    · have := cutPast_zero (before .first (by decide))
      have := cutPast_zero (before .second (by decide))
      have := cutPast_zero (before .third (by decide))
      omega
    · have := cutPast_zero (before .second (by decide))
      have := cutPast_zero (before .third (by decide))
      omega
    · have := cutPast_zero (before .third (by decide))
      omega
  · obtain ⟨c', hp', num', -⟩ := pend'.call
    cases Option.some.inj (hp.symm.trans hp')
    rw [num] at num'; exact absurd num' (by decide)
  · obtain ⟨c', hp', num', -⟩ := pend'.call
    cases Option.some.inj (hp.symm.trans hp')
    rw [num] at num'; exact absurd num' (by decide)

/-- **`PrepareInputOpen`**: at the input `close` the input is still open. -/
theorem prepareInputOpen_of (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (starting : LaunchStarting) (fresh : PrepareHeaderFresh) : PrepareInputOpen := by
  intro h s w input fd i q inv prep pend act
  obtain ⟨⟨-, closed⟩, walk⟩ := bound_at source starting fresh inv prep act
  obtain ⟨c, -⟩ := pend.call
  have ns := not_solo_of_pending c
  have b : closeCut.Before h s := by
    rcases walk_kinds walk with solo | ⟨w', hf, -⟩ | ⟨_, _, _, hf, -, -⟩ | ⟨_, _, hf, -, -⟩
    · exact (ns solo).elim
    · exact before_of_frame hf ns (.inr (by cases w' <;> decide))
    · exact before_of_frame hf ns (.inr (by decide))
    · exact before_of_frame hf ns (.inl (by decide))
  cases hc : q.inputClosed
  · rfl
  · exact (closed hc b).elim

/-- `PreClockCalls` with room and the open input discharged; the last writer is left. -/
theorem preClockCalls_of_count (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (low : LowPagesClearStep) (next : MachineInvStep) (starting : LaunchStarting)
    (header : PrepareHeaderFresh) (last : PrepareLastWriter) : PreClockCalls :=
  preClockCalls_of_frames source low next starting (prepareRoom_of source starting header)
    (prepareInputOpen_of source starting header) last

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
