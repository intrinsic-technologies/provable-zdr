import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartSteps
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface
import ProvableZdr.Gate.Proof.ReceiveReqOrigin
import ProvableZdr.Gate.Proof.ReceiveReq
import ProvableZdr.Gate.Contracts.CallSetup.LastRelative
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
import ProvableZdr.Gate.Contracts.Launch.ParentSilent
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepMach
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `LaunchStarting` and `LaunchFresh`

PID 1 at the launch header `0x400eb5` arrived there by the `je` at `0x400eaf` (the last relative
arrival; `0x400eb5` has no other source). By O1 (`RequestWindowSite`) the `je` is still at the
REQ/END site, so the history since the REQ/END entry `0x400e89` is a dispatcher path with no site
header (`record_site_origin`). With a child outstanding PID 1 cannot get from the entry to `0x400eaf`
(a copy of `no_child_at_prologue`'s walk). Without one, `Region` (`Launch/StartBack.lean`) holds along
the path (`region_run`, `region_view`), the monitor is unchanged up to its position (`MonEq`), and at
the `je` the fall-through gives the frame kind REQ and a successful open of K's body. With K's
session equation (`ReqEntryArrival`) and `Receive.request_wire_result`, the session is `.starting`,
and K's fresh-attempt clause gives `LaunchFresh`.

Helpers marked as copies are private lemmas of the main proof, copied verbatim (or with the conclusion exported). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge Census WriteCensus
open Receive

local instance instStartWalkBindings : X86.Machine.Bindings := Platform.Profile.bindings 0

/-! ### The monitor up to its position -/

/-- The monitor after `h` is that after `h0`, up to the position. -/
def MonEq (h0 h : List Edge) : Prop :=
  {monAt installed h with pos := 0} = {monAt installed h0 with pos := 0}

theorem MonEq.refl (h : List Edge) : MonEq h h := rfl

theorem MonEq.snoc {h0 h : List Edge} {e : Edge} {p : Nat}
    (eq : monAt installed (h ++ [e]) = {monAt installed h with pos := p}) (mon : MonEq h0 h) :
    MonEq h0 (h ++ [e]) := by
  unfold MonEq at *
  rw [eq]
  exact mon

/-! ### The walk's invariant -/

/-- PID 1 alone, no child, in a region of the walk, with the monitor of `h0`. -/
def Inv (g : Ghost) (base : List CallFrame) (h0 h : List Edge) (s : KernelState) : Prop :=
  Solo pid1 s ∧ outstandingChild h = none ∧ Region g base h s ∧ MonEq h0 h

/-- A step of the environment while PID 1 is alone. -/
theorem quiet_step (machine : Receive.ReachedMachineInv) {h0 h s w d u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es) (nonrun : ∀ i, d ≠ .run i)
    (solo : Solo pid1 s) (noChild : outstandingChild h = none) (mon : MonEq h0 h) :
    SameProcessView s u ∧ Solo pid1 u ∧ outstandingChild (h ++ [⟨s, d, u, es⟩]) = none ∧
      MonEq h0 (h ++ [⟨s, d, u, es⟩]) ∧ callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
  obtain ⟨qv, noCall, keep⟩ :=
    ProvableZdr.Gate.Proof.Launch.nonrun_solo_silent_prep (machine inv) solo nonrun step
  refine ⟨qv.view, qv.view.solo solo, (outstanding_snoc_noCall h _ noCall).trans noChild,
    MonEq.snoc (ProvableZdr.Gate.Proof.Launch.monAt_snoc_silent noCall
      (ProvableZdr.Gate.Proof.nsm_silent (e := ⟨s, d, u, es⟩) qv.nsm) invU.endpoint.monitor) mon, ?_⟩
  rw [callStack_snoc, keep]
  rfl

/-- A step of PID 1 keeps the monitor up to its position. -/
theorem run_mon (machine : Receive.ReachedMachineInv) {h0 h s w i u es}
    (inv : Invariant installed h s w) (solo : Solo pid1 s)
    (step : Engine.step P s (.run i) = .next u es) (mon : MonEq h0 h) :
    MonEq h0 (h ++ [⟨s, .run i, u, es⟩]) :=
  MonEq.snoc (ProvableZdr.Gate.Proof.Launch.pid1_run_noEmission (h := h) (machine inv) solo.current step).2.2.2.2 mon

/-- One step of the walk, of PID 1 or of the environment. -/
theorem inv_step (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (machine : Receive.ReachedMachineInv)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp)
    (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s)
    {g : Ghost} {base h0 h s w d u es w'} (wf : Wf g)
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es) (notStop : enterSite u = none)
    (cur : Inv g base h0 h s) : Inv g base h0 (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨solo, noChild, reg, mon⟩ := cur
  by_cases isRun : ∃ i, d = .run i
  · obtain ⟨i, rfl⟩ := isRun
    obtain ⟨selU, regU⟩ := region_run onlyStart replyFrame resumeFrame liveFrames retAligned machine
      cert auth wf inv invU (parts inv) step notStop solo reg
    have noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none :=
      (outstanding_snoc_noCall h _ rfl).trans noChild
    exact ⟨solo_of_selected invU selU noChildU, noChildU, regU, run_mon machine inv solo step mon⟩
  · have nonrun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
    obtain ⟨view, soloU, noChildU, monU, stkEq⟩ :=
      quiet_step machine inv invU step nonrun solo noChild mon
    exact ⟨soloU, noChildU,
      region_view view solo (fun i eq _ => (nonrun i eq).elim) step stkEq reg, monU⟩

/-- The first state of a path with no site header on it, or its end, has no site header. -/
theorem first_clear {a steps b} (path : DispatcherPath a steps b)
    (clear : ∀ x ∈ steps, enterSite x.before = none) (endClear : enterSite b = none) :
    enterSite a = none := by
  cases path with
  | nil => exact endClear
  | cons _ _ _ => exact clear _ List.mem_cons_self

/-- The walk along a dispatcher path with no site header (pattern of `soloReqInv_path`). -/
theorem inv_path (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (machine : Receive.ReachedMachineInv)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp)
    (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s)
    {g : Ghost} {base h0 front steps s w} (wf : Wf g)
    (inv : Invariant installed (front ++ steps) s w)
    (clear : ∀ e ∈ steps, enterSite e.before = none) (endClear : enterSite s = none)
    (a : KernelState) (path : DispatcherPath a steps s)
    (startInv : Inv g base h0 front a) :
    Inv g base h0 (front ++ steps) s := by
  induction path generalizing front with
  | nil => simpa using startInv
  | @cons a d u es tail b step _ rest ih =>
    let e : Edge := ⟨a, d, u, es⟩
    obtain ⟨_, invA⟩ := inv_step_source inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    obtain ⟨_, invU⟩ := archive_step inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    have clearTail : ∀ x ∈ tail, enterSite x.before = none :=
      fun x mem => clear x (List.mem_cons_of_mem _ mem)
    have uClear : enterSite u = none := first_clear rest clearTail endClear
    have nextInv := inv_step onlyStart replyFrame resumeFrame liveFrames retAligned machine cert auth
      parts wf invA invU step uClear startInv
    simpa [e, List.append_assoc] using
      ih (front := front ++ [e]) (by simpa [e, List.append_assoc] using inv) clearTail endClear nextInv

/-! ### The idle edges after the arrival -/

/-- Edges on which PID 1 does not run, while PID 1 is alone, keep the monitor up to its
position. -/
theorem idle_walk (machine : Receive.ReachedMachineInv) {h0 : List Edge} :
    ∀ {a steps b} {front : List Edge} {w'},
      Invariant installed (front ++ steps) b w' → DispatcherPath a steps b →
      (∀ x ∈ steps, parentInstruction x = none) → Solo pid1 a → outstandingChild front = none →
      MonEq h0 front → MonEq h0 (front ++ steps) := by
  intro a steps b front w' invAll path
  induction path generalizing front with
  | nil => intro _ _ _ mon; simpa using mon
  | @cons a d u es tail b step _ _ ih =>
    intro idle solo noChild mon
    let e : Edge := ⟨a, d, u, es⟩
    have split : front ++ e :: tail = front ++ e :: tail := rfl
    obtain ⟨_, invA⟩ := inv_step_source invAll split
    obtain ⟨_, invU⟩ := archive_step invAll split
    have nonrun : ∀ i, d ≠ .run i := by
      rintro i rfl
      have hx := idle e List.mem_cons_self
      obtain ⟨t, found, user⟩ := solo.user
      simp [e, parentInstruction, solo.current, found, user, Task.Phase.isUser] at hx
    obtain ⟨_, soloU, noChildU, monU, _⟩ := quiet_step machine invA invU step nonrun solo noChild mon
    have r := ih (front := front ++ [e]) (by simpa [e, List.append_assoc] using invAll)
      (fun x mem => idle x (List.mem_cons_of_mem _ mem)) soloU noChildU monU
    simpa [e, List.append_assoc] using r

/-! ### With a child outstanding PID 1 does not leave the REQ/END prologue -/

/-- Copy of the walk inside `Receive.no_child_at_prologue`, with its conclusion exported. -/
theorem child_prologue_walk (visibleKept : Receive.Pid1VisibleKept) (machine : Receive.ReachedMachineInv)
    {pcs : List (BitVec 64)} {outside : BitVec 64} (notWin : ¬ ChildWindow outside.toNat)
    (stepFn : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      s.RIP ∈ pcs → Engine.step P s (.run i) = .next u es →
      Control.selected u ∧ (u.RIP ∈ pcs ∨ u.RIP = outside))
    {tid : Tid} : ∀ {a steps b} {front : List Edge} {w'},
      Invariant installed (front ++ steps) b w' →
      DispatcherPath a steps b →
      outstandingChild front = some tid →
      (∃ ctx, Control.scrubContext a = some ctx ∧ ctx.RIP ∈ pcs) →
      ∃ ctx, Control.scrubContext b = some ctx ∧ ctx.RIP ∈ pcs := by
  intro a steps b front w' invAll path
  induction path generalizing front with
  | nil =>
    intro _ ha; exact ha
  | @cons a d u es tail b step _ _ ih =>
    intro hChild ⟨ctx, scrubA, pcA⟩
    let e : Edge := ⟨a, d, u, es⟩
    have split : front ++ e :: tail = front ++ e :: tail := rfl
    obtain ⟨_, invA⟩ := inv_step_source invAll split
    obtain ⟨_, invU⟩ := archive_step invAll split
    have miA := machine invA
    have keepChild : outstandingChild (front ++ [e]) = some tid := by
      rw [outstandingChild_snoc, hChild]
      cases obs : e.call with
      | none => simp [childAfter, obs]
      | some c =>
        have ne1 : c.tid ≠ pid1 := visible_call_other ⟨ctx, scrubA, rfl⟩ obs
        simp [childAfter, obs, ne1]
    have nextScrub : ∃ ctx', Control.scrubContext u = some ctx' ∧ ctx'.RIP ∈ pcs := by
      cases d with
      | network id ev =>
        exact ⟨ctx, (Receive.scrubContext_network step).trans scrubA, pcA⟩
      | trigger id ans => exact (Pid1Phase.trigger invA miA step).elim
      | externalPipeEnd _ => external_pipe_end
      | reapExternal pid => exact (Pid1Phase.reapExternal invA miA step).elim
      | schedule t => exact ⟨ctx, Receive.schedule_keeps_scrub invA miA step scrubA, pcA⟩
      | reply ans =>
        exact ⟨ctx, visibleKept invA miA (.inl ⟨ans, rfl⟩) step scrubA, pcA⟩
      | resume t ans =>
        exact ⟨ctx, visibleKept invA miA (.inr ⟨t, ans, rfl⟩) step scrubA, pcA⟩
      | run i =>
        by_cases selA : Control.selected a
        · have ctxEq : ctx = Machine.ThreadContext.capture a :=
            Option.some.inj (scrubA.symm.trans (Control.activeContext selA.1 selA.2))
          have pcRun : a.RIP ∈ pcs := by
            have ripEq : a.RIP = ctx.RIP := by rw [ctxEq]; rfl
            rw [ripEq]; exact pcA
          obtain ⟨selU, inP | atPhase⟩ := stepFn invA.endpoint.refined.machine selA pcRun step
          · exact ⟨_, Control.activeContext selU.1 selU.2, inP⟩
          · have inWin := invU.endpoint.refined.lifetime.parent tid keepChild selU.1 selU.2
            rw [atPhase] at inWin
            exact (notWin inWin).elim
        · have ⟨parkedA, notCur⟩ : (∃ t, a.external.task? pid1 = some t ∧ t.phase = .parked ctx) ∧
              a.external.current ≠ some pid1 := by
            cases lookup : a.external.task? pid1 with
            | none => simp [Control.scrubContext, lookup] at scrubA
            | some tk =>
              cases ph : tk.phase with
              | user =>
                by_cases cur : a.external.current = some pid1
                · exact (selA ⟨cur, by simp [lookup, ph, Task.Phase.isUser]⟩).elim
                · simp [Control.scrubContext, lookup, ph, cur, guard, bind, Option.bind, pure] at scrubA
              | parked saved =>
                have eqS : saved = ctx := by
                  simpa [Control.scrubContext, lookup, ph, bind, Option.bind, pure] using scrubA
                refine ⟨⟨tk, rfl, eqS ▸ ph⟩, ?_⟩
                intro cur
                simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
                  ite_false] at step
                cases hu : a.external.userExecution? pid1 with
                | none => rw [hu] at step; cases step
                | some ue =>
                  have h1 := TaskAt.lookup ue.toTaskAt
                  rw [lookup] at h1
                  cases Option.some.inj h1
                  have h2 := ue.user
                  rw [ph] at h2
                  cases h2
              | _ => simp [Control.scrubContext, lookup, ph, bind, Option.bind] at scrubA
          obtain ⟨⟨tk, fk, phk⟩, _⟩ := Receive.run_other_keeps_parked invA miA parkedA notCur step
          exact ⟨ctx, by simp [Control.scrubContext, fk, phk], pcA⟩
    exact ih (front := front ++ [e]) (by simpa using invAll) keepChild nextScrub

/-- `Receive.prologue_run_step` (private in `ReqEndPrelude`). -/
theorem prologue_step {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (inP : s.RIP ∈ prologuePCs) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (u.RIP ∈ prologuePCs ∨ u.RIP = 0x4011a0) :=
  (privconst% ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude ProvableZdr.Gate.Proof.Receive.prologue_run_step)
    m active inP step

/-! ### The end of the walk -/

set_option maxRecDepth 16384 in
/-- At the `je` the walk is in `gate_main`'s tail, with its data. -/
theorem region_end {g : Ghost} {base h s} (solo : Solo pid1 s) (reg : Region g base h s)
    (ip : s.RIP = 0x400eaf) : callStack h = base ∧ TailData g s := by
  cases reg with
  | head j hj pc _ _ =>
    exact absurd (pc ▸ frontPC_lt (by omega : j < 51)) (rip_not_mem ip (by decide +kernel))
  | recd j _ hj pc _ _ _ _ =>
    exact absurd (pc ▸ frontPC_lt (by omega : j < 51)) (rip_not_mem ip (by decide +kernel))
  | arm j _ hj pc _ _ _ _ _ _ =>
    exact absurd (pc ▸ frontPC_lt (by omega : j < 51)) (rip_not_mem ip (by decide +kernel))
  | crypto callE c r n path live _ _ _ _ _ _ _ =>
    have form := c.cert.covered live solo.current
    have sNotReached : ReleasePC.reached s.RIP.toNat = false := by
      obtain ⟨bytes, site, _⟩ := c.formBytes form
      have ipEq : r.RIP = s.RIP := (c.active live solo.current).1.rip
      exact crypto_site_not_reached (ipEq ▸ site)
    rw [ip] at sNotReached
    exact absurd sNotReached (by decide +kernel)
  | phase pc _ _ _ _ _ _ => exact absurd pc (rip_not_mem ip (by decide +kernel))
  | record pc _ _ _ _ => exact absurd pc (rip_not_mem ip (by decide +kernel))
  | wipe pc _ _ _ _ _ _ => exact absurd pc (rip_not_mem ip (by decide +kernel))
  | tail _ stk d => exact ⟨stk, d⟩
  | other pc _ => exact absurd pc (rip_not_mem ip (by decide +kernel))
  | startExit pc => exact absurd (ip.symm.trans pc) (by decide)
  | panic pc => exact absurd pc (rip_not_mem ip (by decide +kernel))

/-- The `je` at `0x400eaf`: falling through to `0x400eb5` means REQ with a successful open. -/
theorem final_step {g : Ghost} {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (haf : s.RIP = 0x400eaf)
    (step : Engine.step P s (.run i) = .next u es) (d : TailData g s) :
    Control.selected u ∧ (u.RIP = 0x400eb5 → g.K2 ∧ g.ok) := by
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, _, _, _, _, dest⟩ := ProvableZdr.Gate.Proof.Launch.jcc32_exact_step 4 0xfffffaf1 m sel haf
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
  have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
  refine ⟨selU, fun arrive => ?_⟩
  rcases dest with ⟨_, ripU⟩ | ⟨fall, _⟩
  · rw [arrive] at ripU
    exact absurd ripU (by decide)
  · exact d.2.2.2 haf fall

/-! ### The start of the walk -/

/-- The facts at the REQ/END entry. -/
theorem front_zero (g : Ghost) (s : KernelState) (hs : g.s0 = s) (hr : g.r0 = s.regValue .r12)
    (r14 : g.K2 → s.regValue .r14 = 1048) : Front g 0 s := by
  refine ⟨?_, fun a _ _ => by rw [hs], fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun k2 => ⟨?_, fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · intro f hf lo _
    simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr.symm
    all_goals exact absurd lo (by decide)
  · intro f hf lo _
    simp only [reqFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r14 k2
    all_goals exact absurd lo (by decide)

/-- Copy of `Reply.WriteEntry.parent_run_of_instruction`. -/
theorem parent_run_of_instruction {e : Edge} {pc : BitVec 64}
    (instruction : parentInstruction e = some pc) :
    ∃ i, e.decision = .run i ∧ Control.selected e.before ∧ e.before.RIP = pc := by
  cases choice : e.decision <;> simp only [parentInstruction, choice] at instruction <;> try contradiction
  split at instruction
  · rename_i selected
    exact ⟨_, rfl, by simpa [Control.selected] using selected, Option.some.inj instruction⟩
  · contradiction

/-! ### The walk from the REQ/END entry to the launch header -/

/-- From the REQ/END entry with no child, through the `je` and the idle edges after it: REQ, a
successful open of the ghost's body, and the monitor of the entry. -/
theorem walk_end (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (machine : Receive.ReachedMachineInv)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp)
    (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s)
    {g : Ghost} (wf : Wf g)
    {pre2 tail idle : List Edge} {start e : Edge} {s w prior cursor i}
    (inv : Invariant installed ((pre2 ++ start :: tail) ++ e :: idle) s w)
    (invK : Invariant installed pre2 start.before prior)
    (invPre : Invariant installed (pre2 ++ start :: tail) e.before cursor)
    (soloK : Solo pid1 start.before) (noChildK : outstandingChild pre2 = none)
    (front : Front g 0 start.before) (ripK : start.before.RIP = 0x400e89)
    (endClear : enterSite e.before = none) (tailClear : ∀ a ∈ tail, enterSite a.before = none)
    (hd : e.decision = .run i) (stepE : Engine.step P e.before e.decision = .next e.after e.events)
    (ripB : e.before.RIP = 0x400eaf) (arrived : parentAt e.after 0x400eb5)
    (quiet : ∀ x ∈ idle, idleAt x 0x400eb5) :
    g.K2 ∧ g.ok ∧ MonEq pre2 ((pre2 ++ start :: tail) ++ e :: idle) := by
  obtain ⟨stepStart, pathTail⟩ := last_segment (e := start) invPre.reached
  have startInv : Inv g (callStack pre2) pre2 pre2 start.before :=
    ⟨soloK, noChildK, .head 0 (by decide) (by rw [ripK]; decide) rfl front, MonEq.refl _⟩
  obtain ⟨_, invStartU⟩ :=
    archive_step invPre (show pre2 ++ start :: tail = pre2 ++ start :: tail from rfl)
  have startAfterClear : enterSite start.after = none := first_clear pathTail tailClear endClear
  have afterStart := inv_step onlyStart replyFrame resumeFrame liveFrames retAligned machine cert auth
    parts wf invK invStartU stepStart startAfterClear startInv
  have atEnd := inv_path onlyStart replyFrame resumeFrame liveFrames retAligned machine cert auth parts
    wf (by simpa [List.append_assoc] using invPre) tailClear endClear start.after pathTail afterStart
  have atEnd' : Inv g (callStack pre2) pre2 (pre2 ++ start :: tail) e.before := by
    rw [List.append_assoc] at atEnd
    exact atEnd
  obtain ⟨soloB, noChildB, regB, monB⟩ := atEnd'
  obtain ⟨_, tailD⟩ := region_end soloB regB ripB
  have stepR : Engine.step P e.before (.run i) = .next e.after e.events := hd ▸ stepE
  obtain ⟨selA, fin⟩ := final_step invPre (selected_of_solo soloB) ripB stepR tailD
  have ripA : e.after.RIP = 0x400eb5 := by
    obtain ⟨ctx, sc, cr⟩ := arrived
    rw [Control.activeContext selA.1 selA.2] at sc
    obtain rfl := Option.some.inj sc
    exact cr
  obtain ⟨k2, okG⟩ := fin ripA
  have eEq : (⟨e.before, .run i, e.after, e.events⟩ : Edge) = e := by
    rw [← hd]
  have monE : MonEq pre2 ((pre2 ++ start :: tail) ++ [e]) := by
    have m := run_mon machine invPre soloB stepR monB
    rwa [eEq] at m
  have noCallE : e.call = none := by
    rw [← eEq]
    try rfl
  have noChildE : outstandingChild ((pre2 ++ start :: tail) ++ [e]) = none :=
    (outstanding_snoc_noCall _ e noCallE).trans noChildB
  obtain ⟨_, invEU⟩ := archive_step inv rfl
  have soloA := solo_of_selected invEU selA noChildE
  obtain ⟨_, pathIdle⟩ := last_segment (e := e) inv.reached
  have monEnd := idle_walk machine (by simpa [List.append_assoc] using inv) pathIdle
    (fun x mem => (quiet x mem).1) soloA noChildE monE
  exact ⟨k2, okG, by simpa [List.append_assoc] using monEnd⟩

/-- Carry a fact about the selected REQ entry along the same launch-header history. -/
theorem start_core_from (X : List Edge → Prop)
    (entry : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400e89 → X h)
    (O1 : RequestWindowSite) (K : ReqEntryArrival)
    (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s)
    (coverage : GateTransferCoverage) (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (visibleKept : Receive.Pid1VisibleKept) (machine : Receive.ReachedMachineInv)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (rip : s.RIP = 0x400eb5) :
    ∃ (hK h0 : List Edge) (keys : Keys) (index : Nat) (body : ByteArray),
      (monAt installed h0).session.phase = .ready keys index ∧ body.size = 1048 ∧
      (monAt installed hK).session =
        Spec.Gate.step {(monAt installed h0).session with pending := .empty}
          (.wire (Frame.mk 2 body).encode) ∧
      (∀ i q, (monAt installed hK).active = some i → (monAt installed hK).attempts[i]? = some q →
        q.pipes = #[] ∧ q.inputClosed = false) ∧
      (openReq keys index ⟨2, body⟩).isSome = true ∧ MonEq hK h ∧ X hK := by
  have seen : parentAt s 0x400eb5 := ⟨_, Control.activeContext sel.1 sel.2, rip⟩
  obtain ⟨pre, e, idle, cursor, hsplit, invPre, stepE, arrived, _, quiet, src⟩ :=
    last_relative_arrival coverage inv (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) seen
  subst hsplit
  obtain ⟨pc, instr, _, prev⟩ : ∃ pc, parentInstruction e = some pc ∧ parentAt e.before pc ∧
      previousStart (0x400eb5 : BitVec 64).toNat = some pc.toNat := by
    rcases src with src | src
    · exact src
    · have empty : gateDirectSources (0x400eb5 : BitVec 64).toNat = [] := by decide +kernel
      rw [empty] at src
      cases src
  have pcEq : pc = 0x400eaf := by
    have h1 : previousStart (0x400eb5 : BitVec 64).toNat = some 0x400eaf := by decide +kernel
    rw [h1] at prev
    exact BitVec.eq_of_toNat_eq (by rw [← Option.some.inj prev]; rfl)
  obtain ⟨i, hd, selB, ripB⟩ := parent_run_of_instruction instr
  rw [pcEq] at ripB
  obtain ⟨finish, siteEq⟩ : ∃ finish : Bool,
      siteAt pre e.before = if finish then .finish else .request := by
    rcases O1 invPre selB ripB with r | f
    · exact ⟨false, r⟩
    · exact ⟨true, f⟩
  rcases record_site_origin finish invPre siteEq with marker |
      ⟨pre2, start, tail, prior, hpre, invK, marker, endClear, tailClear⟩
  · exact absurd (ripB.symm.trans marker.2.1) (by decide)
  subst hpre
  cases hChild : outstandingChild pre2 with
  | some tid =>
    exfalso
    obtain ⟨stepStart, pathTail⟩ := last_segment (e := start) invPre.reached
    obtain ⟨ctx, scrub, inP⟩ := child_prologue_walk visibleKept machine (outside := 0x4011a0)
      (by decide +kernel) (fun m a p st => prologue_step m a p st) invPre
      (.cons stepStart (fun _ => trivial) pathTail) hChild
      ⟨_, Control.activeContext marker.1.1 marker.1.2,
        show start.before.RIP ∈ prologuePCs by rw [marker.2.1]; decide⟩
    rw [Control.activeContext selB.1 selB.2] at scrub
    obtain rfl := Option.some.inj scrub
    exact absurd (show e.before.RIP ∈ prologuePCs from inP) (by rw [ripB]; decide)
  | none =>
    have soloK : Solo pid1 start.before := solo_of_selected invK marker.1 hChild
    have mK := invK.endpoint.refined.machine
    have kind : (start.before.regValue .r12).setWidth 32 = 2 ∨
        (start.before.regValue .r12).setWidth 32 = 6 := by
      cases finish with
      | true => right; rw [marker.2.2.mpr rfl]; decide
      | false => exact r12_at_request_solo coverage invK marker.1 marker.2.1 hChild
    by_cases k2 : (start.before.regValue .r12).setWidth 32 = 2
    · obtain ⟨h0, s0, w0, keys, index, body, _, ready, size, sess, bodyAt, r14, keysK, ctr, small, fresh⟩ :=
        K invK marker.1 marker.2.1 k2
      let g : Ghost := ⟨start.before.regValue .r12, start.before, keys, index, body⟩
      have wf : Wf g := ⟨kind, fun _ =>
        ⟨seen_of_bytesAt mK marker.1 bodyAt, seen_of_bytesAt mK marker.1 keysK.2.2.1,
          seen_of_bytesAt mK marker.1 keysK.2.2.2, keysK.1, keysK.2.1,
          counter_of_little mK marker.1 small ctr, small, size⟩⟩
      obtain ⟨_, okG, mon⟩ := walk_end onlyStart replyFrame resumeFrame liveFrames retAligned machine
        cert auth parts wf inv invK invPre soloK hChild (front_zero g start.before rfl rfl (fun _ => r14))
        marker.2.1 endClear tailClear hd stepE ripB arrived quiet
      exact ⟨pre2, h0, keys, index, body, ready, size, sess, fresh, okG, mon, entry invK marker.1 marker.2.1⟩
    · let g : Ghost := ⟨start.before.regValue .r12, start.before, ⟨.empty, .empty⟩, 0, .empty⟩
      have wf : Wf g := ⟨kind, fun k => absurd k k2⟩
      obtain ⟨k, _, _⟩ := walk_end onlyStart replyFrame resumeFrame liveFrames retAligned machine
        cert auth parts wf inv invK invPre soloK hChild
        (front_zero g start.before rfl rfl (fun k => absurd k k2))
        marker.2.1 endClear tailClear hd stepE ripB arrived quiet
      exact absurd k k2

/-- PID 1 at the launch header: the REQ entry before it, K's facts there, a successful open of K's
body, and the monitor of the entry. -/
theorem start_core (O1 : RequestWindowSite) (K : ReqEntryArrival)
    (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s)
    (coverage : GateTransferCoverage) (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (visibleKept : Receive.Pid1VisibleKept) (machine : Receive.ReachedMachineInv)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (rip : s.RIP = 0x400eb5) :
    ∃ (hK h0 : List Edge) (keys : Keys) (index : Nat) (body : ByteArray),
      (monAt installed h0).session.phase = .ready keys index ∧ body.size = 1048 ∧
      (monAt installed hK).session =
        Spec.Gate.step {(monAt installed h0).session with pending := .empty}
          (.wire (Frame.mk 2 body).encode) ∧
      (∀ i q, (monAt installed hK).active = some i → (monAt installed hK).attempts[i]? = some q →
        q.pipes = #[] ∧ q.inputClosed = false) ∧
      (openReq keys index ⟨2, body⟩).isSome = true ∧ MonEq hK h := by
  obtain ⟨hK,h0,keys,index,body,ready,size,sess,fresh,opened,mon,_⟩ :=
    start_core_from (fun _ => True) (fun _ _ _ => trivial) O1 K parts coverage onlyStart
      replyFrame resumeFrame liveFrames retAligned visibleKept machine cert auth inv sel rip
  exact ⟨hK,h0,keys,index,body,ready,size,sess,fresh,opened,mon⟩

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup CryptoBridge
open Start

/-- `LaunchStarting` from O1, K and the ReqEndControl main-proof premises. -/
theorem launchStarting_of (O1 : RequestWindowSite) (K : ReqEntryArrival)
    (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s)
    (coverage : GateTransferCoverage) (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (visibleKept : Receive.Pid1VisibleKept) (machine : Receive.ReachedMachineInv)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp) : LaunchStarting := by
  intro h s w inv sel rip
  obtain ⟨hK, h0, keys, index, body, ready, size, sess, _, okG, mon⟩ :=
    start_core O1 K parts coverage onlyStart replyFrame resumeFrame liveFrames retAligned visibleKept
      machine cert auth inv sel rip
  have sessEq : (monAt installed h).session = (monAt installed hK).session := congrArg (·.session) mon
  have wire := Receive.request_wire_result (s := {(monAt installed h0).session with pending := .empty})
    (last := (Frame.mk 2 body).encode) ready ByteArray.empty_append size
  unfold PreClock
  rw [sessEq, sess, wire]
  cases hopen : openReq keys index ⟨2, body⟩ with
  | none => rw [hopen] at okG; cases okG
  | some plain => exact ⟨keys, index, by first | rfl | simp⟩

/-- An active attempt at the launch header is fresh: no pipes, input open. -/
theorem launchFresh_of (O1 : RequestWindowSite) (K : ReqEntryArrival)
    (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s)
    (coverage : GateTransferCoverage) (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (visibleKept : Receive.Pid1VisibleKept) (machine : Receive.ReachedMachineInv)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp) :
    ∀ {h s w i q}, Invariant installed h s w → Control.selected s → s.RIP = 0x400eb5 →
      Active h i q → q.pipes = #[] ∧ q.inputClosed = false := by
  intro h s w i q inv sel rip act
  obtain ⟨hK, _, _, _, _, _, _, _, fresh, _, mon⟩ :=
    start_core O1 K parts coverage onlyStart replyFrame resumeFrame liveFrames retAligned visibleKept
      machine cert auth inv sel rip
  have actEq : (monAt installed h).active = (monAt installed hK).active := congrArg (·.active) mon
  have attEq : (monAt installed h).attempts = (monAt installed hK).attempts :=
    congrArg (·.attempts) mon
  exact fresh i q (actEq.symm.trans act.1) (by rw [← attEq]; exact act.2)

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
