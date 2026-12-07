import ProvableZdr.Gate.Proof.Sub.ChildAssembly.ChildArmWired
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigWord
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Phase
import ProvableZdr.Gate.Proof.Sub.SealSite.Deadline
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.EngineReply
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareAttempts
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Pid1OpenSites.Launch

open CallSetup Census Census.Prov Receive CryptoBridge LinuxUserProofs

private def HasSample (h : List Edge) : Prop := ∃ i q, Active h i q ∧ q.t.isSome = true

/-- Carry the identity of this attempt, as well as its sample, through the suffix without a parent write. -/
private theorem sample_suffix {h} (tail : List Edge) (initial : HasSample h)
    (quiet : ∀ e ∈ tail, ChildAssembly.ActiveKeep.NoWrite e) : HasSample (h ++ tail) := by
  obtain ⟨i, q, ⟨act, recQ⟩, sample⟩ := initial
  have same (pre : List Edge) (rest : List Edge) (active : (monAt installed pre).active = some i)
      (nowrite : ∀ e ∈ rest, ChildAssembly.ActiveKeep.NoWrite e) :
      (monAt installed (pre ++ rest)).active = some i := by
    induction rest generalizing pre with
    | nil => simpa using active
    | cons e more ih =>
      have one : (monAt installed (pre ++ [e])).active = some i := by
        rw [ChildAssembly.ActiveKeep.monAt_snoc]
        exact Extra.EngineReplay.observe_active' _ e i active (nowrite e List.mem_cons_self)
      simpa using ih (pre ++ [e]) one (fun x m => nowrite x (List.mem_cons_of_mem _ m))
  obtain ⟨q', recQ', sampled⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkSampleHistory
    ProvableZdr.Gate.Proof.Pid1Prov.Sampled.along) (i := i) (h := h) ⟨q, recQ, sample⟩ tail
  exact ⟨i, q', ⟨same h tail act quiet, recQ'⟩, sampled⟩

/-- The successful preparation branch still carries the sampled, childless attempt. -/
theorem sampledBeforeFork {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x40379f) : ∃ i q, Active h i q ∧ q.t.isSome = true ∧ q.child = none := by
  obtain ⟨_, pre, reply, middle, origin, last, val, split, caller, seen, _, sample, _, quiet⟩ :=
    Pid1OpenSites.NoChild.clockFromCaller_at_prepBranch inv inv.sourceFacts sel pc
  obtain ⟨front, push, body, cut, on, ip, _, priorQuiet⟩ := caller.prefix
  have whole : h = front ++ push :: (body ++ reply :: (middle ++ origin :: last)) := by simp [cut, split]
  obtain ⟨v, archive⟩ := inv.prefix front.length push (by simp [whole])
  have atPush : Invariant installed front push.before v := by simpa [whole] using archive
  obtain ⟨u, arch⟩ := inv.prefix pre.length reply (by simp [split])
  have atReply : Invariant installed pre reply.before u := by simpa [split] using arch
  obtain ⟨keys, i, phase, ready⟩ := (Pid1Prov.prepClockEntry_of_source atPush atPush.sourceFacts on ip).starting
  obtain ⟨sess, attempts, _⟩ := Pid1Prov.quietMonitor (cut ▸ atReply.endpoint.monitor) priorQuiet
  rw [← cut] at sess attempts
  have start : Launch.StartingPost pre := ⟨keys, i, sess ▸ phase, fun q atQ => ready q (attempts ▸ atQ)⟩
  obtain ⟨call, ans, decision, _, arg, ptr, empty, clock, ns⟩ := seen
  have edge : reply = ⟨reply.before, .reply ans, reply.after, reply.events⟩ := by cases reply; simp_all
  have observed : (Edge.mk reply.before (.reply ans) reply.after reply.events).call =
      some ⟨pid1, 228, Engine.syscallArguments call.entry.context, some 0⟩ := by rw [← edge]; exact clock
  obtain ⟨j, q, active, record, time, noChild⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkSampledAttempt
    ProvableZdr.Gate.Proof.Pid1Prov.recorded) atReply call observed empty arg ptr ns sample start
  rw [← edge] at active record
  have cut' : h = (pre ++ [reply]) ++ (middle ++ origin :: last) := by simpa using split
  obtain ⟨_, eqAttempts, eqActive⟩ := Pid1Prov.quietMonitor (cut' ▸ inv.endpoint.monitor) quiet
  rw [← cut'] at eqAttempts eqActive
  exact ⟨j, q, ⟨eqActive.trans active, eqAttempts ▸ record⟩, (by rw [time]; rfl), noChild⟩

private theorem sample_at_fork_header {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x4037a5) : HasSample h := by
  have src := inv.sourceFacts
  obtain ⟨pre, e, idle, _, _, cut, before, run, on, step, _, quiet, origin⟩ :=
    lastBranch (target := 0x4037a5) inv src.extra.transfers src.prefixMachine (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ⟨_, Control.activeContext sel.1 sel.2, pc⟩
  have ip : e.before.RIP = 0x40379f := by
    rcases origin with adj | listed
    · have real : previousStart (0x4037a5 : BitVec 64).toNat = some 0x40379f := by decide +kernel
      exact BitVec.eq_of_toNat_eq (Option.some.inj (adj.symm.trans real))
    · have empty : gateDirectSources (0x4037a5 : BitVec 64).toNat = [] := by decide +kernel
      rw [empty] at listed
      cases listed
  obtain ⟨_, ext, _, _⟩ := jumpForm_step_exact (.jcc32 5 0x2bc) before.endpoint.refined.machine on
    (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) step
  have solo := dispatcher_solo before.endpoint on (by rw [ip]; decide +kernel)
  obtain ⟨_, attempts, active⟩ := Pid1OpenSites.NoChild.session_after_jump inv cut run (by rw [ext])
    (solo.of_tables (by unfold KernelTables; rw [ext])) (fun x m => (quiet x m).1)
  obtain ⟨i, q, ⟨atI, atQ⟩, time, _⟩ := sampledBeforeFork before on ip
  exact ⟨i, q, ⟨active.trans atI, attempts ▸ atQ⟩, time⟩

open ChildAssembly ChildAssembly.LaunchActiveProof in
theorem postForkSampled : PostForkSampled := by
  intro h s w task entry nr i q inv saved post current
  have off : (enterSite s).isSome = false := by
    unfold enterSite
    rcases saved.saved with ph | ⟨_, ph⟩ <;> simp [saved.found, ph, Task.Phase.isUser]
  have offN : enterSite s = none := by cases hx : enterSite s <;> simp_all
  obtain ⟨pre, e, tail, rfl, header, rest⟩ := last_header saved.site off
  have hd := (after_last (hA := pre) header rest offN).2
  have later : e.before.RIP ≠ 0x400eb5 := fun eq => post (by unfold Prepare; rw [hd, eq])
  obtain ⟨v, arch⟩ := inv.prefix pre.length e (by simp)
  have before : Invariant installed pre e.before v := by simpa using arch
  have sel := PostFork.selected_of_enterSite (u := e.before) (by rw [header]; rfl)
  have initial : HasSample pre := by
    rcases PostFork.launch_rip header with prep | fork | noChild
    · exact (later (BitVec.eq_of_toNat_eq prep)).elim
    · exact sample_at_fork_header before sel (BitVec.eq_of_toNat_eq fork)
    · obtain ⟨_, _, _, _, phase, _⟩ := Pid1OpenSites.NoChild.noChildPhase
        (ExecIsolation.ConfigWord.replyOffsetApart_of Pid1Prov.outputSpill) before sel (BitVec.eq_of_toNat_eq noChild)
      obtain ⟨j, row, t, _, act, recQ, ht, _⟩ := SealSite.waiting_deadline before.endpoint.monitor phase
      exact ⟨j, row, ⟨act, recQ⟩, by rw [ht]; rfl⟩
  obtain ⟨j, row, ⟨act, recQ⟩, ht⟩ := sample_suffix (e :: tail) initial (fun x mem => by
    rcases List.mem_cons.mp mem with rfl | m
    · exact noWrite_selected sel
    · exact noWrite_after postForkNumbers_wired inv header rest later x m)
  obtain rfl := Option.some.inj (current.1.symm.trans act)
  obtain rfl := Option.some.inj (current.2.symm.trans recQ)
  exact ht

theorem closeSampled : HandlerWalks.CloseSampled := HandlerWalks.closeSampled_of_postForkSampled postForkSampled

end ProvableZdr.Gate.Proof.Sub.PostForkRows
