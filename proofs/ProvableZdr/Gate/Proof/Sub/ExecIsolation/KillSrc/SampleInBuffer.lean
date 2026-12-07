import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.KillOffset
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SampleKeep
import ProvableZdr.Gate.Proof.Pid1Prov.ForkClockSuccess
import ProvableZdr.Gate.Proof.Pid1Prov.ForkSampledAttempt
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSites
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Census.Prov.ClockConfig

/-! # `SampleInBuffer` at states with source facts

Moved from `Sub/ExecIsolation/SampleInBuffer.lean`, which keeps the Invariant-only forms; nothing
here imports the history induction. `sampleInBuffer_at : SampleInBufferAt`, and with
`killOffsetAtClock_at`, `sleepTimespecAt_of_outputSpill : SleepTimespecAt`.

At PID 1's saved launch sleep under 0x403849, the clock buffer 0x447bb0 holds the active attempt's
sample `q.t`:
* `SleepTimespecProof.sleepOrigin`: the clock continuation 0x4036e0 of this visit, whose buffer
  the sleep still sees (the clock walk to the test 0x40379c and the bytes row `sleepBytes`), with
  `rax` not negative; after it PID 1's calls are the fork, the closes and the sleep;
* back from the continuation to its clock reply (the main proof's `clockEpisode_at_continuation`,
  `clockInvocation_at_continuation`, `clockFrameWithCaller_before_matchedRet`, as in
  `clockDeadlineFromCaller_at_pendingFork`): the reply returned 0 (`rax` is not negative) and
  wrote the buffer the continuation reads;
* the session is starting the request at the CONFIG read 0x4036ab before the clock CALL
  (`prepJoinChecks_of_table`) and nothing up to the reply changes it (`quietMonitor`), so the
  monitor records the buffer as the active attempt's sample at the reply (`recorded`, adapted from
  `Pid1Prov/ForkSampledAttempt.lean`);
* from the reply to the sleep the active index and its sample are kept (`SampleKeep.sampled_along`).

No premise beyond the main proof. With `KillOffset`, `sleepTimespec_of_outputSpill` leaves only the existing
`OutputSpill`. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs
open X86Proofs.Lift X86.UserProcess
open Sub.Pid1OpenSites.Launch

namespace SampleInBufferProof

-- Adapted from the private `retValue` (`Pid1Prov/ForkClockSuccess.lean`).
private theorem retValue {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = 0x40032a) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rax = s.regValue .rax ∧ clockCallerRegisters u = clockCallerRegisters s ∧ u.external = s.external := by
  let m := inv.endpoint.refined.machine
  have gate := m.gateAt sel (ip ▸ by decide) (ip ▸ by decide)
  have site : s.RIP ∈ retGuardRows.map RetGuardRow.pc := by
    have yes : (retGuardRows.map (fun r => r.pc.toNat)).contains 0x40032a = true := by decide +kernel
    obtain ⟨row,member,eq⟩ := List.mem_map.mp (List.elem_iff.mp yes)
    exact List.mem_map.mpr ⟨row,member,(BitVec.toNat_inj.mp eq).trans ip.symm⟩
  obtain ⟨row,_,here⟩ := List.mem_map.mp site
  have pre := row.pre gate here.symm i
  obtain ⟨task,live,_⟩ := m.user sel
  have text_ : ∀ x ∈ codeRange s.RIP [0xc3], x ∈ Img.code := by
    rw [ip]
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x32a 1 <;> decide +kernel
  have fetch := m.fetch sel text_
  obtain ⟨code,low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  obtain ⟨v,ran,_,holds,_⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready (ip ▸ by decide +kernel) i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
    (refusal_of_codeAt s [0xc3] (by decide) code low)
  cases (Step.Result.next.inj (ran.symm.trans step)).1
  exact ⟨holds.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl,
    Prod.ext (holds.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl) (holds.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl),
    (gate_ret_step m sel (ip ▸ by decide) (ip ▸ by decide) (ip ▸ by decide +kernel) step).2.2⟩

-- Adapted from the private `passiveClockState` (`Pid1Prov/ForkClockSuccess.lean`).
private theorem passiveClockState {s tail t} (path : DispatcherPath s tail t)
    (kept : ∀ e ∈ tail, SameProcessView e.before e.after) :
    t.regValue .rax = s.regValue .rax ∧ clockCallerRegisters t = clockCallerRegisters s ∧ timespec t 0x447bb0 = timespec s 0x447bb0 := by
  induction path with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons s d u es rest t step _ _ ih =>
    obtain ⟨reg,pair,sample⟩ := ih (fun e mem => kept e (List.mem_cons_of_mem _ mem))
    have view := kept ⟨s,d,u,es⟩ List.mem_cons_self
    have same : clockCallerRegisters u = clockCallerRegisters {s with external := u.external} := congrArg clockCallerRegisters view.cpu
    exact ⟨reg.trans (congrArg (·.regValue .rax) view.cpu),pair.trans same,sample.trans (Pid1Prov.timespec_sameProcessView view _)⟩

-- Adapted from the private `recorded` (`Pid1Prov/ForkSampledAttempt.lean`).
private theorem recorded {h s w} (inv : Invariant installed h s w) {a u es v}
    (call : KernelData.PendingSyscall s.external pid1)
    (clock : (Edge.mk s (.reply a) u es).call = some ⟨pid1,228,Engine.syscallArguments call.entry.context,some 0⟩)
    (empty : es = []) (arg : (Engine.syscallArguments call.entry.context).arg1 = 1)
    (ptr : (Engine.syscallArguments call.entry.context).arg2 = 0x447bb0)
    (ns : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) (valid : timespec u 0x447bb0 = some v)
    (start : Launch.StartingPost h) :
    ∃ i q, (monAt installed (h ++ [⟨s,.reply a,u,es⟩])).active = some i ∧
      (monAt installed (h ++ [⟨s,.reply a,u,es⟩])).attempts[i]? = some q ∧ q.t = some v := by
  subst es
  obtain ⟨keys,i,phase,ready⟩ := start
  obtain ⟨_,active,q,atQ,_,_,_,_⟩ := Launch.monAt_starting_invariants inv.endpoint.monitor phase
  obtain ⟨_,kept,_,_,_,bad | ⟨actual,read,err | ok⟩⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite ProvableZdr.Gate.Proof.Launch.clock_observe_eq)
      (v := 0) inv (call := call) clock arg ns phase active atQ (ready q atQ)
  · rw [ptr,valid] at bad
    cases bad.1
  · exact (err.1 rfl).elim
  rw [ptr,valid] at read
  cases Option.some.inj read
  refine ⟨i,{q with t := some v, parentFailed := q.setupFailed},kept,?_,rfl⟩
  rw [ok.2.2,Array.getElem?_modify]
  simp only [ite_true,atQ,Option.map_some]

end SampleInBufferProof

open SampleInBufferProof in
/-- `SampleInBuffer`: at PID 1's saved sleep under 0x403849 the clock buffer holds the active
attempt's sample. -/
theorem sampleInBuffer_at : SleepTimespecProof.SampleInBufferAt := by
  intro h s w task entry i q t inv src saved chain act qt
  obtain ⟨pre, eo, mid, vo, split, prior, onO, ipO, sign, sameBuf, isSome, calls⟩ :=
    SleepTimespecProof.sleepOrigin_src inv src saved chain
  obtain ⟨v, someV⟩ := Option.isSome_iff_exists.mp isSome
  have earlier : History.EarlierAt Held pre := fun {p x tl} part =>
    src.past (pre := p) (tail := tl ++ eo :: mid) (by simp [split, part])
  have episode := (Pid1Prov.clockEpisode_at_continuation prior earlier
    ⟨_, Control.activeContext onO.1 onO.2, ipO⟩).2
  obtain ⟨pre1, push, body, ret, tail1, cut, pushPC, pushSel, pushRun, pushCall, pushNsm, solo, entered,
    span, issue, ⟨j, decision⟩, sel, _, afterRet, views⟩ :=
    Pid1Prov.clockInvocation_at_continuation prior episode
  -- The clock reply before the continuation, and its buffer.
  let atRet := pre1 ++ push :: body
  have splitR : pre = atRet ++ ret :: tail1 := by simp [atRet, cut]
  obtain ⟨vr, archR⟩ := prior.prefix atRet.length ret (by simp [splitR])
  have before : Invariant installed atRet ret.before vr := by simpa [splitR] using archR
  obtain ⟨_, inside⟩ := last_segment (e := push) before.reached
  have supply (e : Edge) (mem : e ∈ body) :
      ∃ pre c, Invariant installed pre e.before c ∧ SourceFacts pre e.before := by
    obtain ⟨early, late, part⟩ := List.append_of_mem mem
    let prefixH := pre1 ++ push :: early
    have placed : h = prefixH ++ e :: (late ++ ret :: (tail1 ++ eo :: mid)) := by
      simp [prefixH, split, cut, part]
    obtain ⟨c, priorE⟩ := inv.prefix prefixH.length e (by simp [placed])
    obtain ⟨⟨mi, extra⟩, _⟩ := src.past placed
    exact ⟨prefixH, c, by simpa [placed] using priorE, mi, extra, fun {front x rest} sub =>
      src.past (pre := front) (tail := rest ++ e :: (late ++ ret :: (tail1 ++ eo :: mid)))
        (by simp [placed, sub])⟩
  obtain ⟨_, b, reply, endBody, val, part, quietBefore, observed, result, savedRax, retPC, sample, quiet⟩ :=
    Pid1Prov.clockFrameWithCaller_before_matchedRet inside span supply solo entered issue
  obtain ⟨step, path⟩ := last_segment (e := ret) (splitR ▸ prior.reached)
  obtain ⟨rax, _, ext⟩ := retValue before sel retPC (decision ▸ step)
  obtain ⟨reg, _, clock⟩ := passiveClockState path views
  have eq := reg.trans (rax.trans savedRax)
  have unchanged : timespec ret.after 0x447bb0 = timespec ret.before 0x447bb0 := by
    simp only [timespec, memory, ext]
  have zero : val = 0 := by
    rcases result with ok | bad
    · exact ok
    · rw [eq, bad] at sign; contradiction
  rw [zero] at observed
  have replyT : timespec reply.after 0x447bb0 = some v :=
    (clock.trans (unchanged.trans sample)).symm.trans someV
  -- The session is starting the request at the CONFIG read and up to the reply.
  have whole : h = pre1 ++ push :: (body ++ ret :: (tail1 ++ eo :: mid)) := by simp [split, cut]
  obtain ⟨vp, archP⟩ := inv.prefix pre1.length push (by simp [whole])
  have atPush : Invariant installed pre1 push.before vp := by simpa [whole] using archP
  obtain ⟨preR, read, delay, seen, on, readPC, _, _, loaded⟩ :=
    configReads_at_clockCall atPush (src.past whole).1.2.transfers
      ⟨_, Control.activeContext pushSel.1 pushSel.2, pushPC⟩
  have allEdges : h = preR ++ read :: (delay ++ push :: (body ++ ret :: (tail1 ++ eo :: mid))) := by
    simp [whole, seen]
  obtain ⟨v1, arch1⟩ := inv.prefix preR.length read (by simp [allEdges])
  have atRead : Invariant installed preR read.before v1 := by simpa [allEdges] using arch1
  obtain ⟨⟨mi, extra⟩, _⟩ := src.past allEdges
  have readFacts : SourceFacts preR read.before := ⟨mi, extra, fun {p x tl} eqP =>
    src.past (pre := p) (tail := tl ++ read :: (delay ++ push :: (body ++ ret :: (tail1 ++ eo :: mid))))
      (by simp [allEdges, eqP])⟩
  have starting : Launch.StartingPost preR :=
    (Pid1Prov.prepJoinChecks_of_table (Pid1Prov.prepInv_of_source atRead readFacts) on).1 readPC
  have whole2 : h = (pre1 ++ push :: b) ++ reply :: (endBody ++ ret :: (tail1 ++ eo :: mid)) := by
    simp [whole, part]
  have prefixSplit : pre1 ++ push :: b = preR ++ read :: (delay ++ push :: b) := by simp [seen]
  have valid : (monAt installed (preR ++ read :: (delay ++ push :: b))).valid = true := by
    have all := inv.endpoint.monitor
    rw [whole2, prefixSplit] at all
    exact Launch.monAt_valid_prefix _ _ (reply :: (endBody ++ ret :: (tail1 ++ eo :: mid))) all
  have quietRead (e : Edge) (mem : e ∈ read :: (delay ++ push :: b)) :
      e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
    change e ∈ (read :: delay) ++ push :: b at mem
    rcases List.mem_append.mp mem with early | late
    · exact loaded e early
    · rcases List.mem_cons.mp late with rfl | inner
      · exact ⟨pushCall, pushNsm⟩
      · exact quietBefore e inner
  obtain ⟨session, attempts, _⟩ := Pid1Prov.quietMonitor valid quietRead
  rw [← prefixSplit] at session attempts
  have start : Launch.StartingPost (pre1 ++ push :: b) := by
    obtain ⟨keys, j0, phase, ready⟩ := starting
    refine ⟨keys, j0, ?_, ?_⟩
    · rw [session]; exact phase
    · rw [attempts]; exact ready
  -- The monitor records the buffer at the reply.
  generalize pre1 ++ push :: b = preReply at whole2 start
  obtain ⟨vR, archReply⟩ := inv.prefix preReply.length reply (by simp [whole2])
  have atReply : Invariant installed preReply reply.before vR := by simpa [whole2] using archReply
  obtain ⟨savedR, answers, decisionR, _, arg, ptr, empty, clockCall, ns⟩ := observed
  have edge : reply = ⟨reply.before, .reply answers, reply.after, reply.events⟩ := by
    cases reply; simp_all
  have callSeen : (Edge.mk reply.before (.reply answers) reply.after reply.events).call =
      some ⟨pid1, 228, Engine.syscallArguments savedR.entry.context, some 0⟩ := by
    rw [← edge]; exact clockCall
  obtain ⟨i0, q0, active0, at0, t0⟩ := recorded atReply savedR callSeen empty arg ptr ns replyT start
  rw [← edge] at active0 at0
  -- From the reply to the sleep the active index and its sample are kept.
  have final := SampleKeep.sampled_along (pre := preReply ++ [reply])
    (tail := endBody ++ ret :: (tail1 ++ eo :: mid)) ⟨active0, q0, at0, t0⟩ (by
      intro x mem c callX tid
      rcases List.mem_append.mp mem with e1 | e2
      · rw [(quiet x e1).1] at callX; cases callX
      rcases List.mem_cons.mp e2 with rfl | e3
      · simp [Edge.call, decision] at callX
      rcases List.mem_append.mp e3 with e4 | e5
      · rw [(afterRet x e4).1] at callX; cases callX
      · exact calls x e5 c callX tid)
  have hEq : preReply ++ [reply] ++ (endBody ++ ret :: (tail1 ++ eo :: mid)) = h := by simp [whole2]
  rw [hEq] at final
  obtain ⟨activeF, qF, atF, tF⟩ := final
  obtain ⟨actI, actQ⟩ := act
  rw [actI] at activeF
  cases activeF
  rw [actQ] at atF
  cases atF
  rw [qt] at tF
  cases tF
  rw [sameBuf, someV]

/-- `SleepTimespecAt` with both premises discharged, from the output spill (the main proof proves it:
`Pid1Prov.outputSpill`). -/
theorem sleepTimespecAt_of_outputSpill (spill : Sub.Kept.SlotCalls.OutputSpill) :
    SleepSiteProof.SleepTimespecAt :=
  sleepTimespec_at (killOffsetAtClock_at spill) sampleInBuffer_at

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
