import ProvableZdr.Gate.Proof.Pid1Prov.ClockReply
import ProvableZdr.Gate.Proof.Pid1Prov.ClockReplyTail
import ProvableZdr.Gate.Census.Prov.ClockArithmetic

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs X86Proofs.Lift X86.UserProcess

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

private theorem passiveClockState {s tail t} (path : DispatcherPath s tail t)
    (kept : ∀ e ∈ tail, SameProcessView e.before e.after) :
    t.regValue .rax = s.regValue .rax ∧ clockCallerRegisters t = clockCallerRegisters s ∧ timespec t 0x447bb0 = timespec s 0x447bb0 := by
  induction path with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons s d u es rest t step _ _ ih =>
    obtain ⟨reg,pair,sample⟩ := ih (fun e mem => kept e (List.mem_cons_of_mem _ mem))
    have view := kept ⟨s,d,u,es⟩ List.mem_cons_self
    have same : clockCallerRegisters u = clockCallerRegisters {s with external := u.external} := congrArg clockCallerRegisters view.cpu
    exact ⟨reg.trans (congrArg (·.regValue .rax) view.cpu),pair.trans same,sample.trans (timespec_sameProcessView view _)⟩

/-- The machine's signed limit and the monitor deadlines when the sampled
invocation used the release's configured reply offset. -/
structure ClockDeadline (s : KernelState) (t : Nat) : Prop where
  within : (t : Int) + (s.regValue .rbp).toInt * 1000000 < 2^63
  configured : s.regValue .rbp = 500200 → requestDeadlines t 500000 =
    some (t+499700000000,t+500200000000)

private theorem sampleEpisode_at_pendingFork {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ front e last val, h = front ++ e :: last ∧ ClockEpisode front ∧ e.before.RIP = 0x4036e0 ∧
      (e.before.regValue .r13).extractLsb' 0 8 = 0 ∧ (e.before.regValue .rax).msb = false ∧
      timespec e.before 0x447bb0 = some val ∧ ClockDeadline e.before val ∧
      ∀ x ∈ e :: last, x.call = none ∧ x.after.external.drivers.nsmRequests = x.before.external.drivers.nsmRequests := by
  obtain ⟨pre,caller,rest,cut,selected,pc,quiet⟩ := forkCaller_at_pendingFork inv src pending nr
  obtain ⟨v,archived⟩ := inv.prefix pre.length caller (by simp [cut])
  have atCaller : Invariant installed pre caller.before v := by simpa [cut] using archived
  obtain ⟨⟨_,extra⟩,_⟩ := src.past cut
  obtain ⟨start,val,⟨front,e,mid,split,was,on,ip,post⟩,prep,sign,sample,limited,bounds⟩ :=
    checkedDeadline_at_forkCall atCaller extra.transfers ⟨_,Control.activeContext selected.1 selected.2,pc⟩
  subst start
  have whole : h = front ++ e :: (mid ++ caller :: rest) := by simp [cut,split]
  obtain ⟨v,arch⟩ := inv.prefix front.length e (by simp [whole])
  have before : Invariant installed front e.before v := by simpa [whole] using arch
  have earlier : History.EarlierAt Held front := fun {p x t} part =>
    src.past (pre := p) (tail := t ++ e :: (mid ++ caller :: rest)) (by simp [whole,part])
  refine ⟨front,e,mid ++ caller :: rest,val,whole,
    (clockEpisode_at_continuation before earlier ⟨_,Control.activeContext on.1 on.2,ip⟩).2,
    ip,prep,sign,sample,⟨limited,bounds⟩,?_⟩
  intro x mem
  change x ∈ (e :: mid) ++ caller :: rest at mem
  exact (List.mem_append.mp mem).elim (post x) (quiet x)

/-- The monitor cannot change between this measured clock CALL and the source of
its reply. The full history can recover the invariant at this particular CALL. -/
def ClockPreparationPrefix (h : List Edge) : Prop :=
  ∃ pre push mid, h = pre ++ push :: mid ∧ Control.selected push.before ∧ push.before.RIP = 0x4036db ∧
    (∃ i, push.decision = .run i) ∧ ∀ e ∈ push :: mid, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests

/-- The clock wrapper preserves the preparation flag and configured deadline offset of
this specific CALL, including over the Linux reply and the matched return. -/
def ClockPreparationCaller (h : List Edge) (returned : KernelState) : Prop :=
  ∃ pre push mid, h = pre ++ push :: mid ∧ Control.selected push.before ∧ push.before.RIP = 0x4036db ∧
    (∃ i, push.decision = .run i) ∧ clockCallerRegisters returned = clockCallerRegisters push.before ∧
    ∀ e ∈ push :: mid, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests

theorem ClockPreparationCaller.prefix {h returned} (caller : ClockPreparationCaller h returned) : ClockPreparationPrefix h := by
  obtain ⟨pre,push,mid,split,on,pc,run,_,quiet⟩ := caller
  exact ⟨pre,push,mid,split,on,pc,run,quiet⟩

/-- The preceding observed CLOCK_MONOTONIC call actually returned zero. Every following
edge up to this pending fork leaves both the syscall observation and NSM requests silent. -/
theorem clockDeadlineFromCaller_at_pendingFork {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ pre reply middle, ∃ (origin : Edge), ∃ last val, h = pre ++ reply :: (middle ++ origin :: last) ∧
      ClockPreparationCaller pre origin.before ∧ ClockReplyValue reply 0 ∧ origin.before.RIP = 0x4036e0 ∧
      (origin.before.regValue .r13).extractLsb' 0 8 = 0 ∧
      timespec origin.before 0x447bb0 = some val ∧ timespec reply.after 0x447bb0 = some val ∧ ClockDeadline origin.before val ∧
      ∀ e ∈ middle ++ origin :: last, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
  obtain ⟨front,origin,last,time,overall,episode,originPC,prep,nonnegative,valid,deadline,postClock⟩ := sampleEpisode_at_pendingFork inv src pending nr
  obtain ⟨v,arch⟩ := inv.prefix front.length origin (by simp [overall])
  have start : Invariant installed front origin.before v := by simpa [overall] using arch
  obtain ⟨pre,push,body,ret,tail,cut,pushPC,pushSel,pushRun,pushCall,pushNsm,solo,entered,span,issue,⟨i,decision⟩,sel,_,afterRet,views⟩ :=
    clockInvocation_at_continuation start episode
  let atRet := pre ++ push :: body
  have split : front = atRet ++ ret :: tail := by simp [atRet,cut]
  obtain ⟨v,arch⟩ := start.prefix atRet.length ret (by simp [split])
  have before : Invariant installed atRet ret.before v := by simpa [split] using arch
  obtain ⟨pushStep,inside⟩ := last_segment (e := push) before.reached
  have pushRegs : clockCallerRegisters push.after = clockCallerRegisters push.before := by
    obtain ⟨v,arch⟩ := start.prefix pre.length push (by simp [cut])
    have prior : Invariant installed pre push.before v := by simpa [cut] using arch
    obtain ⟨j,chosen⟩ := pushRun
    have callLen : gateCallLength push.before.RIP.toNat = some 5 := by rw [pushPC]; decide +kernel
    obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length callLen
    have same := row.register prior.endpoint.refined.machine pushSel ip (chosen ▸ pushStep)
    exact Prod.ext (same 13 (by decide)) (same 5 (by decide))
  have supply (e : Edge) (mem : e ∈ body) : ∃ pre c, Invariant installed pre e.before c ∧ SourceFacts pre e.before := by
    obtain ⟨early,late,part⟩ := List.append_of_mem mem
    let prefixH := pre ++ push :: early
    have placed : h = prefixH ++ e :: (late ++ ret :: (tail ++ origin :: last)) := by simp [prefixH,overall,cut,part]
    obtain ⟨c,prior⟩ := inv.prefix prefixH.length e (by simp [placed])
    obtain ⟨⟨mi,extra⟩,_⟩ := src.past placed
    exact ⟨prefixH,c,by simpa [placed] using prior,mi,extra,fun {front x rest} sub =>
      src.past (pre := front) (tail := rest ++ e :: (late ++ ret :: (tail ++ origin :: last))) (by simp [placed,sub])⟩
  obtain ⟨bodyRegs,b,reply,endBody,val,part,quietBefore,observed,result,saved,retPC,sample,quiet⟩ :=
    clockFrameWithCaller_before_matchedRet inside span supply solo entered issue
  obtain ⟨step,path⟩ := last_segment (e := ret) (split ▸ start.reached)
  obtain ⟨rax,retRegs,ext⟩ := retValue before sel retPC (decision ▸ step)
  obtain ⟨reg,passive,clock⟩ := passiveClockState path views
  have eq := reg.trans (rax.trans saved)
  have unchanged : timespec ret.after 0x447bb0 = timespec ret.before 0x447bb0 := by
    simp only [timespec,memory,ext]
  have zero : val = 0 := by
    rcases result with ok | bad
    · exact ok
    · rw [eq,bad] at nonnegative; contradiction
  rw [zero] at observed
  have prepPrefix : ClockPreparationCaller (pre ++ push :: b) origin.before :=
    ⟨pre,push,b,rfl,pushSel,pushPC,pushRun,passive.trans (retRegs.trans (bodyRegs.trans pushRegs)),fun e mem =>
      (List.mem_cons.mp mem).elim (fun eq => eq ▸ ⟨pushCall,pushNsm⟩) (quietBefore e)⟩
  refine ⟨pre ++ push :: b,reply,endBody ++ ret :: tail,origin,last,time,by simp [overall,cut,part],prepPrefix,observed,
    originPC,prep,valid,(clock.trans (unchanged.trans sample)).symm.trans valid,deadline,?_⟩
  intro e mem
  simp only [List.append_assoc,List.cons_append] at mem
  rcases List.mem_append.mp mem with inner | later
  · exact quiet _ inner
  rcases List.mem_cons.mp later with rfl | later
  · exact ⟨by change (Edge.mk e.before e.decision e.after e.events).call = none; rw [decision]; rfl,congrArg (fun k : KernelData => k.drivers.nsmRequests) ext⟩
  exact (List.mem_append.mp later).elim (afterRet e) (postClock e)

/-- The successful clock and signed deadline bounds on the same visit to the caller. -/
theorem clockDeadline_at_pendingFork {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ pre reply middle, ∃ (origin : Edge), ∃ last val, h = pre ++ reply :: (middle ++ origin :: last) ∧
      ClockPreparationPrefix pre ∧ ClockReplyValue reply 0 ∧ origin.before.RIP = 0x4036e0 ∧
      (origin.before.regValue .r13).extractLsb' 0 8 = 0 ∧
      timespec origin.before 0x447bb0 = some val ∧ timespec reply.after 0x447bb0 = some val ∧ ClockDeadline origin.before val ∧
      ∀ e ∈ middle ++ origin :: last, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
  obtain ⟨pre,r,mid,e,tail,v,cut,caller,rest⟩ := clockDeadlineFromCaller_at_pendingFork inv src pending nr
  exact ⟨pre,r,mid,e,tail,v,cut,caller.prefix,rest⟩

/-- The measured CALL and its successful sample, with the quiet prefix and suffix. -/
theorem preparedClockSample_at_pendingFork {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ pre reply middle, ∃ (origin : Edge), ∃ last val, h = pre ++ reply :: (middle ++ origin :: last) ∧
      ClockPreparationPrefix pre ∧ ClockReplyValue reply 0 ∧ origin.before.RIP = 0x4036e0 ∧
      (origin.before.regValue .r13).extractLsb' 0 8 = 0 ∧
      timespec origin.before 0x447bb0 = some val ∧ timespec reply.after 0x447bb0 = some val ∧
      ∀ e ∈ middle ++ origin :: last, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
  obtain ⟨pre,r,mid,e,tail,v,cut,prep,val,pc,ok,checked,sample,_,quiet⟩ :=
    clockDeadline_at_pendingFork inv src pending nr
  exact ⟨pre,r,mid,e,tail,v,cut,prep,val,pc,ok,checked,sample,quiet⟩

end ProvableZdr.Gate.Proof.Pid1Prov
