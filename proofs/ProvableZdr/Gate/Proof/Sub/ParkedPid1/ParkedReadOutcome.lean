import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedReturnCall
import ProvableZdr.Gate.Contracts.Wire.ReadWaitFrame
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv
import ProvableZdr.Gate.Proof.Machine.Pid1Calls
import ProvableZdr.Gate.Contracts.Wire.ReadCallClassification
import ProvableZdr.Gate.Proof.ReadOutcome

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs Contracts.Wire
open LinuxUser.Syscalls

/-- An edge that did not issue or retry the parent's read keeps the original blocked
iterator. On a child reply the boot SIGCHLD disposition rules out wait retirement. -/
private theorem passive_read_wait {h s w d u es t entry wait} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (found : u.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (zero : Engine.syscallNumber entry.context = 0)
    (miss : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 0) :
    ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait := by
  have mi := src.machine
  have of_phase (kept : (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase) :
      ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait :=
    Option.map_eq_some_iff.mp (kept.symm.trans (by rw [found,Option.map_some,phase]))
  cases d with
  | run i => exact Coverage.WaitsKept.run mi step _ _ _ ⟨_,found,phase⟩
  | schedule tid => exact (KernelFrame.schedule mi step).rows.waits _ _ _ ⟨_,found,phase⟩
  | network id event =>
    obtain ⟨tasks,_,_,_⟩ := network_child_tables step
    exact ⟨t,by simpa only [KernelData.task?,tasks] using found,phase⟩
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted mi step).elim
  | reply a =>
    by_cases current : s.external.current = some pid1
    · obtain ⟨c,call,pid,nr⟩ := blocked_read_parent_reply mi current (Pid1Phase.reply inv mi step) found phase zero
      exact (miss c call pid nr).elim
    · let handlers : Extra.KernelStop.Wait4Handler.All := Extra.KernelStop.Wait4Handler.native_handlers
      apply of_phase
      exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryEdges
        ProvableZdr.Gate.Proof.Extra.KernelStop.peer_reply_phase) handlers inv src
        (Extra.KernelStop.wait4_history_of_handlers handlers inv src).1 current step
  | resume tid a =>
    by_cases who : tid = pid1
    · subst tid
      obtain ⟨c,call,pid,nr⟩ := blocked_read_parent_resume (Pid1Phase.resume inv mi step) step found phase zero
      exact (miss c call pid nr).elim
    · exact of_phase (Extra.KernelStop.PeerWait.resume_phase mi who step)

private def CheckedReads (h : List Edge) (s : KernelState) : Prop :=
  ∀ {t entry wait}, siteAt h s = .readFrame → s.external.task? pid1 = some t →
    t.phase = .blocked entry wait → Engine.syscallNumber entry.context = 0 →
    CheckedReadWait (Syscalls.Files.Read.Arguments.decode (Engine.syscallArguments entry.context)) wait

private theorem checked_read_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    CheckedReads h s := by
  refine fun {t entry wait} => SourceFacts.carried (X := CheckedReads) ?_ ?_ inv src (t := t) (entry := entry) (wait := wait)
  · intro b s _ loaded t entry wait _ found phase _
    obtain ⟨task,lookup,user⟩ := (boot_pid1_process loaded).2
    cases Option.some.inj (lookup.symm.trans found)
    cases user.symm.trans phase
  · intro h s w d u es source facts ih step t entry wait site found phase zero
    let e := Edge.mk s d u es
    have clear : enterSite u = none := by simp [enterSite,found,phase,Task.Phase.isUser]
    have before : siteAt h s = .readFrame := by simpa [siteAt,clear,List.foldl_append] using site
    by_cases observed : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0
    · obtain ⟨c,call,pid,nr⟩ := observed
      cases d with
      | reply a => exact read_reply_block_iterator source before step call pid nr found phase
      | resume tid a =>
        obtain ⟨who,prior,en,old,lookup,blocked,num,_,_⟩ := Contracts.Attempt.call_resume rfl call
        cases who.symm.trans pid
        have read : Engine.syscallNumber en.context = 0 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
        have first := ih before lookup blocked read
        obtain ⟨rfl,rfl⟩ := read_reblock_iterator source facts.machine before step call pid nr lookup blocked
          read first readWaitDescriptorRetained_of_fds found phase
        exact first
      | _ => cases call
    · obtain ⟨_,lookup,old⟩ := passive_read_wait source facts step found phase zero
        (fun c got who nr => observed ⟨c,got,who,nr⟩)
      exact ih before lookup old zero

/-- Classify the observed read with this source's iterator archive, for both positive
and error returns and for a receiver which blocks again. -/
theorem readOutcome_of_source {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ReadOutcome ⟨s,d,u,es⟩ c := by
  have mi := src.machine
  cases d with
  | reply a => exact read_reply_classified inv site step call pid nr
  | resume tid a =>
    obtain ⟨who,_⟩ := Contracts.Attempt.call_resume rfl call
    cases who.symm.trans pid
    obtain ⟨_,task,entry,wait,found,phase,number,arguments,observed⟩ := Contracts.Attempt.call_resume rfl call
    have zero : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
    have checked := checked_read_at inv src site found phase zero
    obtain ⟨file,flags,shape⟩ := checked.scalar
    have range := checked.range
    have held := readWaitDescriptorRetained_of_fds inv mi site found (shape ▸ phase) zero
    rw [← arguments] at shape range
    let args := Syscalls.Files.Read.Arguments.decode c.args
    let it := Socket.Stream.scalar file flags args.buffer (min args.count.toNat Syscalls.Files.maxRwCount)
    have blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))) := shape ▸ phase
    obtain ⟨empty,observedPost⟩ :=
      (privconst% ProvableZdr.Gate.Contracts.Wire.ReadCallClassification
        ProvableZdr.Gate.Contracts.Wire.read_resume_successor) inv mi site step call pid nr found blocked (args := args) rfl range held
    obtain ⟨t,lookup,saved | ⟨v,parked,bound,pages⟩⟩ := observedPost
    · apply ReadOutcome.waiting _ empty
      simpa [Contracts.Attempt.callValue,lookup,saved] using observed
    · have result : c.result = some v.toInt := by simpa [Contracts.Attempt.callValue,lookup,parked,Contracts.Attempt.complete_rax] using observed
      by_cases pos : 0 < v.toInt
      · change v.toInt.toNat ≤ c.args.arg3.toNat at bound
        change c.args.arg2.toNat + c.args.arg3.toNat ≤ _ at range
        obtain ⟨sp,mapped,_⟩ := pages 0 (by omega)
        obtain ⟨bs,copy,size⟩ := memory_of_readable_pages (a := c.args.arg2.toNat) (n := v.toInt.toNat) lookup mapped (by
          intro i hi
          obtain ⟨sp',other,read⟩ := pages i hi
          cases Option.some.inj (other.symm.trans mapped)
          exact ⟨by unfold AddressSpace.isUserAddress; simp only [decide_eq_true_eq]; omega,read⟩)
        apply ReadOutcome.data result pos _ size (size ▸ bound) empty
        simpa [returnedBytes,result,pid,show 0 ≤ v.toInt by omega,guard] using copy
      · exact .ended result (by omega) empty
  | _ => cases call

/-- A `read` (number 0) write bound for one predicate, from the range bound of another and the
buffer's avoidance of the first. -/
private theorem read_write_bounds {P Q : Nat → Prop} {k : KernelData} {nr : BitVec 64}
    {raw : Syscalls.RawArguments} (zero : nr.toNat = 0)
    (old : AvoidRel.SyscallWriteDisjoint P k nr raw)
    (avoid : ∀ i < raw.arg3.toNat, ¬ Q (raw.arg2.toNat + i)) :
    AvoidRel.SyscallWriteDisjoint Q k nr raw := by
  unfold AvoidRel.SyscallWriteDisjoint at old ⊢
  rw [zero] at old ⊢
  exact ⟨old.1, avoid⟩

/-- The installed read touches the requested BSS slice, using its archived write bounds. -/
theorem readBss_of_source {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (_site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ∀ a, Pid1BssAddress a → (a < c.args.arg2.toNat ∨ c.args.arg2.toNat + c.args.arg3.toNat ≤ a) →
      Control.gateByte u a = Control.gateByte s a := by
  rcases c with ⟨ctid, cnr, cargs, cres⟩
  dsimp only at pid nr ⊢
  subst pid
  subst nr
  have mi := src.machine
  have pk := src.extra.prefixData src.machine
  let Q : Nat → Prop := fun a => ∀ i < cargs.arg3.toNat, a ≠ cargs.arg2.toNat + i
  have own : ∀ i < cargs.arg3.toNat, ¬ Q (cargs.arg2.toNat + i) := fun i hi q => q i hi rfl
  obtain ⟨rel, _⟩ := avoidRel_nonPid1Run (Q := Q) pk src.extra.noKvmDevice src.machine
    (fun i hd _ => by subst hd; simp [Edge.call] at call)
    (fun answers ref hd _ pend => by
      subst hd
      obtain ⟨ref', pend', nr', args', _⟩ := Contracts.Attempt.call_reply rfl call
      have same : ref = ref' := Option.some.inj (pend.symm.trans pend')
      subst same
      obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task ref
      have bound := src.extra.pid1Calls.pending ref.task ref.entry found phase
      dsimp only at nr' args'
      rw [args'] at own
      exact read_write_bounds nr'.symm bound own)
    (fun answers task entry wait hd found phase => by
      subst hd
      obtain ⟨_, task', entry', wait', found', phase', nr', args', _⟩ :=
        Contracts.Attempt.call_resume rfl call
      obtain rfl := Option.some.inj (found.symm.trans found')
      obtain ⟨rfl, rfl⟩ := Task.Phase.blocked.inj (phase.symm.trans phase')
      have bound := Pid1Calls.blocked_bounds inv mi src.past task entry wait found phase
      dsimp only at nr' args'
      rw [args'] at own
      exact src.extra.stop.pid1_blocked_write_disjoint found phase
        (read_write_bounds nr'.symm bound own))
    step
  intro a range outside
  have q : Q a := by
    intro i hi eq
    omega
  exact rel.bytes pk a range q

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
