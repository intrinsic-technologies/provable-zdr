import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerHistory
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecCwd

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem gate_of_inside {s tid} (inside : ¬ MarkerHistory.outsideReporter s tid) : childExecutable s tid ≠ some 4 := by
  intro img
  apply inside
  intro t hit
  simpa only [childExecutable,hit,Option.bind_some] using img

/-- Recover the measured caller of this write on either a reply or a retry.
The wrapper table ties its number to the return point, even on the dup arm
whose stack row does not constrain RAX. -/
private theorem saved_write {e : Edge} {c : Call} (call : e.call = some c) (number : c.nr = 1)
    (mi : MachineInv e.before) (other : c.tid ≠ pid1) (gate : childExecutable e.before c.tid ≠ some 4) :
    ∃ r, taskResume? e.before c.tid = some r ∧ r.pending = true ∧ r.pc = 0x400170 ∧
      ((r.ctx.get .rax).setWidth 32).toNat = 1 := by
  have atEntry (entry : SyscallEntry) (wrapper : ChildWrapperEntry entry) (nr : (Engine.syscallNumber entry.context).toNat = 1)
      (saved : taskResume? e.before c.tid = some ⟨true,entry.returnPoint.rip.toNat,entry.context⟩) :
      ∃ r, taskResume? e.before c.tid = some r ∧ r.pending = true ∧ r.pc = 0x400170 ∧
        ((r.ctx.get .rax).setWidth 32).toNat = 1 := by
    obtain ⟨pc,rip,row⟩ := wrapper.row
    have unique : ∀ x ∈ Coverage.syscallRows, x.2 = 1 → x.1 = 0x40016e := by decide +kernel
    have ip : pc = 0x40016e := BitVec.toNat_inj.mp (unique _ row nr)
    refine ⟨_,saved,rfl,by rw [rip,ip]; rfl,?_⟩
    simpa only [Engine.syscallNumber,BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using nr
  cases dec : e.decision with
  | reply answers =>
    obtain ⟨ref,_,nr,_⟩ := Contracts.Attempt.call_reply dec call
    exact atEntry ref.entry (mi.childCalls.gate.pending _ other ref gate) (nr.symm.trans number)
      ((privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) ref)
  | resume tid answers =>
    obtain ⟨who,t,entry,w,hit,blocked,nr,_⟩ := Contracts.Attempt.call_resume dec call
    subst tid
    exact atEntry entry (mi.childCalls.gate.waiting _ _ _ other hit (.inl ⟨w,blocked⟩) gate) (nr.symm.trans number)
      (by simp [taskResume?,hit,blocked])
  | _ => simp [Edge.call,dec] at call

private theorem no_setup_write {e : Edge} {c : Call} {p j} (call : e.call = some c) (nr : c.nr = 1)
    (mi : MachineInv e.before) (other : c.tid ≠ pid1) (inside : ¬ MarkerHistory.outsideReporter e.before c.tid) :
    ¬ Holds rules c.tid p (.setup j) e.before := by
  intro held
  obtain ⟨r,atTask,pending,pc,number⟩ := saved_write call nr mi other (gate_of_inside inside)
  rcases held.1.1 r atTask with ⟨bad,_⟩ | ⟨_,_,_,bad,_⟩ | ⟨_,region⟩
  · simp [pending] at bad
  · simp [pc] at bad
  · rcases region with ⟨bad,_⟩ | ⟨w,member,_,_,_,⟨bad,_⟩ | ⟨_,_,n⟩⟩
    · simp [pending] at bad
    · simp [pending] at bad
    · exact (by decide : ∀ w ∈ postWrappers, w.nr ≠ 1) _ member (n.symm.trans number)

/-- A committed exec can only be issued by a child still on the setup arm. -/
private theorem setup_at_exec {e : Edge} {tid p ph} (mi : MachineInv e.before) (held : Holds rules tid p ph e.before)
    (exec : executed e tid = true) : ∃ j, ph = .setup j := by
  obtain ⟨a,dec⟩ := Quiet.executed_reply exec
  obtain ⟨s,d,u,es⟩ := e
  cases dec
  obtain ⟨ref,_,nr,_,gate⟩ := pending_at_exec mi exec
  let r : Resume := ⟨true,ref.entry.returnPoint.rip.toNat,ref.entry.context⟩
  have saved : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) ref
  cases ph with
  | setup j => exact ⟨j,rfl⟩
  | reporter j =>
    rcases held.1.1.1 r saved with ⟨bad,_⟩ | ⟨wr,mem,_,_,_,⟨bad,_⟩ | ⟨_,_,num⟩⟩
    · cases bad
    · cases bad
    · have n := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.low32_of_number) (n := 59) (by decide) nr
      exact ((by decide : ∀ w ∈ failWrappers, w.nr ≠ 59) _ mem (num.symm.trans n)).elim
  | engine => exact (gate held.2).elim
  | retired => cases held.2.symm.trans (pendingSyscall_lookup ref).2.1
  | engineExit | loaderDeath | killed | reporterExit => cases held.2.symm.trans saved

/-- Every predecessor of a setup row, back to its own birth, was in setup.
In particular no reporter write can occur in that walk. -/
private theorem setup_before {tid p start edges ph s} (walk : Walk rules tid p start edges ph s)
    {j} (setup : ph = .setup j) {e} (mem : e ∈ edges) : ∃ k, Holds rules tid p (.setup k) e.before := by
  induction walk generalizing j with
  | born => cases mem
  | @step tail a b edge prior ran changed held ih =>
    cases setup
    have was : ∃ k, a = .setup k := by
      cases a <;> first | exact ⟨_,rfl⟩ | cases changed
    obtain ⟨k,rfl⟩ := was
    rcases List.mem_append.mp mem with early | last
    · exact ih rfl early
    · cases List.mem_singleton.mp last
      exact ⟨k,prior.last⟩

private theorem mem_after_birth {pre : List Edge} {birth : Edge} {tail earlier write later}
    (cut : pre ++ birth :: tail = earlier ++ write :: later)
    (no : birth ∉ write :: later) : write ∈ tail := by
  induction earlier generalizing pre with
  | nil =>
    have mem : birth ∈ pre ++ birth :: tail := List.mem_append_right pre List.mem_cons_self
    rw [cut] at mem
    exact (no mem).elim
  | cons a remaining ih =>
    cases pre with
    | nil =>
      have eq := (List.cons.inj cut).2
      rw [eq]
      exact List.mem_append_right remaining List.mem_cons_self
    | cons b bs => exact ih (List.cons.inj cut).2

/-- Any later successful exec needs an uninterrupted walk back from setup
to its birth. The earlier marker is in that same walk because the attempt
does not fork again, and the saved write entry rules out a setup row there. -/
theorem no_exec_after_marker {front : List Edge} {write e : Edge} {middle : List Edge} {tid c w}
    (source : Invariant installed ((front ++ [write]) ++ middle) e.before w)
    (track : ChildTrack rules ((front ++ [write]) ++ middle) e.before)
    (mi : MachineInv e.before) (writer : MachineInv write.before) (call : write.call = some c)
    (who : c.tid = tid) (nr : c.nr = 1) (other : tid ≠ pid1) (inside : ¬ MarkerHistory.outsideReporter write.before tid)
    (noFork : ∀ x ∈ write :: middle, ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) :
    executed e tid = false := by
  cases hit : executed e tid with
  | false => rfl
  | true =>
    obtain ⟨answers,dec⟩ := Quiet.executed_reply hit
    obtain ⟨s,d,u,es⟩ := e
    cases dec
    obtain ⟨ref,_,_,_,_⟩ := pending_at_exec mi hit
    obtain ⟨pre,f,tail,p,ph,cut,birth,_,walk⟩ := incarnation track source.endpoint.refined.lifetime.domain other (pendingSyscall_lookup ref).2.1
    obtain ⟨j,stage⟩ := setup_at_exec mi walk.last hit
    have no : f ∉ write :: middle := by
      intro mem
      obtain ⟨_,_,⟨args,seen⟩,_⟩ := birth
      exact noFork f mem _ _ seen rfl rfl rfl
    have member := mem_after_birth (earlier := front) (by simpa only [List.append_assoc,List.singleton_append] using cut.symm) no
    obtain ⟨k,held⟩ := setup_before walk stage member
    cases who
    exact (no_setup_write call nr writer other inside held).elim

private theorem invariant_before {h : List Edge} {last w pre x tail}
    (inv : Invariant installed h last w) (cut : h = pre ++ x :: tail) :
    ∃ v, Invariant installed pre x.before v := by
  obtain ⟨v,atX⟩ := inv.prefix pre.length x (by simp [cut])
  exact ⟨v,by simpa only [cut,List.take_left] using atX⟩

/-- In the physical attempt history every edge following the reporter's
successful scalar write lacks an exec. The proof inspects the genuine
selected walk of any putative later caller, independent of retirement. -/
theorem marked_suffix_excludes_exec {front suffix rest : List Edge} {fork : Edge} {last w tid status}
    (inv : Invariant installed (front ++ fork :: (suffix ++ rest)) last w)
    (track : ∀ {h s v}, Invariant installed h s v → ChildTrack rules h s)
    (machine : ∀ {h s v}, Invariant installed h s v → MachineInv s) (other : tid ≠ pid1)
    (noFork : ∀ x ∈ suffix, ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (inside : ∀ k x, suffix[k]? = some x → Contracts.Attempt.preExecObservation tid status x = some .markerWritten →
      ¬ MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix k) tid)
    {pre write post} (cut : suffix = pre ++ write :: post)
    (record : Contracts.Attempt.preExecObservation tid status write = some .markerWritten) :
    ∀ e ∈ post, executed e tid = false := by
  have atWrite : suffix[pre.length]? = some write := by simp [cut]
  obtain ⟨call,_,seen,who,one,_,_,_,_⟩ := ChildPremises.marker_write_call record
  have held := inside pre.length write atWrite record
  rw [(MarkerHistory.stateAt_read (CallSetup.last_segment inv.reached).2 atWrite).1] at held
  let start := (front ++ [fork]) ++ pre
  have writerCut : front ++ fork :: (suffix ++ rest) = start ++ write :: (post ++ rest) := by simp [start,cut,List.append_assoc]
  obtain ⟨_,writerInv⟩ := invariant_before inv writerCut
  intro e member
  obtain ⟨middle,after,eq⟩ := List.append_of_mem member
  have execCut : front ++ fork :: (suffix ++ rest) = ((start ++ [write]) ++ middle) ++ e :: (after ++ rest) := by
    simp [start,cut,eq,List.append_assoc]
  obtain ⟨_,execInv⟩ := invariant_before inv execCut
  apply no_exec_after_marker execInv (track execInv) (machine execInv) (machine writerInv) seen who one other held
  intro x inRange
  apply noFork x
  rw [cut,eq]
  apply List.mem_append_right
  rcases List.mem_cons.mp inRange with rfl | mem
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ mem)

end ProvableZdr.Gate.Proof.Extra.ChildTrack
