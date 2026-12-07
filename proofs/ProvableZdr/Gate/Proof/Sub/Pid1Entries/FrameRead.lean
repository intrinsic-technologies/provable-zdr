import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameWait
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadEdgeCore
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadEntryFacts
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel
import ProvableZdr.Gate.Contracts.Wire.ReadCallClassification

namespace ProvableZdr.Gate.Proof.Pid1Entries.FrameBoundary
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Contracts Contracts.Wire
open LinuxUser.Syscalls LinuxUser.Syscalls.Files ReadParts

abbrev HeaderRsp (h : List Edge) : Prop := ∀ {pre post : List Edge} {issued : Edge},
  h = pre ++ issued :: post → Control.selected issued.before → issued.before.RIP.toNat = 0x400b79 →
  (issued.before.regValue .rsp).toNat = 0x44bfa0

private theorem buffer {h s w d u es c} (rsp : HeaderRsp h) (inv : Invariant installed h s w)
    (site : siteAt h s = .readFrame) (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 0) :
    0 < c.args.arg3.toNat ∧ (∀ i < c.args.arg3.toNat, Pid1BssAddress (c.args.arg2.toNat + i)) ∧
    (c.args.arg2.toNat + c.args.arg3.toNat ≤ 0x44bfb0 ∨
      (0x4510c0 ≤ c.args.arg2.toNat ∧ c.args.arg2.toNat + c.args.arg3.toNat ≤ 0x5510d0)) := by
  have hist := nonempty_at_wire_site inv (by rw [site]; decide)
  obtain ⟨pre, issued, p, base, copied, ch, last, pc, cursor, _, baseEq, arg2Eq, arg3Eq⟩ :=
    (inv.endpoint.refined.wire hist).reading d u es c site call pid nr
  have rem := cursor.remaining
  rw [arg2Eq, arg3Eq]
  cases p with
  | header =>
    obtain ⟨rest, split, user, _⟩ := last
    have r := rsp split user pc
    obtain rfl : base = (issued.before.regValue .rsp).toNat + 8 := baseEq
    simp only [ReadPart.capacity] at rem ⊢
    rw [r]
    exact ⟨by omega, fun i hi => ⟨by omega, by omega⟩, .inl (by omega)⟩
  | body t n =>
    obtain ⟨ok, _⟩ := cursor.header t n rfl
    have bound := accepted_length_le ok
    obtain rfl : base = 0x4510c0 := baseEq
    simp only [ReadPart.capacity] at rem ⊢
    exact ⟨by omega, fun i hi => ⟨by omega, by omega⟩, .inr ⟨by omega, by omega⟩⟩

private theorem resume_outcome {h s w answers u es c} (waits : Waits h s)
    (inv : Invariant installed h s w) (mi : MachineInv s) (site : siteAt h s = .readFrame)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ReadOutcome ⟨s,.resume pid1 answers,u,es⟩ c := by
  obtain ⟨_,task,entry,wait,found,phase,number,arguments,observed⟩ := Attempt.call_resume rfl call
  have zero : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
  have known := waits site found phase zero
  obtain ⟨file, flags, shape⟩ := known.scalar
  have range := known.range
  have held := readWaitDescriptorRetained_of_fds inv mi site found (shape ▸ phase) zero
  rw [← arguments] at shape range
  let args := Syscalls.Files.Read.Arguments.decode c.args
  let it := Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount)
  have blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))) := shape ▸ phase
  obtain ⟨empty,observedPost⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Wire.ReadCallClassification
      ProvableZdr.Gate.Contracts.Wire.read_resume_successor) inv mi site step call pid nr found blocked (args := args) rfl range held
  obtain ⟨t,lookup,saved | ⟨v,parked,bound,pages⟩⟩ := observedPost
  · apply ReadOutcome.waiting _ empty
    simpa [Attempt.callValue,lookup,saved] using observed
  · have result : c.result = some v.toInt := by simpa [Attempt.callValue,lookup,parked,Attempt.complete_rax] using observed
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

/-- The executable read handler supplies the session observation, control and the BSS frame
for this edge. The retry uses the iterator carried for this source. -/
private theorem read_effect {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (rsp : HeaderRsp h) (waits : Waits h s) (site : siteAt h s = .readFrame)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 0) :
    ReadOutcome ⟨s,d,u,es⟩ c ∧ ReadControl u ∧
    Receive.ReadBssRel c.args.arg2.toNat c.args.arg3.toNat s.external u.external := by
  obtain ⟨positive, inBss, _⟩ := buffer rsp inv site call pid nr
  rcases c with ⟨ctid, cnr, cargs, cres⟩
  dsimp only at pid nr positive inBss ⊢
  subst pid
  subst nr
  have domain := inv.endpoint.refined.lifetime.domain
  cases d with
  | reply a =>
    obtain ⟨ref, _, number, _, _⟩ := Contracts.Attempt.call_reply rfl call
    obtain ⟨found, phase, current⟩ := Contracts.Attempt.ref_task ref
    obtain ⟨rel, _, _, _, result⟩ :=
      read_reply_bss_rel inv mi site current found phase domain step call rfl rfl inBss
    refine ⟨read_reply_classified inv site step call rfl rfl, ?_, rel.bss⟩
    have zero : (Engine.syscallNumber ref.entry.context).toNat = 0 := number.symm
    rcases result with ⟨v, sel, rip, rax, _⟩ | ⟨t, wait, lookup, blocked, away, _⟩
    · exact .returned (.live sel (rip.trans (read_return_pc (mi.pid1Ctx.pending found phase) zero)) rax)
    · exact .blocked (fun cur => by rw [away] at cur; cases cur) lookup blocked zero
  | resume tid a =>
    obtain ⟨owner, task, entry, wait, found, phase, number, arguments, _⟩ :=
      Contracts.Attempt.call_resume rfl call
    dsimp only at owner number arguments
    subst owner
    have zeroNat := number.symm
    have zero : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq zeroNat
    have known := waits site found phase zero
    obtain ⟨file, flags, shape⟩ := known.scalar
    let args := Read.Arguments.decode (Engine.syscallArguments entry.context)
    let it := Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount)
    have blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))) := shape ▸ phase
    have away := read_blocked_not_current
      mi found phase
    have ranges : ∀ j < args.count.toNat, Pid1BssAddress (args.buffer.toNat + j) := by
      change ∀ j < (Engine.syscallArguments entry.context).arg3.toNat,
        Pid1BssAddress ((Engine.syscallArguments entry.context).arg2.toNat + j)
      rwa [← arguments]
    have start : Pid1BssAddress args.buffer.toNat := by
      apply Nat.add_zero args.buffer.toNat ▸ ranges 0
      change 0 < (Engine.syscallArguments entry.context).arg3.toNat
      rwa [← arguments]
    obtain ⟨rel, _, _, cur, _, state⟩ := read_resume_bss_rel (args := args) (it := it) inv mi site
      found blocked away zero domain rfl rfl start ranges step
    refine ⟨resume_outcome waits inv mi site step call rfl rfl, ?_, ?_⟩
    · have free : u.external.current ≠ some pid1 := cur ▸ away
      rcases state with ⟨t, atT, again⟩ | ⟨t, v, atT, parked⟩
      · exact .blocked free atT again zeroNat
      · refine .returned (value := (entry.complete v).get .rax) (.parked free atT parked ?_ rfl)
        change (entry.complete v).RIP = 0x4000d0
        exact read_return_pc (mi.pid1Ctx.blocked found phase) zeroNat
    · rw [arguments]
      exact rel.bss
  | _ => cases call

theorem read_edge_at {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (rsp : HeaderRsp h) (waits : Waits h s) (step : Engine.step P s d = .next u es) :
    ReadEdgeAt h s d u es := by
  refine readEdgeAt_of inv mi step (fun site call pid nr => (read_effect inv mi rsp waits site step call pid nr).1)
    (fun site call pid nr => (read_effect inv mi rsp waits site step call pid nr).2.2.nsmRequests)
    (fun site call pid nr => (read_effect inv mi rsp waits site step call pid nr).2.1) ?_
    (fun site => buffer rsp inv site) rsp
  intro c site call pid nr
  have rel := (read_effect inv mi rsp waits site step call pid nr).2.2
  exact ⟨fun a range outside => rel.bssOutside a range (fun i hi => by rcases outside with lo | hi'; all_goals omega),
    fun off apart => rel.modelFileReady (fun i hi j hj => by rcases apart with lo | hi'; all_goals omega)⟩

end ProvableZdr.Gate.Proof.Pid1Entries.FrameBoundary
