import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Growth
import ProvableZdr.Gate.Contracts.Boot.Replies

/-! A zombie retry consumes the nine usage counters and possibly a core-dump
answer before attempting the status store. These reads change only the packet. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Attempt (readUsage_def statusWord_def doWait_def)

/-- Ordinary answer decoding can reject only a missing or malformed answer. -/
def packetError (why : Stop) : Prop := why = .input .missing ∨ why = .input .invalid

theorem packetError.quiet {why} (p : packetError why) : Boot.QuietStop why := by
  rcases p with rfl | rfl <;> exact .input _

private def packet {α : Type} (a : SysM α) : Prop :=
  ∀ c, match a.run c with
    | .ok (_, last) => last = {c with answers := last.answers}
    | .error why => packetError why

private theorem packet_bind {α β} {a : SysM α} {f : α → SysM β}
    (left : packet a) (right : ∀ x, packet (f x)) : packet (a >>= f) := by
  intro c
  rw [StateT.run_bind]
  simp only [bind, Except.bind]
  cases before : a.run c with
  | error why => have h := left c; rw [before] at h; exact h
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    have same := left c
    rw [before] at same
    have tail := right x mid
    dsimp only
    cases after : (f x).run mid with
    | error why => rw [after] at tail; exact tail
    | ok pair =>
      obtain ⟨y,last⟩ := pair
      rw [after] at tail
      exact tail.trans (congrArg (fun k : Context => {k with answers := last.answers}) same)

private theorem packet_pure {α : Type} (x : α) : packet (pure x) := fun _ => rfl
private theorem packet_invalid {α : Type} : packet (throw (Stop.input .invalid) : SysM α) :=
  fun _ => Or.inr rfl

private theorem packet_answer : packet readAnswer := by
  intro c
  cases xs : c.answers <;> simp [readAnswer, xs, StateT.run, bind, StateT.bind, Except.bind,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, pure, StateT.pure,
    Except.pure, throw, throwThe, MonadExceptOf.throw] <;> first | rfl | exact Or.inl rfl

private theorem usage_packet : packet (LinuxUser.Syscalls.Wait4.UsageChoice.read) := by
  rw [readUsage_def]
  have counter : packet (do
      let .value n ← Syscalls.readAnswer | MonadExcept.throw (Stop.input .invalid)
      if n ≥ 2^64 then MonadExcept.throw (Stop.input .invalid)
      return BitVec.ofNat 64 n : SysM (BitVec 64)) := by
    apply packet_bind packet_answer
    intro answer
    cases answer <;> dsimp only <;> try apply packet_invalid
    split <;> first | apply packet_invalid | apply packet_pure
  repeat (apply packet_bind counter; intro)
  exact packet_pure _

private theorem dump_packet : packet LinuxUser.Syscalls.Wait4.DumpChoice.read := by
  unfold LinuxUser.Syscalls.Wait4.DumpChoice.read
  apply packet_bind packet_answer
  intro a
  cases a <;> first
    | exact packet_pure _
    | exact packet_invalid
    | exact packet_bind (packet_invalid) (fun _ => packet_pure _)

private theorem status_packet (core : Option Bool) (status : ExitStatus) :
    packet ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) core status) := by
  rw [statusWord_def]
  cases status with
  | exited => exact packet_pure _
  | killed _ dumped =>
    cases dumped <;> try exact packet_pure _
    cases core with
    | some v => exact packet_pure _
    | none =>
      apply packet_bind dump_packet
      intro _
      exact packet_pure _

private theorem packet_error {α} {a : SysM α} {c e} (h : packet a) (stopped : a c = .error e) :
    packetError e := by
  have r := h c
  change a.run c = .error e at stopped
  rwa [stopped] at r

private theorem packet_rest {α} {a : SysM α} {c} {p : α × Context} (h : packet a)
    (done : a c = .ok p) : p.2 = {c with answers := p.2.answers} := by
  obtain ⟨v,last⟩ := p
  have r := h c
  change a.run c = .ok (v,last) at done
  rwa [done] at r

private theorem usage_nonempty {ctx : Context} {p : ResourceUsage × Context}
    (ran : (LinuxUser.Syscalls.Wait4.UsageChoice.read) ctx = .ok p) :
    ctx.answers ≠ [] := by
  intro empty
  simp [readUsage_def, readAnswer, empty, bind, StateT.lift, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ran

/-- For a selected zombie with no rusage output, every hard stop arises from the
four-byte status store after reaping and charging precisely this child's usage. -/
theorem zombie_status_stop {ctx : Context} {caller : Task} {child : LinuxUser.Process} {tid status stop}
    (addr : BitVec 64) (current : ctx.kernel.currentTask? = some caller)
    (group : ctx.kernel.process? tid.toProcessId = some child)
    (parent : ctx.kernel.parentProcess? child = some caller.process) (dead : child.exitStatus = some status)
    (ran : (Wait4.resume (.pid tid) addr 0).run ctx = .error stop) :
    packetError stop ∨ ∃ (charge : Process → Process) (answers : List Answer) (value : BitVec 32),
      ctx.answers ≠ [] ∧ addr ≠ 0 ∧ (writeUser32 addr value).run
        {ctx with answers, kernel := (ctx.kernel.reapProcess tid.toProcessId).modifyProcess caller.process charge} = .error stop := by
  unfold Wait4.resume at ran
  rw [doWait_def] at ran
  simp [getCurrentTask, current, group, parent, dead, selectChild, bind, StateT.bind, StateT.run, pure,
    StateT.pure, get, getThe, MonadStateOf.get, StateT.get, Except.bind, Except.pure] at ran
  repeat' first
    | contradiction
    | (split at ran)
    | (simp only [setKernel, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind,
      Except.bind, pure, StateT.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ran)
  all_goals cases ran
  all_goals first
    | exact .inl (packet_error usage_packet (by assumption))
    | exact .inl (packet_error (status_packet _ _) (by assumption))
    | (rename_i err eq; cases eq; exact .inl (.inr rfl))
    | skip
  all_goals
    have counters := packet_rest usage_packet (by assumption)
    have flag := packet_rest (status_packet _ _) (by assumption)
    rename_i err fail
    rw [flag] at fail
    dsimp only at fail
    rw [congrArg Context.events counters, congrArg Context.failedGrowths counters, congrArg Context.cpu counters] at fail
    exact .inr ⟨_, _, _, usage_nonempty (by assumption), by assumption, fail⟩

private theorem packet_succeeds (err : Errno) : packet (readSucceedsOr err) := by
  unfold readSucceedsOr
  apply packet_bind packet_answer
  intro a
  split <;> first | exact packet_invalid | exact packet_pure _

/-- The growth marker produced under a copy names a materialized upper mapping. -/
structure CopyStop (k : KernelData) (reason : Stop) : Prop where
  quiet : Boot.QuietStop reason
  upper : ∀ sid start count left, reason = .input (.grewStack sid start count left) →
    ∃ page, k.mappingAt? ⟨sid⟩ ((start+count)*BackingStore.pageSize) = some page

private theorem packetError.copyStop {k reason} (p : packetError reason) : CopyStop k reason :=
  ⟨p.quiet, fun _ _ _ _ h => by rcases p with rfl | rfl <;> cases h⟩

theorem access_upper {k sid limits access addr len start count perm kind}
    (growth : StackGrowth.accessOutcome k sid limits access addr len = .grows start count perm kind) :
    ∃ page, k.mappingAt? sid ((start + count) * BackingStore.pageSize) = some page := by
  unfold StackGrowth.accessOutcome at growth
  split at growth <;> try contradiction
  dsimp only at growth
  split at growth <;> try contradiction
  obtain ⟨m, atTop, _, _⟩ := KernelFrame.growth_source growth
  exact ⟨m, atTop⟩

/-- With a scoped stack-growth list, a successful past-EOF check leaves only
packet stops (including a growth request for the outer retry loop). -/
theorem access_stop {c : Context} {access address length why} (growth : c.failedGrowths ≠ none)
    (safe : ∀ t, c.kernel.currentTask? = some t → c.kernel.pastEndStop? t.space access address length = none)
    (ran : (checkUserAccess access address length).run c = .error why) : CopyStop c.kernel why := by
  cases row : c.kernel.currentTask? with
  | none => simp [checkUserAccess, row, StateT.run_bind, StateT.run_get] at ran; cases ran
  | some task =>
    unfold checkUserAccess checkUserAccessFor at ran
    cases list : c.failedGrowths with
    | none => contradiction
    | some failed =>
      simp [row, safe task row, ProvableZdr.Gate.Contracts.Attempt.checkStackGrowthFor_def, list,
        bind, StateT.bind, StateT.run, get, getThe, MonadStateOf.get, StateT.get,
        pure, Except.bind, Except.pure] at ran
      cases area : c.kernel.space? task.space with
      | none => rw [area] at ran; cases ran
      | some sp =>
        rw [area] at ran
        by_cases full : sp.accessiblePrefix c.kernel.backing access address length = length
        · simp only [full, ite_true] at ran; cases ran
        simp only [full, ite_false] at ran
        cases outcome : StackGrowth.accessOutcome c.kernel task.space ((c.kernel.limits? task).getD {}) access address length <;>
          rw [outcome] at ran <;> try (cases ran)
        rename_i start count perm kind
        by_cases seen : (task.space, start + count) ∈ failed
        · simp only [seen, ite_true] at ran; cases ran
        simp only [seen, ite_false] at ran
        cases reply : (readSucceedsOr Errno.EFAULT).run c with
        | error err =>
          change (readSucceedsOr Errno.EFAULT) c = _ at reply
          simp [StateT.bind, reply, bind, Except.bind] at ran
          cases ran; exact (packet_error (packet_succeeds _) reply).copyStop
        | ok pair =>
          obtain ⟨b, next⟩ := pair
          change (readSucceedsOr Errno.EFAULT) c = _ at reply
          cases b <;> simp [StateT.bind, reply, bind, Except.bind, StateT.get, throw, throwThe,
            MonadExceptOf.throw, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at ran
          all_goals cases ran <;> refine ⟨.input _, ?_⟩
          all_goals rintro _ _ _ _ ⟨⟩; exact access_upper outcome

/-- Errors of the four-byte status store after reaping, before the outer
growingStacks wrapper handles an explicit growth request. -/
theorem status_store_stop {c : Context} {addr : BitVec 64} {value why} (growth : c.failedGrowths ≠ none)
    (safe : ∀ t, c.kernel.currentTask? = some t → c.kernel.pastEndStop? t.space .write addr.toNat 4 = none)
    (ran : (writeUser32 addr value).run c = .error why) : CopyStop c.kernel why := by
  unfold writeUser32 at ran
  rw [ProvableZdr.Gate.LinuxLemmas.writeUserScalar_def] at ran
  rw [StateT.run_bind] at ran
  cases check : (checkUserAccess .write addr.toNat 4).run c with
  | error stopped => rw [check] at ran; cases ran; exact access_stop growth safe check
  | ok pair =>
    obtain ⟨_, mid⟩ := pair
    rw [check] at ran
    simp only [bind, StateT.bind, StateT.run, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind] at ran
    cases copied : (if AddressSpace.isUserRange addr.toNat 4 then
      mid.kernel.copyToUser addr.toNat (littleEndianBytes value.toNat 4) else none) with
    | none => rw [copied] at ran; cases ran
    | some out =>
      rw [copied] at ran
      dsimp only [StateT.bind, bind, Except.bind] at ran
      cases reply : (readSucceedsOr Errno.EFAULT).run mid with
      | error err => change (readSucceedsOr Errno.EFAULT) mid = _ at reply; rw [reply] at ran; cases ran; exact (packet_error (packet_succeeds _) reply).copyStop
      | ok answer =>
        obtain ⟨b, final⟩ := answer
        change (readSucceedsOr Errno.EFAULT) mid = _ at reply
        rw [reply] at ran
        cases b <;> cases ran

end ProvableZdr.Gate.Proof.Extra.KernelStop
