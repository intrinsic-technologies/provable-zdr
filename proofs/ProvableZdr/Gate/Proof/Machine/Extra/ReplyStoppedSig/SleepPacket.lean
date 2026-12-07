import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.SleepAccess
import ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

private def Check {α : Type} (P Q : KernelData → Prop) (m : SysM α) : Prop :=
  ∀ c, P c.kernel → match m.run c with
    | .ok (_,last) => Q last.kernel
    | .error why => packetError why

private theorem seq {α β} {P Q R} {m : SysM α} {f : α → SysM β} (a : Check P Q m)
    (b : ∀ x, Check Q R (f x)) : Check P R (m >>= f) := by
  intro c h
  have ok := a c h
  rw [StateT.run_bind]
  cases got : m.run c with
  | error e => rwa [got] at ok
  | ok pair =>
    rw [got] at ok
    exact b pair.1 pair.2 ok

private theorem ret {α} {P Q : KernelData → Prop} (f : ∀ k, P k → Q k) (x : α) :
    Check P Q (pure x) := fun c => f c.kernel
private theorem invalid {α P Q} : Check P Q (throw (.input .invalid) : SysM α) := fun _ _ => .inr rfl
private theorem getC {P : KernelData → Prop} : Check P P (get : SysM Context) := fun _ h => h
private theorem packetC {α P} {m : SysM α}
    (packet : (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket ProvableZdr.Gate.Proof.Extra.KernelStop.packet) m) :
    Check P P m := by
  intro c h
  have ok := packet c
  cases got : m.run c with
  | error e => rwa [got] at ok
  | ok pair =>
    rw [got] at ok
    have kernelEq := congrArg Context.kernel (show pair.2 = {c with answers := pair.2.answers} from ok)
    change P pair.2.kernel
    rw [show pair.2.kernel = c.kernel from kernelEq]
    exact h

private def Pending (k : KernelData) : Prop :=
  ∃ tid t en, k.current = some tid ∧ k.currentTask? = some t ∧ t.phase = .syscall en

private theorem taskC : Check Pending Pending getCurrentTask := by
  intro c h
  obtain ⟨_,t,_,_,who,_⟩ := (show Pending c.kernel from h)
  have run : getCurrentTask.run c = .ok (t,c) := by
    simp only [getCurrentTask,StateT.run_bind,StateT.run_get,pure_bind,who]; rfl
  rw [run]
  exact h

private theorem modifyRun {c : Context} {tid t} (cur : c.kernel.current = some tid)
    (row : c.kernel.currentTask? = some t) (f : Task → Task) :
    (modifyCurrentTask f).run c = .ok ((),{c with kernel := c.kernel.setTask tid (f t)}) := by
  have selected : getCurrent.run c = .ok (tid,c) := by
    simp only [getCurrent,StateT.run_bind,StateT.run_get,pure_bind,cur]; rfl
  have who : getCurrentTask.run c = .ok (t,c) := by
    simp only [getCurrentTask,StateT.run_bind,StateT.run_get,pure_bind,row]; rfl
  simp only [modifyCurrentTask,StateT.run_bind,selected]
  change (getCurrentTask.run c >>= _) = _
  rw [who]
  rfl

private theorem restartC : Check Pending Pending (modifyCurrentTask fun t => {t with restartBlock := none}) := by
  intro c h
  obtain ⟨tid,t,en,cur,who,phase⟩ := h
  rw [modifyRun cur who]
  refine ⟨tid,{t with restartBlock := none},en,cur,?_,phase⟩
  unfold KernelData.currentTask?
  change c.kernel.current.bind _ = _
  simp [cur,task?_setTask]

private theorem blockC (wait : Wait) : Check Pending (fun _ => True) (block wait) := by
  intro c h
  obtain ⟨tid,t,en,cur,who,phase⟩ := h
  have entry : getSyscallEntry.run c = .ok (en,c) := by
    have whoRun : getCurrentTask.run c = .ok (t,c) := by
      simp only [getCurrentTask,StateT.run_bind,StateT.run_get,pure_bind,who]; rfl
    simp only [getSyscallEntry,StateT.run_bind,whoRun]
    change (match t.phase with | .syscall e => pure e | _ => throw (Stop.invariant "the current task has no pending syscall entry") : SysM SyscallEntry).run c = _
    rw [phase]
    rfl
  simp only [block,StateT.run_bind,entry]
  dsimp only [Bind.bind, Except.bind]
  simp only [StateT.run_bind, modifyRun cur who]
  trivial

private theorem readTimeC (clock : Clock) : Check Pending Pending (Time.readTime clock) := by
  unfold Time.readTime
  have ans : Check Pending Pending readAnswer := packetC
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket ProvableZdr.Gate.Proof.Extra.KernelStop.packet_answer)
  apply seq ans
  intro a
  cases a <;> try exact invalid
  apply seq ans
  intro b
  cases b <;> try exact invalid
  dsimp only
  split
  · apply seq (Q := Pending)
    · exact invalid
    · intro _
      apply seq getC
      intro ctx
      split <;> try exact invalid
      apply seq (Q := Pending) _ (fun _ => ret (fun _ h => h) _)
      intro c h
      exact h
  apply seq getC
  intro ctx
  split <;> try exact invalid
  apply seq (Q := Pending) _ (fun _ => ret (fun _ h => h) _)
  intro c h
  obtain ⟨tid,t,en,cur,row,phase⟩ := h
  exact ⟨tid,t,en,cur,row,phase⟩

private theorem deadlineC (clock : Clock) (duration : Int) : Check Pending Pending (Time.deadlineIn clock duration) := by
  unfold Time.deadlineIn
  apply seq (readTimeC _)
  intro now
  split
  · exact invalid
  · exact ret (fun _ h => h) _

private theorem stampC {k : KernelData} (ptr : BitVec 64) (space : k.currentSpace?.isSome)
    (accessible : VM.AccessOk k .read ptr.toNat 16) :
    Check (· = k) (· = k) (readUserTimeSpec ptr) := by
  unfold readUserTimeSpec readUserBytes
  apply seq (Q := (· = k)) _ (fun _ => ret (fun _ h => h) _)
  apply seq (Q := (· = k))
  · intro c same
    rw [VM.checkUserAccess_run_of_ok _ _ _ _ _ (same ▸ accessible) _]
    exact same
  intro _
  dsimp only
  apply seq getC
  intro _
  apply seq (Q := (· = k))
  · intro c same
    obtain ⟨sp,found⟩ := Option.isSome_iff_exists.mp space
    have got : getAddressSpace.run c = .ok (sp,c) := by
      simp only [getAddressSpace,StateT.run_bind,StateT.run_get,pure_bind,same,found]; rfl
    rw [got]; exact same
  intro sp
  split <;> try exact ret (fun _ h => h) _
  apply seq (packetC ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket
    ProvableZdr.Gate.Proof.Extra.KernelStop.packet_succeeds) _))
  intro b
  split <;> exact ret (fun _ h => h) _

theorem nanosleepPacket {k : KernelData} {raw : RawArguments} {tid}
    (call : KernelData.PendingSyscall k tid) (clock : raw.arg1 = 1)
    (space : k.currentSpace?.isSome) (access : VM.AccessOk k .read raw.arg3.toNat 16)
    {c : Context} (same : c.kernel = k) {why}
    (bad : (Time.Nanosleep.execute (.decode raw)).run c = .error why) : packetError why := by
  have go : Check (· = k) (fun _ => True) (Time.Nanosleep.execute (.decode raw)) := by
    unfold Time.Nanosleep.execute Time.Nanosleep.Arguments.decode
    simp only [clock]
    change Check _ _ ((pure (some Clock.monotonic) : SysM _) >>= _)
    simp only [pure_bind]
    apply seq (stampC _ space access)
    intro stamp
    cases stamp
    · exact ret (fun _ _ => trivial) _
    dsimp only
    split
    · exact ret (fun _ _ => trivial) _
    have reset : Check (· = k) Pending (modifyCurrentTask fun t => {t with restartBlock := none}) := by
      intro ctx eq
      apply restartC
      obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
      exact eq ▸ ⟨tid,call.task,call.entry,cur,by simp [KernelData.currentTask?,cur,found],phase⟩
    apply seq reset
    intro _
    split
    · exact blockC _
    apply seq (deadlineC _ _)
    intro _
    apply seq taskC
    intro _
    exact blockC _
  have ok := go c same
  rwa [bad] at ok

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
