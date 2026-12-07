import ProvableZdr.Gate.Proof.Machine.Extra.Pid1Retry
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan
import ProvableZdr.Gate.Contracts.Sink.Sleep

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk LinuxUser.Syscalls.Socket

namespace RetryNormal
/-- A retry either returns on its own selection, or blocks that task on a wait of the given shape. -/
private def Result (shape : Wait → Prop) (c l : Context) (out : Outcome) :=
  l.kernel.current = c.kernel.current ∧ ((∃ v, out = .returns v) ∨
    (out = .blocked ∧ ∃ tid t e w, l.kernel.current = some tid ∧ l.kernel.task? tid = some t ∧
      t.phase = .blocked e w ∧ shape w))

private def Reports (shape : Wait → Prop) (op : SysM Outcome) :=
  ∀ {c l : Context} {out}, op.run c = .ok (out,l) → Result shape c l out

private def Current {α : Type} (op : SysM α) :=
  ∀ {c l : Context} {v}, op.run c = .ok (v,l) → l.kernel.current = c.kernel.current

private theorem Current.read {α : Type} {op : SysM α} (f : Reads op) : Current op :=
  fun ran => congrArg KernelData.current (f ran)

private theorem Reports.seq {shape : Wait → Prop} {α : Type} {op : SysM α} {f : α → SysM Outcome}
    (first : Current op) (next : ∀ x, Reports shape (f x)) : Reports shape (op >>= f) := by
  intro ctx last out ran
  obtain ⟨x,mid,op,tail⟩ := run_bind_ok ran
  have ⟨cur,done_⟩ := next x tail
  exact ⟨cur.trans (first op),done_⟩

private theorem Reports.returned {shape : Wait → Prop} (v : BitVec 64) : Reports shape (pure (.returns v)) := by
  rintro _ _ _ ⟨⟩; exact ⟨rfl,.inl ⟨v,rfl⟩⟩

private theorem Reports.block {shape : Wait → Prop} {w} (fit : shape w) : Reports shape (Syscalls.block w) := by
  intro c l out ran
  obtain ⟨rfl,tid,t,e,sel,hit,phase,eq⟩ := Contracts.Attempt.block_run_frame ran
  unfold Result
  rw [eq]
  exact ⟨rfl,.inr ⟨rfl,tid,{t with phase := .blocked e w},e,w,sel,by simp [task?_setTask],rfl,fit⟩⟩

private theorem Reports.branch {shape : Wait → Prop} (c : Prop) [Decidable c] (x y : SysM Outcome)
    (yes : c → Reports shape x) (no : ¬c → Reports shape y) : Reports shape (if c then x else y) := by
  split <;> solve_by_elim

private theorem Reports.stop {shape : Wait → Prop} (err : Stop) : Reports shape (throw err) := by rintro _ _ _ ⟨⟩

private theorem trace {g m : KernelData} {tid t e old new saved wait} {shape : Wait → Prop}
    (checks : ∀ {body}, Resume.ChosenBody tid t e old body → Reports shape body)
    (trace : Resume.RetryTrace g m tid t e old) (found : m.task? tid = some new)
    (blocked : new.phase = .blocked saved wait) : shape wait := by
  obtain @⟨body,c,mid,out,committed,events,chosen,start,ran,recorded,released⟩ := trace
  obtain ⟨cur,normal⟩ := checks chosen ran
  have selected : mid.kernel.current = some tid := cur.trans (start ▸ rfl)
  have rows := tasks_after_release released
  rw [KernelData.task?,rows] at found
  dsimp only at found
  cases recorded with
  | returns caller t0 v sel hit =>
    cases Option.some.inj (selected.symm.trans sel)
    change ((_: KernelData).setTask tid _).task? tid = some new at found
    rw [task?_setTask,ite_eq_left rfl] at found
    cases found
    dsimp only [Resume.returnedTask] at blocked
    split at blocked <;> cases blocked
  | exits => rcases normal with ⟨_,eq⟩ | ⟨eq,_⟩ <;> cases eq
  | blocked task entry why _ _ =>
    rcases normal with ⟨_,eq⟩ | ⟨_,i,t1,_,r,sel,row,ph,fit⟩
    · cases eq
    cases Option.some.inj (selected.symm.trans sel)
    cases Option.some.inj (found.symm.trans row)
    cases ph.symm.trans blocked
    exact fit

local macro "normal_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Reports.returned _
  | with_reducible exact Reports.stop _
  | with_reducible refine Reports.branch _ _ _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Reports.seq ?_ (fun _ => ?_)
  | with_reducible exact Current.read Reads.task
  | with_reducible exact Current.read Reads.getState
  | with_reducible exact Current.read Reads.answer
  | split)

private theorem connect (file : OpenFileId) (intr : Bool) :
    Reports (fun w => w = .socket (.vsock (.connect file))) (Vsock.resumeConnect file intr) := by
  have held : Current ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
    apply Current.read
    change Reads (Contracts.Wire.vsockHeld file)
    unfold Contracts.Wire.vsockHeld heldSocket
    repeat' reads_step
    all_goals rintro _ _ _ ⟨⟩; rfl
  have state (id st) : Current ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
    rintro _ _ _ ⟨⟩; rfl
  unfold Vsock.resumeConnect
  repeat' first
    | with_reducible exact Reports.block (shape := fun w => w = .socket (.vsock (.connect file))) rfl
    | with_reducible exact held
    | with_reducible apply state
    | normal_step
  all_goals try (rintro _ _ _ ⟨⟩ <;> rfl)

private theorem memory_current {k u : KernelData} (m : Procs.MemoryFrame k u) : u.current = k.current := by
  cases m; rfl

private theorem child (target : WaitTarget) (addr usage : BitVec 64) :
    Reports (fun w => w = .child target addr usage) (Wait4.resume target addr usage) := by
  intro c l out ran
  cases Procs.WaitCall.scan ran with
  | unchanged v eq => exact ⟨congrArg KernelData.current eq,.inl ⟨v,rfl⟩⟩
  | parked block => exact Reports.block (shape := fun w => w = .child target addr usage) rfl block
  | reaped v _ _ _ _ _ _ _ _ mem => exact ⟨(memory_current mem).trans rfl,.inl ⟨v,rfl⟩⟩

private theorem sleep (timer : Sleep) :
    Reports (fun _ => False) (Time.Nanosleep.interrupt timer) := by
  have clock (cl : Clock) : Current (Time.readTime cl) := by
    intro c l out run
    obtain ⟨_,eq⟩ := Contracts.Sink.read_time_kernel run
    rw [eq]
  have bytes (addr bs full) : Current (writeUserBytes addr bs full) := by
    intro c l out run
    exact memory_current (Procs.MemoryFrame.write run)
  unfold Time.Nanosleep.interrupt
  cases timer.remainder <;> repeat' first | with_reducible apply bytes | with_reducible apply clock | normal_step

end RetryNormal

theorem retryTrace_connect_wait {g m : KernelData} {tid t e file new saved wait}
    (history : Resume.RetryTrace g m tid t e (.socket (.vsock (.connect file))))
    (row : m.task? tid = some new) (phase : new.phase = .blocked saved wait) :
    wait = .socket (.vsock (.connect file)) := by
  apply RetryNormal.trace (shape := (· = .socket (.vsock (.connect file)))) _ history row phase
  intro body chosen
  cases chosen <;> rename_i eq <;> cases eq <;> apply RetryNormal.connect

theorem retryTrace_child_wait {g m : KernelData} {tid t e target addr usage new saved wait}
    (history : Resume.RetryTrace g m tid t e (.child target addr usage))
    (row : m.task? tid = some new) (phase : new.phase = .blocked saved wait) : wait = .child target addr usage := by
  apply RetryNormal.trace (shape := (· = .child target addr usage)) _ history row phase
  intro body chosen
  cases chosen <;> rename_i eq <;> cases eq <;> first | apply RetryNormal.child | apply RetryNormal.Reports.returned

theorem retryTrace_pause_no_block {g m : KernelData} {tid t e new saved wait}
    (history : Resume.RetryTrace g m tid t e .pause)
    (row : m.task? tid = some new) (phase : new.phase = .blocked saved wait) : False := by
  apply RetryNormal.trace (shape := fun _ => False) _ history row phase
  intro body chosen
  cases chosen <;> rename_i eq <;> cases eq <;> apply RetryNormal.Reports.returned

theorem retryTrace_sleep_no_block {g m : KernelData} {tid t e timer new saved wait}
    (history : Resume.RetryTrace g m tid t e (.sleep timer))
    (row : m.task? tid = some new) (phase : new.phase = .blocked saved wait) : False := by
  apply RetryNormal.trace (shape := fun _ => False) _ history row phase
  intro body chosen
  cases chosen with
  | interrupt eq => cases eq; apply RetryNormal.sleep
  | signal eq => cases eq
  | retry eq =>
    cases eq
    intro c l out ran
    obtain ⟨time,eq⟩ := Contracts.Sink.sleep_resume_time ran
    exact ⟨eq ▸ rfl,.inl ⟨_,(Contracts.Sink.sleep_resume_result ran).1⟩⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
