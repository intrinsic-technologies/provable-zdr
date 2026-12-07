import ProvableZdr.Gate.Proof.Machine.Quiet.TtyResume
import ProvableZdr.Gate.Contracts.Sink.Sleep

namespace ProvableZdr.Gate.Proof.Quiet.Retry
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Files.WriteActions

/-- Clock and process accounting can accompany the user stores made by wait4 or a sleep interrupt. -/
inductive WaitEdit : KernelData → KernelData → Prop where
  | tables {k u} : ExitNotify.resources u = ExitNotify.resources k → WaitEdit k u
  | stores {k u} : StoreEdits k u → WaitEdit k u
  | trans {k v u} : WaitEdit k v → WaitEdit v u → WaitEdit k u

theorem WaitEdit.ttys {k u} (h : WaitEdit k u) : u.ttys = k.ttys := by
  induction h with
  | tables eq => exact congrArg Prod.fst eq
  | stores edits => exact memory_ttys (Procs.MemoryFrame.of_stores edits)
  | trans _ _ a b => exact b.trans a

private abbrev Keeps (k : KernelData) {α : Type} (op : SysM α) := KernelKeeps (WaitEdit k) op

private theorem read {k : KernelData} {α : Type} {op : SysM α} (r : Walk.Reads op) : Keeps k op :=
  fun h ran => r ran ▸ h

private theorem inspect {I : KernelData → Prop} {α : Type} {f : Context → SysM α}
    (rest : ∀ c, I c.kernel → KernelKeeps I (f c)) : KernelKeeps I (get >>= f) :=
  fun {c _ _} h ran => rest c h h (Transfers.run_get_bind ran)

private theorem put {I : KernelData → Prop} {u : KernelData} (good : I u) : KernelKeeps I (setKernel u) := by
  rintro _ _ _ _ ⟨⟩; exact good

local macro "wait_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.answer
  | with_reducible exact KernelKeeps.task
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible apply KernelKeeps.access
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

/-- The copy-out itself (`writeUserBytesEnd`, lean-x86), whose result
`writeUserBytesWithCount` compares with `.completed`. -/
theorem writeEndEdits {ctx last : Context} {addr bytes n full value}
    (ran : (writeUserBytesEnd addr bytes n full).run ctx = .ok (value,last)) : StoreEdits ctx.kernel last.kernel := by
  let I := StoreEdits ctx.kernel
  have space : KernelKeeps I getAddressSpace := by unfold getAddressSpace; repeat' wait_step
  have short (n m) : KernelKeeps I (checkShortCopyFault n m) := by unfold checkShortCopyFault; repeat' wait_step
  apply (show KernelKeeps I (writeUserBytesEnd addr bytes n full) from ?_) (.refl _) ran
  unfold writeUserBytesEnd
  repeat' first
    | (apply put; exact StoreEdits.trans (by assumption) (.copy (by assumption)))
    | with_reducible apply short
    | with_reducible exact space
    | with_reducible apply inspect; intro c old
    | wait_step

theorem writeCountEdits {ctx last : Context} {addr bytes n full value}
    (ran : (writeUserBytesWithCount addr bytes n full).run ctx = .ok (value,last)) : StoreEdits ctx.kernel last.kernel := by
  let I := StoreEdits ctx.kernel
  have ended (n) : KernelKeeps I (writeUserBytesEnd addr bytes n full) :=
    fun prior run => prior.trans (writeEndEdits run)
  apply (show KernelKeeps I (writeUserBytesWithCount addr bytes n full) from ?_) (.refl _) ran
  unfold writeUserBytesWithCount
  repeat' first | with_reducible apply ended | wait_step

/-- Byte writes expose the actual CoW and backing updates even for a short copy. -/
theorem writeEdits {ctx last : Context} {addr bytes full value}
    (ran : (writeUserBytes addr bytes full).run ctx = .ok (value,last)) : StoreEdits ctx.kernel last.kernel := by
  let I := StoreEdits ctx.kernel
  have counted (n) : KernelKeeps I (writeUserBytesWithCount addr bytes n full) :=
    fun prior run => prior.trans (writeCountEdits run)
  apply (show KernelKeeps I (writeUserBytes addr bytes full) from ?_) (.refl _) ran
  unfold writeUserBytes
  repeat' first | with_reducible apply counted | wait_step

private theorem write {base : KernelData} (addr bs full) : Keeps base (writeUserBytes addr bs full) :=
  fun held ran => held.trans (.stores (writeEdits ran))

private theorem blockWait {base : KernelData} (w : Wait) : Keeps base (block w) := by
  intro ctx last out old ran
  obtain ⟨_, _, _, _, _, _, _, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact old.trans (.tables rfl)

theorem childScan (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) :
    Act WaitEdit ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target address usage nohang) := by
  intro c last out ran
  rw [Contracts.Attempt.doWait_def] at ran
  obtain ⟨caller, mid, select, tail⟩ := run_bind_ok (a := getCurrentTask) ran
  obtain ⟨rfl,_⟩ := run_getCurrentTask select
  have body := Transfers.run_get_bind tail
  have account (pid parent : ProcessId) (total : ResourceUsage) : Keeps mid.kernel (setKernel
      ((mid.kernel.reapProcess pid).modifyProcess parent fun p => {p with reapedUsage := p.reapedUsage.add total})) :=
    put (.tables rfl)
  have choose {α : Type} (f : α → ProcessId) (hd : α) (tl : List α) : Keeps mid.kernel (selectChild f hd tl) :=
    read fun h => Contracts.Attempt.selectChild_keeps _ _ _ _ _ _ h
  have usageRead : Keeps mid.kernel (LinuxUser.Syscalls.Wait4.UsageChoice.read) :=
    read fun h => Contracts.Attempt.readUsage_keeps _ _ _ h
  have status (core st) : Keeps mid.kernel ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) core st) :=
    read fun h => (Contracts.Attempt.statusWord_spec h).1
  have word (addr val) : Keeps mid.kernel (writeUser32 addr val) :=
    fun old h => old.trans (.stores (StoreEdits.write32 h))
  suffices stays : Keeps mid.kernel _ from stays (.tables rfl) body
  repeat' first
    | with_reducible apply account | with_reducible apply choose | with_reducible exact usageRead
    | with_reducible apply status | with_reducible apply write | with_reducible apply word
    | with_reducible apply blockWait | wait_step

theorem interruptSleep (timer : Sleep) : Act WaitEdit (Time.Nanosleep.interrupt timer) := by
  intro c last v ran
  have clock (cl : Clock) : Keeps c.kernel (Time.readTime cl) := by
    intro ctx next sample old r
    obtain ⟨_,eq⟩ := Contracts.Sink.read_time_kernel r
    rw [eq]
    exact old.trans (.tables rfl)
  apply (show Keeps c.kernel (Time.Nanosleep.interrupt timer) from ?_) (.tables rfl) ran
  unfold Time.Nanosleep.interrupt
  cases timer.remainder <;> repeat' first | with_reducible apply write | with_reducible apply clock | wait_step

private theorem ret {α} (v : α) : Act WaitEdit (pure v) := by rintro _ _ _ ⟨⟩; exact .tables rfl

theorem childFrames (tid task entry target addr usage) :
    WaitFrames WaitEdit tid task entry (.child target addr usage) := by
  refine ⟨?_, ?_, fun out => ret out⟩
  · exact childScan target addr usage false
  · intro op h; cases h; apply ret

theorem sleepFrames (tid task entry timer) : WaitFrames WaitEdit tid task entry (.sleep timer) := by
  refine ⟨?_, ?_, fun out => ret out⟩
  · intro ctx last out ran
    obtain ⟨_,eq⟩ := Contracts.Sink.sleep_resume_time ran
    rw [eq]; exact .tables rfl
  · intro op h; cases h; exact interruptSleep timer

theorem pauseFrames (tid task entry) : WaitFrames WaitEdit tid task entry .pause := by
  refine ⟨ret _, ?_, fun out => ret out⟩
  intro op h; cases h

end ProvableZdr.Gate.Proof.Quiet.Retry
