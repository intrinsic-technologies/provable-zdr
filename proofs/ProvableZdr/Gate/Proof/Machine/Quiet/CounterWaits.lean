import ProvableZdr.Gate.Proof.Machine.Quiet.WaitTables

namespace ProvableZdr.Gate.Proof.Quiet.Retry.Counter
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Files.WriteActions

abbrev Table (base : KernelData) (k : KernelData) := k.ttys = base.ttys
abbrev Keeps (base : KernelData) {α : Type} (op : SysM α) := KernelKeeps (Table base) op

theorem act {α : Type} {op : SysM α} (kept : ∀ base, Keeps base op) : Act TtyKept op :=
  fun {ctx _ _} ran => .of_ttys (kept ctx.kernel (ctx := ctx) rfl ran)

theorem block {base : KernelData} (w : Wait) : Keeps base (Syscalls.block w) := by
  intro c last v old ran
  obtain ⟨_, _, _, _, _, _, _, change⟩ := Contracts.Attempt.block_run_frame ran
  rw [change]; exact old

theorem bytes {base : KernelData} (addr bs full) : Keeps base (writeUserBytes addr bs full) :=
  fun held ran => (memory_ttys (Procs.MemoryFrame.write ran)).trans held

theorem counted {base : KernelData} (addr bs n full) : Keeps base (writeUserBytesWithCount addr bs n full) :=
  fun held ran => (memory_ttys (Procs.MemoryFrame.of_stores (writeCountEdits ran))).trans held

theorem drop {base : KernelData} {α : Type} {op : SysM α} (h : Keeps base op) : Keeps base (discard op) :=
  KernelKeeps.seq (base := Table base) h fun _ => KernelKeeps.ret ()

theorem clock {base : KernelData} (cl : Clock) : Keeps base (Time.readTime cl) := by
  intro c last v old ran
  obtain ⟨_,eq⟩ := Contracts.Sink.read_time_kernel ran
  rw [eq]; exact old

theorem update {base : KernelData} (f : KernelData → KernelData) (same : ∀ k, (f k).ttys = k.ttys) :
    Keeps base (modifyKernel f) := by
  rintro c _ _ h ⟨⟩
  exact (same c.kernel).trans h

scoped macro "counter_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.answer
  | with_reducible exact KernelKeeps.task
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible apply bytes
  | with_reducible apply counted
  | with_reducible apply drop
  | with_reducible apply block
  | with_reducible apply clock
  | (with_reducible refine update _ (fun _ => rfl))
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

scoped macro "expandWait " mod:ident nm:ident : tactic => do
  let full := mod.getId.eraseMacroScopes ++ nm.getId.eraseMacroScopes
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore mod.getId.eraseMacroScopes full)))

private theorem raise (k : KernelData) (f op st) : (k.raiseEventfdCounter f op st).ttys = k.ttys := by
  unfold KernelData.raiseEventfdCounter KernelData.driverTakesEventfdWake KernelData.consumeEventfdCounter
  dsimp +zetaHave only
  repeat first | rfl | split

theorem eventInterrupt (base : KernelData) (file pred) : Keeps base (Eventfd.interrupt file pred) := by
  unfold Eventfd.interrupt
  expandWait LinuxUser.Syscalls.Eventfd getCounter
  repeat' counter_step

theorem eventRead (base : KernelData) (file buf) : Keeps base (Eventfd.resumeRead file buf) := by
  unfold Eventfd.resumeRead
  expandWait LinuxUser.Syscalls.Eventfd getCounter
  expandWait LinuxUser.Syscalls.Eventfd readCounter
  expandWait LinuxUser.Syscalls.Eventfd copyResult
  expandWait LinuxUser.Syscalls.Eventfd setCounter
  repeat' first | (rintro _ _ _ h ⟨⟩; exact h) | counter_step

theorem eventWrite (base : KernelData) (file value) : Keeps base (Eventfd.resumeWrite file value) := by
  unfold Eventfd.resumeWrite
  expandWait LinuxUser.Syscalls.Eventfd getCounter
  expandWait LinuxUser.Syscalls.Eventfd writeCounter
  repeat' first | (with_reducible refine update _ (fun k => raise k _ _ _)) | counter_step

private theorem forward (base : KernelData) (st d) : Keeps base
    ((privconst% LinuxUser.Syscalls.Timerfd LinuxUser.Syscalls.Timerfd.forward) st d) := by
  expandWait LinuxUser.Syscalls.Timerfd forward
  unfold Time.readAtOrAfter
  repeat' counter_step

private theorem count (base : KernelData) : Keeps base LinuxUser.Syscalls.readCount := by
  unfold LinuxUser.Syscalls.readCount
  repeat' first | (unfold LinuxUser.Syscalls.peekAnswers) | counter_step

private theorem choice (base : KernelData) (n : Nat) : Keeps base (Timerfd.ReadChoice.ofCount n) := by
  unfold Timerfd.ReadChoice.ofCount
  repeat' counter_step

theorem timerRead (base : KernelData) (file buf) : Keeps base (Timerfd.resumeRead file buf) := by
  unfold Timerfd.resumeRead
  expandWait LinuxUser.Syscalls.Timerfd getState
  expandWait LinuxUser.Syscalls.Timerfd readExpirations
  expandWait LinuxUser.Syscalls.Timerfd setState
  repeat' first
    | with_reducible apply forward | with_reducible apply count | with_reducible apply choice
    | (rintro _ _ _ h ⟨⟩; exact h) | counter_step

theorem timerInterrupt (base : KernelData) (file) : Keeps base (Timerfd.interrupt file) := by
  unfold Timerfd.interrupt
  expandWait LinuxUser.Syscalls.Timerfd getState
  repeat' counter_step

private theorem pureTty {α} (v : α) : Act TtyKept (pure v) := by rintro _ _ _ ⟨⟩; exact .refl _

theorem eventReadFrames (tid t e file buf) : WaitFrames TtyKept tid t e (.eventfdRead file buf) := by
  refine ⟨act (fun b => eventRead b file buf), ?_, fun out => pureTty out⟩
  intro op h; cases h; exact act (fun b => eventInterrupt b _ _)

theorem eventWriteFrames (tid t e file value) : WaitFrames TtyKept tid t e (.eventfdWrite file value) := by
  refine ⟨act (fun b => eventWrite b file value), ?_, fun out => pureTty out⟩
  intro op h; cases h; exact act (fun b => eventInterrupt b _ _)

theorem timerReadFrames (tid t e file buf) : WaitFrames TtyKept tid t e (.timerfdRead file buf) := by
  refine ⟨act (fun b => timerRead b file buf), ?_, fun out => pureTty out⟩
  intro op h; cases h; exact act (fun b => timerInterrupt b _)

end ProvableZdr.Gate.Proof.Quiet.Retry.Counter
