import ProvableZdr.Gate.Proof.Files.WeightsInjective
import ProvableZdr.Gate.Proof.Files.WeightsWriteTasks
import ProvableZdr.Gate.Proof.Files.CreateDispatch
import LinuxUserProofs.VM.SyscallCommon

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

namespace WriteBufferChecks

/-- A packet action cannot request a stack retry when it starts in this kernel. -/
def NoRetry (k : KernelData) {α} (act : SysM α) : Prop :=
  ∀ ctx, ctx.kernel = k → ∀ sid start count rest,
    act.run ctx ≠ .error (.input (.grewStack sid start count rest))

private theorem lift {k α} {act : SysM α} (safe : NoGrowth act) : NoRetry k act :=
  fun ctx _ => safe ctx

private theorem before {k α β} {act : SysM α} {f : α → SysM β} (first : NoRetry k act)
    (same : WriteActions.KernelKeeps (· = k) act) (tail : ∀ v, NoRetry k (f v)) :
    NoRetry k (act >>= f) := by
  intro ctx origin sid start count rest grew
  rw [StateT.run_bind] at grew
  cases ran : act.run ctx with
  | error stop => rw [ran] at grew; cases grew; exact first ctx origin _ _ _ _ ran
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [ran] at grew
    exact tail v mid (same origin ran) _ _ _ _ grew

private theorem finish {k α β} {act : SysM α} {f : α → SysM β} (first : NoRetry k act)
    (tail : ∀ v, NoGrowth (f v)) : NoRetry k (act >>= f) := by
  intro ctx origin sid start count rest grew
  rw [StateT.run_bind] at grew
  cases ran : act.run ctx with
  | error stop => rw [ran] at grew; cases grew; exact first ctx origin _ _ _ _ ran
  | ok pair => obtain ⟨v,mid⟩ := pair; rw [ran] at grew; exact tail v mid _ _ _ _ grew

private theorem missing_fact {α} (f : MissingFact) : NoGrowth (throw f.stop : SysM α) := by
  intro ctx sid start count rest bad
  cases f <;> cases bad

local macro "packet" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact NoGrowth.answer
  | exact NoGrowth.get
  | apply missing_fact
  | with_reducible apply NoGrowth.pure
  | with_reducible apply NoGrowth.gap
  | with_reducible apply NoGrowth.invariant
  | with_reducible exact NoGrowth.invalid
  | with_reducible exact NoGrowth.missing
  | with_reducible apply NoGrowth.branch
  | with_reducible refine NoGrowth.dependent (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine NoGrowth.bind ?_ (fun _ => ?_)
  | split)

private theorem system_fact {α} (r : Recorded α) (fact) : NoGrowth (r.require fact) := by
  unfold Recorded.require liftRequire
  repeat' packet

private theorem resource (res) : NoGrowth (resourceLimit res) := by
  unfold resourceLimit getProcess
  repeat' first | apply system_fact | packet

private theorem current_task : NoGrowth getCurrentTask := by
  unfold getCurrentTask
  repeat' packet

private theorem holds (r : Recorded Bool) (fact) : NoGrowth (r.requireHolds fact) := by
  unfold Recorded.requireHolds liftRequire
  repeat' packet

private theorem peek : NoGrowth peekAnswer? := by
  unfold peekAnswer?
  repeat' packet

private theorem peek_error : NoGrowth peekError? := by
  unfold peekError?
  repeat' first | exact peek | packet

private theorem before_size (md) : NoGrowth (WriteError.readBeforeSizeCeiling md) := by
  unfold WriteError.readBeforeSizeCeiling WriteError.read
  repeat' first | exact peek | packet

private theorem before_seal (md changed) : NoGrowth (WriteError.readBeforeSeal md changed) := by
  unfold WriteError.readBeforeSeal
  repeat' first | exact peek | packet

/-- The O_DIRECT gap of a regular file outside tmpfs (lean-x86). -/
private theorem direct_gap {k table} (call) (file : FileContext k table) :
    NoGrowth (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' packet

private theorem immutable (call md) : NoGrowth (immutableRefusal? call md) := by
  unfold immutableRefusal? WriteError.read
  repeat' first | exact peek | packet

private theorem select {k ctx} (call pos) (md) (regular : Option (WriteRegularContext k ctx)) :
    NoGrowth (writeTransferChoice call pos k ctx md regular) := by
  unfold writeTransferChoice WriteError.read
  repeat' first | apply holds | packet

private theorem device (call md) : NoGrowth (gapOnDeviceNodeOrDevtmpfsFile call md) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' packet

private theorem unsealed (call seals) : NoGrowth (requireUnsealedWrite call seals) := by
  unfold requireUnsealedWrite
  repeat' packet

private theorem applied {α} (f : BitVec 64 → α) (e : LinuxUser.Syscalls.Effect) : NoGrowth (f <$> applyEffect e) :=
  fun _ _ _ _ _ bad => by cases bad

private theorem file_choice {k table} (c : Write.FileTarget.Context k table)
    (regular : Option (WriteRegularContext k c.toTransfer)) :
    NoGrowth (do
      let choice ← writeTransferChoice "write" .current k c.toTransfer c.metadata regular
      Outcome.returns <$> applyEffect (Write.effect k (.file c) choice)) :=
  NoGrowth.bind (select "write" .current c.metadata regular) (fun _ => applied Outcome.returns _)

private theorem bounded_read {k addr n} (readable : VM.AccessOk k .read addr n) :
    NoRetry k (checkUserAccess .read addr n) := by
  rintro ⟨ctx,answers,events,failed,cpu⟩ rfl sid start count rest bad
  rw [VM.checkUserAccess_run_of_ok _ _ _ _ answers readable events] at bad
  contradiction

private theorem signal_keeps {k : KernelData}
    (drop : ∀ ctx : Context, ctx.kernel = k → SendSignal.sendFileSizeSignal ctx = .ok ((),ctx)) :
    WriteActions.KernelKeeps (· = k) SendSignal.sendFileSizeSignal := by
  intro ctx next v source ran
  rw [show SendSignal.sendFileSizeSignal.run ctx = _ from drop ctx source] at ran
  cases ran
  exact source

private theorem limit_check {k : KernelData}
    (drop : ∀ ctx : Context, ctx.kernel = k → SendSignal.sendFileSizeSignal ctx = .ok ((),ctx))
    (md file limit pos count) : NoRetry k (limitRefusal? md file limit pos count) := by
  have sizeSignal : NoRetry k failAtFileSizeLimit := by
    unfold failAtFileSizeLimit
    refine finish ?_ (fun _ => NoGrowth.pure _)
    intro ctx origin sid start pages rest bad
    rw [show SendSignal.sendFileSizeSignal.run ctx = _ from drop ctx origin] at bad
    contradiction
  unfold limitRefusal?
  split
  · refine finish ?_ (fun _ => NoGrowth.pure _)
    unfold WriteError.readAtFileSizeLimit
    refine before (lift peek_error) (by apply WriteActions.KernelKeeps.peekError) ?_
    intro peeked
    split
    · split
      · first | exact sizeSignal | exact finish sizeSignal (fun _ => NoGrowth.pure _)
      · apply lift
        repeat' first | apply before_size | packet
    · exact sizeSignal
  · apply lift
    repeat' first | apply before_size | packet

local macro "packet_safe" : tactic => `(tactic| first
  | apply select | apply applied | apply resource | apply before_seal | apply before_size
  | apply device | apply unsealed | apply holds | exact current_task | apply file_choice | packet)

private theorem checked {k table} (d : DescriptorContext k table) (pos cnt) :
    NoGrowth (checkWrite "write" d pos cnt) := by
  unfold checkWrite transferSupport
  repeat' packet


end WriteBufferChecks
end ProvableZdr.Gate.Proof.Files
