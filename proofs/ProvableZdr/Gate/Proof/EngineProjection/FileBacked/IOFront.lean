import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Reading
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Control

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.EngineReplay
open BufferAction

/-- A single attempt of the syscall body. Exit completion supplies its own
live-layout proof even when an inline exit has discarded the address space. -/
def Attempt (base : KernelData) (c : Context) (op : SysM Outcome) : Prop :=
  (∀ {last x}, op.run c = .ok (x,last) → x ≠ .exits → CopyStep base last.kernel) ∧
  (∀ {i a n r}, op.run c = .error (.input (.grewStack i a n r)) → StackAt base ⟨i⟩ (a+n))

theorem Attempt.ofAction {base c op} (h : BufferAction base op) (prior : CopyStep base c.kernel) : Attempt base c op :=
  ⟨fun ran _ => h.ok prior ran,fun failed => h.grew prior failed⟩

theorem Attempt.getAt {c base} {f : Context → SysM Outcome} (h : Attempt base c (f c)) :
    Attempt base c (get >>= f) := h

theorem Attempt.bindAt {α : Type} {base c} {op : SysM α} {f : α → SysM Outcome}
    (h : BufferAction base op) (prior : CopyStep base c.kernel)
    (tail : ∀ {v mid}, op.run c = .ok (v,mid) → Attempt base mid (f v)) : Attempt base c (op >>= f) := by
  constructor
  · intro d out ran active
    obtain ⟨_,_,one,two⟩ := run_bind_ok ran
    exact (tail one).1 two active
  · intro i a n r bad
    rcases KWalk.run_bind_error bad with first | ⟨_,_,one,two⟩
    · exact h.grew prior first
    · exact (tail one).2 two

theorem Attempt.front {c : Context} {fd : Nat} {f : (tab : FileTable) → AddressSpace →
    Option (DescriptorContext c.kernel tab) → SysM Outcome}
    (tail : ∀ {tab} sp d {mid : Context}, c.kernel.currentFileTable? = some tab → mid.kernel = c.kernel →
      Attempt c.kernel mid (f tab sp d)) :
    Attempt c.kernel c (getFileTable >>= fun tab => getAddressSpace >>= fun sp =>
      descriptorContext? c.kernel tab fd >>= fun d => f tab sp d) := by
  have tableAct : BufferAction c.kernel getFileTable := by unfold getFileTable; repeat' buffer_step
  apply Attempt.bindAt tableAct (.tables rfl)
  intro tab c1 ht
  obtain ⟨same,found⟩ := Transfers.run_getFileTable ht
  subst c1
  apply Attempt.bindAt (quietPacket (fun _ => Sub.IoRetry.GrewWalk.Own.space)) (.tables rfl)
  intro sp c2 hs
  have eq := Walk.Reads.space hs
  have desc : BufferAction c.kernel (descriptorContext? c.kernel tab fd) := by
    unfold descriptorContext?; repeat' buffer_step
  apply Attempt.bindAt desc (.tables (congrArg memoryTables eq))
  intro d c3 hd
  exact tail sp d found ((Walk.Reads.descriptor _ _ _ hd).trans eq)

private theorem support {base k : KernelData} {tab} (name : String) (d : DescriptorContext k tab)
    (field : OpenTarget.Properties → TransferSupport) : BufferAction base (transferSupport name d field) := by
  unfold transferSupport
  repeat' buffer_step

macro "transfer_checks" : tactic => `(tactic| repeat' first | with_reducible apply support | buffer_step)

theorem checkReadBuf {base k : KernelData} {tab} (name : String) (d : DescriptorContext k tab) (b n : Nat) :
    BufferAction base (checkRead name d b n) := by unfold checkRead; transfer_checks

theorem checkReadVec {base k : KernelData} {tab} (name : String) (d : DescriptorContext k tab) :
    BufferAction base (checkReadVector name d) := by unfold checkReadVector; transfer_checks

theorem checkWriteBuf {base k : KernelData} {tab} (name : String) (d : DescriptorContext k tab) (b n : Nat) :
    BufferAction base (checkWrite name d b n) := by unfold checkWrite; transfer_checks

theorem checkWriteVec {base k : KernelData} {tab} (name : String) (d : DescriptorContext k tab) :
    BufferAction base (checkWriteVector name d) := by unfold checkWriteVector; transfer_checks

/-- Each growing-stack restart uses the original operation again. Exiting
outcomes bypass the ordinary page-layout postcondition. -/
theorem attemptRetries {op : SysM Outcome} {ctx last : Context} {v : Outcome} (h : KernelLayout ctx.kernel)
    (body : ∀ {c : Context}, KernelFrame.Grows ctx.kernel c.kernel → Attempt c.kernel c op)
    (ran : (growingStacks op).run ctx = .ok (v,last)) (active : v ≠ .exits) : KernelLayout last.kernel := by
  apply KernelFrame.stack_retries_with (S := fun k => KernelLayout k ∧ KernelFrame.Grows ctx.kernel k)
    (Q := fun x k => x ≠ .exits → KernelLayout k) ⟨h,.refl⟩ _ _ ran active
  · intro c i a n r m prior failed upper
    exact ⟨prior.1.grow _ _ _ _ _ (((body prior.2).2 failed).anon prior.1 upper), .grow prior.2 _ _ _ _ upper⟩
  · intro c out val prior actual live
    exact ((body prior.2).1 actual live).layout prior.1

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
