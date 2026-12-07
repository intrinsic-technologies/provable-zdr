import ProvableZdr.Gate.Proof.Files.ModelWriteWalk
import ProvableZdr.Gate.Proof.Files.WeightsWriteTasks
import LinuxUserProofs.VM.SyscallCommon
import LinuxUserProofs.VM.StackGrowth

/-! # The kernel effect of `write(2)` on the model inode

A completed SYS_write through a descriptor of inode 7 either returns an errno
or zero with the inode's storage untouched, or returns a positive count after
storing that many bytes of the caller's buffer at the description's position.
The handler may first have grown the caller's stack. -/

namespace ProvableZdr.Gate.Proof.Files.ModelWrite
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open WriteActions (KernelKeeps KernelReturns)

/-- What one run of the handler did to the inode storage of the kernel `k` it
started from. The second case is the only one that returns a positive value. -/
def Body (k : KernelData) (buffer : Nat) (f : OpenFile) (v : BitVec 64) (u : KernelData) : Prop :=
  ((Neg v ∨ v = 0) ∧ u.fileSystem.contents = k.fileSystem.contents ∧ u.backing = k.backing) ∨
  ∃ space count size pages, k.currentSpace? = some space ∧ 0 < count ∧ count ≤ maxRwCount ∧
    v = BitVec.ofNat 64 count ∧ k.fileSystem.contents.get? 7 = some (.known size pages) ∧
    (space.readPrefix k.backing .read buffer count).bytes.length = count ∧
    u.fileSystem.contents = (k.writeFile 7 (if f.hasFlag OpenFlags.O_APPEND then size else f.offset)
      (space.readPrefix k.backing .read buffer count).bytes).fileSystem.contents ∧
    u.backing = (k.writeFile 7 (if f.hasFlag OpenFlags.O_APPEND then size else f.offset)
      (space.readPrefix k.backing .read buffer count).bytes).backing

/-- The states a call can run its handler from: the entry state, grown by each
stack fault of an earlier run of the same handler. -/
inductive Grown {α : Type} (body : SysM α) (k : KernelData) : KernelData → Prop
  | same : Grown body k k
  | grow {u : KernelData} {sid start count rest : Nat} {stack : AddressSpace.Mapping} :
      Grown body k u →
      (∃ c : Context, c.kernel = u ∧ body.run c = .error (.input (.grewStack sid start count rest))) →
      u.mappingAt? ⟨sid⟩ ((start + count) * BackingStore.pageSize) = some stack →
      Grown body k (StackGrowth.grow u ⟨sid⟩ start count stack.permissions stack.kind)

/-- Growth leaves the file tree and every allocated page alone. -/
theorem Grown.frame {α : Type} {body : SysM α} {k u : KernelData} (grown : Grown body k u) :
    u.fileSystem = k.fileSystem ∧ k.backing.nextPage ≤ u.backing.nextPage ∧
      ∀ p, p < k.backing.nextPage → ∀ off, off < BackingStore.pageSize →
        u.backing.read p off = k.backing.read p off := by
  induction grown with
  | same => exact ⟨rfl,Nat.le_refl _,fun _ _ _ _ => rfl⟩
  | @grow u sid start count rest stack _ _ _ ih =>
    obtain ⟨tree,cursor,bytes⟩ := ih
    refine ⟨?_,?_,?_⟩
    · rw [← tree]; unfold StackGrowth.grow; split <;> rfl
    · rw [VM.stackGrowth_nextPage]; exact Nat.le_trans cursor (Nat.le_add_right _ _)
    · intro p allocated off inPage
      rw [VM.stackGrowth_read_below _ _ _ _ _ _ _ _ (Nat.lt_of_lt_of_le allocated cursor) inPage]
      exact bytes p allocated off inPage

private theorem wrote_storage (k : KernelData) (file : FileId) (pos : Nat) (bytes : List UInt8) (cred id opened n) :
    (((k.writeFile file pos bytes).removeFilePrivileges file cred).setOpenFileOffset id opened n).fileSystem.contents =
        (k.writeFile file pos bytes).fileSystem.contents ∧
      (((k.writeFile file pos bytes).removeFilePrivileges file cred).setOpenFileOffset id opened n).backing =
        (k.writeFile file pos bytes).backing := ⟨rfl,rfl⟩

private theorem prefix_full {space : AddressSpace} {backing : BackingStore} {address request count : Nat}
    (fits : count ≤ (space.readPrefix backing .read address request).bytes.length) (le : count ≤ request) :
    (space.readPrefix backing .read address count).bytes.length = count := by
  rw [VM.readPrefix_take space backing .read count request address le, List.length_take]
  exact Nat.min_eq_left fits

/-- Each admitted reply choice on inode 7, as an effect on the inode storage. -/
theorem effect_body {k : KernelData} {table : FileTable} (ctx : Write.FileTarget.Context k table)
    (model : ctx.file = 7) (selected : k.currentSpace? = some ctx.space)
    (choice : Write.FileTarget.Choice k ctx) :
    Body k ctx.buffer ctx.openFile (Write.effect k (.file ctx) choice).value
      (Write.effect k (.file ctx) choice).kernel := by
  have transfer (regular : WriteRegularContext k ctx.toTransfer) (count : Nat) (positive : count ≠ 0)
      (bounded : count ≤ regular.bound) (cred id opened n) :
      Body k ctx.buffer ctx.openFile (BitVec.ofNat 64 count)
        (((k.writeFile ctx.file regular.effectivePosition (writeTransferBytes k ctx.toTransfer count)).removeFilePrivileges
          ctx.file cred).setOpenFileOffset id opened n) := by
    have bound := regular.bound_eq
    have readable := regular.readablePrefix_eq
    dsimp only at bound
    have present : k.fileSystem.contents.get? 7 = some (.known regular.size regular.pages) := by
      have found := regular.contentsPresent
      change k.fileSystem.contents.get? ctx.file = _ at found
      rwa [model] at found
    refine .inr ⟨ctx.space,count,regular.size,regular.pages,selected,Nat.pos_of_ne_zero positive,by omega,rfl,
      present,?_,?_⟩
    · apply prefix_full (request := ctx.request)
      · change count ≤ (ctx.toTransfer.space.readPrefix k.backing .read ctx.toTransfer.buffer ctx.toTransfer.request).bytes.length
        omega
      · change count ≤ ctx.toTransfer.request
        omega
    · rw [model]
      exact wrote_storage k 7 _ _ cred id opened n
  cases choice with
  | failedBeforeTransfer failure =>
    simp only [Write.effect,file_write_eq]
    split <;> exact .inl ⟨.inl (errno_neg failure),rfl,rfl⟩
  | transferred success =>
    simp only [Write.effect,file_write_eq]
    split
    · exact .inl ⟨.inr rfl,rfl,rfl⟩
    · rename_i positive
      exact transfer success.regular _ positive success.count.bounded _ _ _ _
  | stoppedDuringTransfer stopped =>
    simp only [Write.effect,file_write_eq]
    split
    · rename_i none
      refine .inl ⟨.inl (errno_neg stopped.error),?_,?_⟩ <;> rw [none] <;> rfl
    · rename_i positive
      exact transfer stopped.regular _ positive stopped.written.property _ _ _ _

/-- One run of the handler from `ctx.kernel`. -/
private theorem body {f : OpenFile} (args : Write.Arguments) {ctx last : Context} {out}
    (target : f.target = .file 7) (desc : WriteDescription ctx.kernel args.descriptor.toNat f)
    (drops : ∀ c : Context, writeSignalView c.kernel = writeSignalView ctx.kernel →
      SendSignal.sendFileSizeSignal c = .ok ((),c))
    (ran : (Write.execute args).run ctx = .ok (out,last)) :
    ∃ value, out = .returns value ∧ Body ctx.kernel args.buffer.toNat f value last.kernel ∧
      writeSignalView last.kernel = writeSignalView ctx.kernel := by
  let base := fun u : KernelData => u.fileSystem.contents = ctx.kernel.fileSystem.contents ∧
    u.backing = ctx.kernel.backing ∧ writeSignalView u = writeSignalView ctx.kernel
  have signal : KernelKeeps base SendSignal.sendFileSizeSignal := by
    intro before after result prior step
    rw [show SendSignal.sendFileSizeSignal.run before = .ok ((),before) from drops before prior.2.2] at step
    cases step
    exact prior
  have quiet : ∀ v u, Neg v → base u →
      Body ctx.kernel args.buffer.toNat f v u ∧ writeSignalView u = writeSignalView ctx.kernel :=
    fun v u neg kept => ⟨.inl ⟨.inl neg,kept.1,kept.2.1⟩,kept.2.2⟩
  apply descriptor_value_result (pre := base)
    (post := fun v u => Body ctx.kernel args.buffer.toNat f v u ∧ writeSignalView u = writeSignalView ctx.kernel)
    args quiet _ ⟨rfl,rfl,rfl⟩ ran
  intro table present d number
  have opened : d.openFile = f := desc table present d number
  have file : d.openFile.target = .file 7 := opened ▸ target
  refine ⟨⟨_,file⟩,fun space selected => ?_⟩
  apply file_value_result d space args.buffer args.count signal quiet
  · intro _ _ _
    exact ⟨rfl,rfl,rfl⟩
  · intro context found sp buf _ choice
    have same := context_description found
    have described : context.openFile = f := by
      rw [← opened, ← same]
    have model : context.file = 7 := by
      have named := context.targetIsFile
      rw [described,target] at named
      exact (OpenTarget.file.inj named).symm
    have effect := effect_body context model (sp ▸ selected) choice
    rw [buf,described] at effect
    exact ⟨effect,weights_effect_signal_view context choice⟩

/-- The handler under its stack-growth retries. -/
private theorem retry {k : KernelData} {f : OpenFile} (args : Write.Arguments) {ctx last : Context} {out}
    (target : f.target = .file 7) (desc : WriteDescription ctx.kernel args.descriptor.toNat f)
    (drops : ∀ c : Context, writeSignalView c.kernel = writeSignalView k →
      SendSignal.sendFileSizeSignal c = .ok ((),c))
    (grown : Grown (Write.execute args) k ctx.kernel) (same : writeSignalView ctx.kernel = writeSignalView k)
    (ran : (growingStacks (Write.execute args)).run ctx = .ok (out,last)) :
    ∃ value k', out = .returns value ∧ Grown (Write.execute args) k k' ∧
      Body k' args.buffer.toNat f value last.kernel ∧ writeSignalView last.kernel = writeSignalView k := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at desc grown same ran
  generalize answersEq : ctx.answers = answers at ran
  clear stateEq answersEq fuelEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · rename_i sid start count rest failed
      dsimp only at ran
      split at ran
      · rename_i stack mapped
        exact ih _ (desc.grow _ _ _ _ _) (grown.grow ⟨_,rfl,failed⟩ mapped)
          (by unfold StackGrowth.grow; split <;> exact same) _ ran
      · contradiction
    · rename_i value mid handler
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      obtain ⟨v,returned,effect,view⟩ := body (last := mid) args target desc
        (fun c seen => drops c (seen.trans same)) handler
      exact ⟨v,_,returned,grown,effect,view.trans same⟩
    · contradiction

/-- Invert an accepted SYS_write through a descriptor of inode 7, across its
stack retries and the driver sweep. -/
theorem model_write_dispatch {k : KernelData} {raw : RawArguments} {answers cpu r} {f : OpenFile}
    (target : f.target = .file 7) (desc : WriteDescription k (raw.arg1.setWidth 32).toNat f)
    (drops : ∀ c : Context, writeSignalView c.kernel = writeSignalView k →
      SendSignal.sendFileSizeSignal c = .ok ((),c))
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) :
    ∃ v k' last, r.outcome = .returns v ∧
      Grown (Write.execute (Write.Arguments.decode raw)) k k' ∧ Body k' raw.arg2.toNat f v last ∧
      r.kernel.fileSystem = last.fileSystem ∧ r.kernel.backing = last.backing ∧
      r.kernel.tasks = k.tasks ∧ r.kernel.processes = k.processes := by
  obtain ⟨v,last,space,post,_,⟨k',grown,effect,view⟩,returned,sweep,eq⟩ := write_dispatch_return
    (property := fun v u => ∃ k', Grown (Write.execute (Write.Arguments.decode raw)) k k' ∧
      Body k' raw.arg2.toNat f v u ∧ writeSignalView u = writeSignalView k) ran
    (fun step => by
      obtain ⟨value,k',out,grown,effect,view⟩ := retry _ target desc drops .same rfl step
      exact ⟨value,out,k',grown,effect,view⟩)
  obtain ⟨_,tree,back⟩ := driver_frame sweep
  refine ⟨v,k',last.kernel,returned,grown,effect,?_,?_,?_,?_⟩
  · rw [eq]; exact tree
  · rw [eq]; exact back
  · rw [eq]; exact (driver_tasks sweep).trans (congrArg Prod.fst view)
  · rw [eq]; exact (driver_processes sweep).trans (congrArg (fun v => v.2.1) view)

end ProvableZdr.Gate.Proof.Files.ModelWrite
