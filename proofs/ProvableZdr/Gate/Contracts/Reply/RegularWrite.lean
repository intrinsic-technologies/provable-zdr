import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Contracts.Launch.ForkCall
import LinuxUserProofs.VM.DescriptorAccess

namespace ProvableZdr.Gate.Contracts.Reply
open LinuxUser Syscalls Syscalls.Files LinuxUserProofs

/-- The regular-file handler has error and success returns. The VFS choices
may change the return value and the resulting kernel, but cannot install a wait. -/
private def OnlyReturns (body : SysM Outcome) : Prop :=
  ∀ ctx last out, body.run ctx = .ok (out,last) → ∃ value, out = .returns value

private theorem returns_bind {α : Type} {a : SysM α} {k : α → SysM Outcome}
    (next : ∀ x, OnlyReturns (k x)) : OnlyReturns (a >>= k) := by
  intro ctx last out ran
  obtain ⟨x,mid,_,tail⟩ := Attempt.run_bind_ok ran
  exact next x mid last out tail

private theorem returns_pure (v : BitVec 64) : OnlyReturns (pure (.returns v)) := by
  intro ctx last out ran
  exact ⟨v,(congrArg Prod.fst (Except.ok.inj ran)).symm⟩

private theorem returns_map (a : SysM (BitVec 64)) : OnlyReturns (Outcome.returns <$> a) := by
  intro ctx last out ran
  change (a ctx).map (fun p => (Outcome.returns p.1,p.2)) = .ok (out,last) at ran
  cases result : a ctx with
  | error err => simp [result,Except.map] at ran
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    simp [result,Except.map] at ran
    exact ⟨v,ran.1.symm⟩

private theorem returns_throw (err : Stop) : OnlyReturns (throw err) := by
  intro ctx last out ran
  contradiction

theorem regular_write_returns {kernel table} (d : DescriptorContext kernel table)
    (space : AddressSpace) (buffer count : BitVec 64) {ctx last out}
    (ran : (Write.executeFile d space buffer count).run ctx = .ok (out,last)) :
    ∃ value, out = .returns value := by
  suffices result : OnlyReturns (Write.executeFile d space buffer count) from result _ _ _ ran
  unfold Write.executeFile
  repeat' first
    | exact returns_map _
    | exact returns_throw _
    | exact returns_pure _
    | split
    | (apply returns_bind; intro x)
    | dsimp only

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- A successful dispatch at a known descriptor either returns directly or
runs that description's VFS method. This includes calls rejected by checkWrite. -/
theorem write_method {ctx last : Context} {table space out} (d : DescriptorContext ctx.kernel table)
    (args : Write.Arguments) (fd : args.descriptor.toNat = d.descriptor)
    (tables : ctx.kernel.currentFileTable? = some table) (mapped : ctx.kernel.currentSpace? = some space)
    (ran : (Write.execute args).run ctx = .ok (out,last)) :
    (∃ value, out = .returns value) ∨ ∃ mid access,
      (FileOperations.write d space args.buffer args.count access).run mid = .ok (out,last) := by
  have tab : getFileTable.run ctx = .ok (table,ctx) := by
    simp [getFileTable,StateT.run_bind,tables]; rfl
  have sp : getAddressSpace.run ctx = .ok (space,ctx) := by
    simp [getAddressSpace,StateT.run_bind,mapped]; rfl
  have lookup : (descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d,ctx) := by
    cases d with
    | mk n entry opened found file => exact VM.descriptorContext_run _ _ n entry opened ctx found file
  simp only [Write.execute,StateT.run_bind,StateT.run_get,pure_bind,tab,ok_bind,sp,fd,lookup] at ran
  cases checked : (checkWrite "write" d args.buffer.toNat args.count.toNat).run ctx with
  | error why => rw [checked] at ran; contradiction
  | ok pair =>
    obtain ⟨test,mid⟩ := pair
    rw [checked,ok_bind] at ran
    cases test with
    | error value => exact .inl ⟨value,(congrArg Prod.fst (Except.ok.inj ran)).symm⟩
    | ok access => exact .inr ⟨mid,access,ran⟩

private theorem blocked_kernel {k raw answers cpu result number handler}
    (catalogued : catalog.lookup number = some handler)
    (ran : Syscalls.execute k number raw answers cpu = .ok result)
    {ctx : Context} (body : (handler raw).run {kernel := k, answers, cpu} = .ok (result.outcome,ctx))
    (blocked : result.outcome = .blocked) : result.kernel = ctx.kernel := by
  rw [blocked] at body
  have wrapped : (withDriverReleaseOnReturn (handler raw)).run {kernel := k, answers, cpu} = .ok (.blocked,ctx) := by
    unfold withDriverReleaseOnReturn
    rw [StateT.run_bind,body]
    rfl
  unfold Syscalls.execute at ran
  rw [catalogued] at ran
  unfold runOutcome at ran
  dsimp only at ran
  rw [wrapped] at ran
  simp only [bind,Except.bind] at ran
  split at ran
  · contradiction
  · cases ran
    rfl

/-- Stack growth can retry the syscall with a different address space.
The descriptor table and open description survive each retry. On a blocked
outcome even the post-dispatch kernel is that of the actual VFS method. -/
theorem write_dispatch_method {k table answers cpu result} {raw : RawArguments}
    (d : DescriptorContext k table) (fd : (raw.arg1.setWidth 32).toNat = d.descriptor)
    (files : k.currentFileTable? = some table) (ran : Syscalls.execute k 1 raw answers cpu = .ok result) :
    (∃ value, result.outcome = .returns value) ∨
      ∃ (origin : KernelData) (actual : DescriptorContext origin table) (mid last : Context)
        (space : AddressSpace), ∃ access, actual.entry = d.entry ∧ actual.openFile = d.openFile ∧
        (FileOperations.write actual space raw.arg2 raw.arg3 access).run mid = .ok (result.outcome,last) ∧
        (result.outcome = .blocked → result.kernel = last.kernel) := by
  let action := Write.execute (Write.Arguments.decode raw)
  let B := fun (kk : KernelData) => kk.currentFileTable? = some table ∧ kk.openFiles = k.openFiles
  have atOne : catalog.lookup (1 : BitVec 64) = some (fun args => growingStacks (Write.execute (.decode args))) := rfl
  obtain ⟨wrapped,body⟩ := Proof.catalog_body_run atOne ran
  have post := Attempt.growing_stacks_post action B (fun out kk => ∃ ctx last, B ctx.kernel ∧
      action.run ctx = .ok (out,last) ∧ kk = last.kernel)
    (fun ctx out next same exec => ⟨ctx,next,same,exec,rfl⟩)
    (by intro kk id start count perm kind held; unfold StackGrowth.grow; split <;> exact held)
    (ctx := {kernel := k,answers,cpu}) ⟨files,rfl⟩ body
  obtain ⟨ctx,last,same,exec,finalKernel⟩ := post
  let actual : DescriptorContext ctx.kernel table := ⟨d.descriptor,d.entry,d.openFile,
    d.descriptorPresent,same.2 ▸ d.openFilePresent⟩
  cases mp : ctx.kernel.currentSpace? with
  | none =>
    have tab : getFileTable.run ctx = .ok (table,ctx) := by
      simp [getFileTable,StateT.run_bind,same.1]; rfl
    have missing : getAddressSpace.run ctx = .error .currentSpaceMissing := by
      simp [getAddressSpace,StateT.run_bind,mp]; rfl
    simp only [action,Write.execute,StateT.run_bind,StateT.run_get,pure_bind,tab,ok_bind,missing] at exec
    contradiction
  | some space =>
    obtain done | ⟨mid,access,method⟩ := write_method actual _ fd same.1 mp exec
    · exact .inl done
    · exact .inr ⟨_,actual,mid,last,space,access,rfl,rfl,method,
        fun blocked => (blocked_kernel atOne ran body blocked).trans finalKernel⟩

end ProvableZdr.Gate.Contracts.Reply
