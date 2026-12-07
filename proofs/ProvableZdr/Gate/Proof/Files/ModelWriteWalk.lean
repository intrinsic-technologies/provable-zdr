import ProvableZdr.Gate.Proof.Files.WriteDescriptorResult

/-! # A value-aware walk of `write(2)` on a regular file

`WriteActions.descriptor_kernel_result` discards the returned value on every
path that leaves the kernel alone. The model-file facts need that value: each
such path returns a negative errno, so a positive count identifies a transfer. -/

namespace ProvableZdr.Gate.Proof.Files.ModelWrite
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open WriteActions (KernelKeeps KernelReturns)

/-- Linux's error returns. -/
abbrev Neg (v : BitVec 64) : Prop := v.toInt < 0

/-- A successful step keeps the kernel property and yields a value in `good`. -/
def Yields (base : KernelData → Prop) {α : Type} (good : α → Prop) (act : SysM α) : Prop :=
  ∀ {ctx next v}, base ctx.kernel → act.run ctx = .ok (v,next) → base next.kernel ∧ good v

namespace Yields
variable {base : KernelData → Prop} {α β : Type}

theorem ret {good : α → Prop} (x : α) (h : good x) : Yields base good (pure x) := by
  rintro _ _ _ pre ⟨⟩; exact ⟨pre,h⟩

theorem stop {good : α → Prop} (err : Stop) : Yields base good (throw err : SysM α) := by
  rintro _ _ _ _ ⟨⟩

theorem seq {good : β → Prop} {act : SysM α} {f : α → SysM β}
    (one : KernelKeeps base act) (two : ∀ v, Yields base good (f v)) : Yields base good (act >>= f) := by
  intro ctx next value pre ok
  rw [StateT.run_bind] at ok
  cases ran : act.run ctx with
  | error err => rw [ran] at ok; contradiction
  | ok p => obtain ⟨v,mid⟩ := p; rw [ran] at ok; exact two v (one pre ran) ok

theorem chain {mid : α → Prop} {good : β → Prop} {act : SysM α} {f : α → SysM β}
    (one : Yields base mid act) (two : ∀ v, mid v → Yields base good (f v)) :
    Yields base good (act >>= f) := by
  intro ctx next value pre ok
  rw [StateT.run_bind] at ok
  cases ran : act.run ctx with
  | error err => rw [ran] at ok; contradiction
  | ok p =>
    obtain ⟨v,between⟩ := p
    rw [ran] at ok
    obtain ⟨kept,fact⟩ := one pre ran
    exact two v fact kept ok

end Yields

theorem returns_chain {pre : KernelData → Prop} {post : BitVec 64 → KernelData → Prop} {α : Type}
    {mid : α → Prop} {act : SysM α} {tail : α → SysM Outcome}
    (step : Yields pre mid act) (rest : ∀ x, mid x → KernelReturns pre post (tail x)) :
    KernelReturns pre post (act >>= tail) := by
  intro ctx last out prior result
  rw [StateT.run_bind] at result
  cases ran : act.run ctx with
  | error err => rw [ran] at result; contradiction
  | ok pair =>
    obtain ⟨v,between⟩ := pair
    rw [ran] at result
    obtain ⟨kept,fact⟩ := step prior ran
    exact rest v fact kept result

theorem errno_neg (e : WriteError) : Neg e.toErrno.result := by cases e <;> decide

theorem neg_of_some {o : Option (BitVec 64)} {r : BitVec 64} (h : ∀ x, o = some x → Neg x)
    (e : o = some r) : Neg r := h r e

theorem effect_value {base : KernelData → Prop} {e : LinuxUser.Syscalls.Effect} (same : base e.kernel) :
    Yields base (· = e.value) (applyEffect e) := by
  rintro _ _ _ pre ⟨⟩; exact ⟨same,rfl⟩

private theorem mapped {α β} {act : SysM α} (f : α → β) {base} (kept : KernelKeeps base act) :
    KernelKeeps base (f <$> act) := by
  intro ctx next value pre ok
  rw [StateT.run_map] at ok
  cases ran : act.run ctx with
  | error err => rw [ran] at ok; contradiction
  | ok p =>
    obtain ⟨v,mid⟩ := p
    rw [ran] at ok
    cases ok
    exact kept pre ran

local macro "keep_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.answer
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.peek
  | with_reducible exact KernelKeeps.peekError
  | with_reducible apply KernelKeeps.readIf
  | with_reducible apply KernelKeeps.access
  | with_reducible apply KernelKeeps.before_seal
  | with_reducible apply KernelKeeps.limit
  | with_reducible apply KernelKeeps.holds
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible apply mapped
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

/-- Copy of the private `WriteActions.ceiling`. -/
private theorem ceiling {base : KernelData → Prop} (md) :
    KernelKeeps base (WriteError.readBeforeSizeCeiling md) := by
  unfold WriteError.readBeforeSizeCeiling WriteError.read
  repeat' keep_step

/-- Copy of the private `WriteActions.choice`. -/
private theorem choice {base : KernelData → Prop} (call pos kernel context md regular) :
    KernelKeeps base (writeTransferChoice call pos kernel context md regular) := by
  unfold writeTransferChoice WriteError.read
  repeat' keep_step

/-- The refusal results of the size and seal checks: an errno when present. -/
abbrev Refusal (o : Option (BitVec 64)) : Prop := ∀ r, o = some r → Neg r

theorem refusal_none : Refusal none := by intro r e; cases e

theorem refusal_some {r : BitVec 64} (h : Neg r) : Refusal (some r) := by intro x e; cases e; exact h

private theorem some_neg {base : KernelData → Prop} {act : SysM (BitVec 64)} (one : Yields base Neg act) :
    Yields base Refusal (act >>= fun v => pure (some v)) := by
  with_reducible exact Yields.chain one (fun v h => Yields.ret _ (refusal_some h))

private theorem some_errno {base : KernelData → Prop} {act : SysM WriteError} (one : KernelKeeps base act) :
    Yields base Refusal (act >>= fun f => pure (some f.toErrno.result)) := by
  with_reducible exact Yields.seq one (fun f => Yields.ret _ (refusal_some (errno_neg f)))

private theorem some_effect {base : KernelData → Prop} {e : LinuxUser.Syscalls.Effect}
    (same : base e.kernel) (neg : Neg e.value) :
    Yields base Refusal (applyEffect e >>= fun v => pure (some v)) := by
  with_reducible exact Yields.chain (effect_value same) (fun v h => Yields.ret _ (refusal_some (h ▸ neg)))

private theorem same_neg {base : KernelData → Prop} {act : SysM (BitVec 64)} (one : Yields base Neg act) :
    Yields base Neg (act >>= fun v => pure v) := by
  with_reducible exact Yields.chain one (fun v h => Yields.ret v h)

private theorem fail_limit {base : KernelData → Prop}
    (signal : KernelKeeps base SendSignal.sendFileSizeSignal) : Yields base Neg failAtFileSizeLimit := by
  unfold failAtFileSizeLimit
  with_reducible exact Yields.seq signal (fun _ => Yields.ret _ (by decide))

private theorem at_limit {base : KernelData → Prop}
    (signal : KernelKeeps base SendSignal.sendFileSizeSignal) (md) :
    Yields base Neg (WriteError.readAtFileSizeLimit md) := by
  unfold WriteError.readAtFileSizeLimit
  repeat' ((try dsimp only) <;> first
    | with_reducible exact fail_limit signal
    | with_reducible exact same_neg (fail_limit signal)
    | with_reducible exact Yields.ret _ (errno_neg _)
    | with_reducible apply Yields.stop
    | with_reducible exact ceiling _
    | with_reducible refine Yields.seq ?_ (fun _ => ?_)
    | keep_step)

/-- A size refusal is an errno. -/
private theorem limit_refusal {base : KernelData → Prop}
    (signal : KernelKeeps base SendSignal.sendFileSizeSignal) (md opened lim pos request) :
    Yields base Refusal (limitRefusal? md opened lim pos request) := by
  unfold limitRefusal?
  repeat' ((try dsimp only) <;> first
    | with_reducible exact some_neg (at_limit signal _)
    | with_reducible exact some_errno (ceiling _)
    | with_reducible exact Yields.ret _ refusal_none
    | split)

/-- The immutable-file refusal (lean-x86) is an errno: `EPERM`, or the failure Linux
reported before it. -/
private theorem immutable_refusal {base : KernelData → Prop} (call md) :
    Yields base Refusal (immutableRefusal? call md) := by
  unfold immutableRefusal? WriteError.read
  repeat' ((try dsimp only) <;> first
    | with_reducible exact Yields.ret _ refusal_none
    | with_reducible exact Yields.ret _ (refusal_some (errno_neg _))
    | with_reducible exact Yields.ret _ (refusal_some (by decide))
    | with_reducible apply Yields.stop
    | with_reducible refine Yields.seq ?_ (fun _ => ?_)
    | keep_step)

/-- Every refusal before the transfer, including the seal refusal that strips
set-ID bits first, is an errno. -/
private theorem known_refusal {k context} (known : WriteKnownContext k context)
    {base : KernelData → Prop} (signal : KernelKeeps base SendSignal.sendFileSizeSignal) (call md cred)
    (strip : base (k.removeFilePrivileges context.file cred)) :
    Yields base Refusal (known.refusal? call md cred) := by
  unfold WriteKnownContext.refusal? writeRefusal?
  with_reducible refine Yields.chain (limit_refusal signal _ _ _ _ _) (fun o h => ?_)
  repeat' ((try dsimp only) <;> first
    | with_reducible exact Yields.ret _ (refusal_some (neg_of_some (by assumption) rfl))
    | ((with_reducible refine some_effect ?_ ?_) <;> first | exact strip | exact errno_neg _)
    | with_reducible exact Yields.ret _ refusal_none
    | with_reducible apply Yields.stop
    | with_reducible refine Yields.seq ?_ (fun _ => ?_)
    | keep_step)

/-- Copy of the private `WriteActions.support`. -/
private theorem support {k table} {base : KernelData → Prop} (d : DescriptorContext k table) (field) :
    KernelKeeps base (transferSupport "write" d field) := by
  unfold transferSupport
  repeat' first | with_reducible apply KernelKeeps.stop | with_reducible apply KernelKeeps.ret | split

/-- `vfs_write`'s three refusals are errnos. -/
theorem checked_value {k table} {base : KernelData → Prop} (d : DescriptorContext k table) (pos cnt) :
    Yields base (fun r : Except (BitVec 64) (WriteBuffer d pos cnt) => ∀ e, r = .error e → Neg e)
      (checkWrite "write" d pos cnt) := by
  unfold checkWrite
  repeat' ((try dsimp only) <;> first
    | with_reducible exact Yields.ret _ (by intro e h; cases h; decide)
    | with_reducible exact Yields.ret _ (by intro e h; cases h)
    | with_reducible apply support
    | with_reducible refine Yields.seq ?_ (fun _ => ?_)
    | keep_step)

/-- `WriteActions.file_kernel_result` with the value of each quiet return, and
with the source buffer of each admitted transfer. -/
theorem file_value_result {k : KernelData} {table : FileTable} {base : KernelData → Prop}
    {post : BitVec 64 → KernelData → Prop}
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64)
    (signal : KernelKeeps base SendSignal.sendFileSizeSignal)
    (unchanged : ∀ v k, Neg v → base k → post v k)
    (strip : ∀ file, fileContext? k d = some file → ∀ cred, base (k.removeFilePrivileges file.file cred))
    (applyWrite : ∀ ctx : Write.FileTarget.Context k table, fileContext? k d = some ctx.toFileContext →
      ctx.space = space → ctx.buffer = buffer.toNat → ctx.request = count.toNat → ∀ choice,
      let e := Write.effect k (.file ctx) choice
      post e.value e.kernel) :
    KernelReturns base post (Write.executeFile d space buffer count) := by
  unfold Write.executeFile
  split
  · rename_i f found
    repeat' ((try dsimp only) <;> first
      | (apply KernelReturns.effect; exact applyWrite _ found rfl rfl rfl _)
      | with_reducible exact KernelReturns.pureResult _ (fun k old => unchanged _ k (by decide) old)
      | with_reducible exact KernelReturns.pureResult _ (fun k old => unchanged _ k (neg_of_some (by assumption) rfl) old)
      | with_reducible apply KernelReturns.reject
      | ((with_reducible refine returns_chain (known_refusal _ signal _ _ _ ?_) (fun _ _ => ?_)); exact strip f found _)
      | with_reducible refine returns_chain (limit_refusal signal _ _ _ _ _) (fun _ _ => ?_)
      | with_reducible refine returns_chain (immutable_refusal _ _) (fun _ _ => ?_)
      | with_reducible apply WriteActions.direct
      | with_reducible refine KernelReturns.before ?_ (fun _ => ?_)
      | with_reducible apply choice
      | with_reducible apply WriteActions.device
      | with_reducible apply WriteActions.unsealed
      | keep_step)
  · apply KernelReturns.reject

/-- Copy of the private `WriteActions.dispatch_file`. -/
private theorem dispatch_file {pre post k table} (d : DescriptorContext k table)
    {id : FileId} (file : d.openFile.target = .file id)
    (space : AddressSpace) (buffer count : BitVec 64) (access : WriteBuffer d buffer.toNat count.toNat)
    (regular : KernelReturns pre post (Write.executeFile d space buffer count)) :
    KernelReturns pre post (FileOperations.write d space buffer count access) := by
  unfold FileOperations.write
  split <;> first | exact regular | simp_all

/-- `WriteActions.descriptor_kernel_result` with the value of each quiet return
and the address space the handler selected. -/
theorem descriptor_value_result {pre : KernelData → Prop} {post : BitVec 64 → KernelData → Prop}
    (args : Write.Arguments) {ctx last : Context} {out}
    (unchanged : ∀ value k, Neg value → pre k → post value k)
    (handle : ∀ table, ctx.kernel.currentFileTable? = some table → ∀ d : DescriptorContext ctx.kernel table,
      d.descriptor = args.descriptor.toNat → (∃ id, d.openFile.target = .file id) ∧
      ∀ space, ctx.kernel.currentSpace? = some space →
        KernelReturns pre post (Write.executeFile d space args.buffer args.count))
    (old : pre ctx.kernel) (ran : (Write.execute args).run ctx = .ok (out,last)) :
    ∃ value, out = .returns value ∧ post value last.kernel := by
  unfold Write.execute getFileTable getAddressSpace at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases tab : ctx.kernel.currentFileTable? with
  | none => rw [tab] at ran; contradiction
  | some table =>
    rw [tab] at ran
    simp only [StateT.run_pure,pure_bind] at ran
    cases sp : ctx.kernel.currentSpace? with
    | none => rw [sp] at ran; contradiction
    | some space =>
      rw [sp] at ran
      simp only [StateT.run_pure,pure_bind] at ran
      unfold descriptorContext? at ran
      split at ran
      · simp only [StateT.run_pure,pure_bind] at ran; cases ran
        exact ⟨_,rfl,unchanged _ _ (by decide) old⟩
      · rename_i entry desc
        split at ran
        · simp only [StateT.run_pure,pure_bind] at ran; cases ran
          exact ⟨_,rfl,unchanged _ _ (by decide) old⟩
        · rename_i f opened
          let d : DescriptorContext ctx.kernel table := ⟨_,entry,f,desc,opened⟩
          obtain ⟨⟨id,target⟩,file⟩ := handle table tab d rfl
          simp only [StateT.run_pure,pure_bind] at ran
          apply (returns_chain (checked_value d _ _) (fun result neg => ?_)) old ran
          cases result with
          | error e => exact KernelReturns.pureResult _ (fun k o => unchanged _ k (neg _ rfl) o)
          | ok valid => exact dispatch_file d target _ _ _ valid (file space sp)

end ProvableZdr.Gate.Proof.Files.ModelWrite
