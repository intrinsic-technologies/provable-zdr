import Lean
import ProvableZdr.Gate.Contracts.Cleanup.Prefix
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepMach
import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Proof.Machine.ChildPipe
import ProvableZdr.Gate.Img.Fn.f_400100
import ProvableZdr.Gate.Img.Fn.f_400160
import ProvableZdr.Gate.Img.Fn.f_400220
import LinuxUserProofs.VM.Close
import LinuxUserProofs.VM.UserMemory
import LinuxUserProofs.VM.KvmRelease
import ProvableZdr.Gate.Proof.Files.PrivateCopy

/-! # Syscall wrapper and kernel reply proofs for `pipe2`, `write`, and `close` in request prep

Simulates all three syscall wrappers called along `0x402bdf..0x4036db` before `.deadlines`:
* `f_400100` (`pipe2`, nr 293) for `fildes ∈ {0x451080, 0x451088, 0x451090}`, `flags = 0x80000`:
  establishes `Pipe0Slot` on the first call, preserves it on calls 2 and 3, tracks `q.pipes`,
  and records `q.setupFailed = true` on any negative return.
* `f_400160` (`write`, nr 1) on the fresh empty input pipe `id0` (`1 ≤ count ≤ 0x3fe`):
  proves `Pipe.writeChunks {} count true = [count]`, so the syscall never blocks, never returns
  `-4`, and either returns a negative non-`-4` error (setting `setupFailed = true`) or returns
  `count` in one shot while preserving `Pipe0CloseSlot`.
* `f_400220` (`close`, nr 3) on `fd0` (`Pipe0CloseSlot`): proves it returns `0` and sets
  `q.inputClosed = true`. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge LinuxUser.Syscalls LinuxUser.Syscalls.Files
open X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.Lift CryptoBridge CallSetup

open Lean in
local macro "obsFn%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))

/-! ## Shared BSS page, `SysM`, `completeSyscall`, wrapper `RET`, and `observe` helpers -/

private theorem bss_page_props {h s w} (inv : Invariant installed h s w) (addr len : Nat)
    (lo : 0x408000 ≤ addr) (hi : addr + len ≤ 0x554728) (pos : len ≠ 0)
    (samePage : addr + len ≤ (addr / BackingStore.pageSize + 1) * BackingStore.pageSize) :
    ∃ space m bp,
      s.external.space? ⟨0⟩ = some space ∧
      space.mappingAt? addr = some m ∧ m.backing = some bp ∧
      m.permissions.write = true ∧ m.permissions.read = true ∧
      bp < s.external.backing.nextPage ∧ m.kind = .privateAnonymous ∧
      space.accessiblePrefix s.external.backing .read addr len = len ∧
      space.accessiblePrefix s.external.backing .write addr len = len ∧
      s.external.pastEndStop? ⟨0⟩ .read addr len = none ∧
      s.external.pastEndStop? ⟨0⟩ .write addr len = none := by
  let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have bound : addr - 0x408000 < bss.memsz := by change addr - 0x408000 < 0x14c728; omega
  obtain ⟨space, m, bp, vm, page, back, perm, alloc, _⟩ :=
    inv.endpoint.refined.machine.images.segment member bound
  have eqAddr : bss.vaddr + (addr - 0x408000) = addr := by change 0x408000 + (addr - 0x408000) = addr; omega
  rw [eqAddr] at page
  have wPerm : m.permissions.write = true := by rw [perm]; decide
  have rPerm : m.permissions.read = true := by rw [perm]; decide
  have kind := inv.endpoint.refined.machine.privateWrites.anonymous space vm _ m page wPerm
  have allocB : m.backing.any s.external.backing.allocated = true := by
    simp [back, BackingStore.allocated, alloc]
  have sp1 : BackingStore.pagesSpanned addr len = 1 := by
    unfold BackingStore.pagesSpanned
    unfold BackingStore.pageSize at samePage ⊢; omega
  have mkAcc : ∀ acc, m.permissions.allows acc = true →
      space.accessiblePrefix s.external.backing acc addr len = len := by
    intro acc ha
    have ka : m.kernelAllows acc = true := by
      cases st : m.fileState <;> simp [AddressSpace.Mapping.kernelAllows,
        AddressSpace.Mapping.present, ha, back]
    have hmap : space.mapping? (addr / BackingStore.pageSize) = some m := page
    simp [AddressSpace.accessiblePrefix, pos, sp1, AddressSpace.accessiblePrefix.go,
      hmap, ka, allocB, Nat.min_eq_left samePage]
  have accR := mkAcc .read (by simp [AddressSpace.Permissions.allows, rPerm])
  have accW := mkAcc .write (by simp [AddressSpace.Permissions.allows, wPerm])
  have noPastR : s.external.pastEndStop? ⟨0⟩ .read addr len = none := by
    unfold KernelData.pastEndStop?; simp [vm, accR, guard, failure, Alternative.failure]
  have noPastW : s.external.pastEndStop? ⟨0⟩ .write addr len = none := by
    unfold KernelData.pastEndStop?; simp [vm, accW, guard, failure, Alternative.failure]
  exact ⟨space, m, bp, vm, page, back, wPerm, rPerm, alloc, kind, accR, accW, noPastR, noPastW⟩

private theorem bss_copyFilePages_self {k : KernelData} {space : AddressSpace} {m : AddressSpace.Mapping}
    {addr len : Nat} (vm : k.space? ⟨0⟩ = some space) (page : space.mappingAt? addr = some m)
    (kind : m.kind = .privateAnonymous)
    (samePage : addr + len ≤ (addr / BackingStore.pageSize + 1) * BackingStore.pageSize) :
    k.copyFilePages ⟨0⟩ addr len = k := by
  unfold KernelData.copyFilePages
  split
  · rfl
  · rename_i hne
    have sp1 : BackingStore.pagesSpanned addr len = 1 := by
      unfold BackingStore.pagesSpanned
      unfold BackingStore.pageSize at samePage ⊢; omega
    rw [sp1]
    unfold KernelData.copyFilePages.go
    have mp0 : space.mapping? (addr / KernelData.pageSize) = some m := page
    have spCopyNone : space.copyFilePage k.backing (addr / KernelData.pageSize) = none := by
      unfold AddressSpace.copyFilePage; simp [mp0, kind]
    have kfNone : k.copyFilePage ⟨0⟩ (addr / KernelData.pageSize) = none := by
      unfold KernelData.copyFilePage
      simp only [vm, Option.bind_eq_bind, Option.bind_some, spCopyNone, Option.bind_none]
    rw [kfNone]
    simp only [Option.getD_none, KernelData.copyFilePages.go]
    split <;> try rfl
    split <;> try rfl
    split <;> rfl

private theorem checkStackGrowth_noop_prep {task : Task} {space : AddressSpace}
    {access : AddressSpace.Access} {addr len : Nat} {c : Context}
    (vm : c.kernel.space? task.space = some space)
    (acc : space.accessiblePrefix c.kernel.backing access addr len = len) :
    ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor) task access addr len).run c =
      .ok ((), c) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [vm]
  dsimp only
  rw [acc]
  simp only [beq_self_eq_true, ite_true]
  rfl

private theorem checkUserAccess_noop_prep {task : Task} {space : AddressSpace}
    {access : AddressSpace.Access} {addr len : Nat} {c : Context}
    (cur : c.kernel.currentTask? = some task) (sp0 : task.space = ⟨0⟩)
    (vm : c.kernel.space? ⟨0⟩ = some space)
    (acc : space.accessiblePrefix c.kernel.backing access addr len = len)
    (noPast : c.kernel.pastEndStop? ⟨0⟩ access addr len = none) :
    (checkUserAccess access addr len).run c = .ok ((), c) := by
  unfold checkUserAccess checkUserAccessFor
  simp only [StateT.run_bind, StateT.run_get, pure_bind, cur, sp0, noPast,
    Option.isSome_none, Bool.false_eq_true, ite_false]
  exact checkStackGrowth_noop_prep (by rw [sp0]; exact vm) acc

private theorem growingStacks_single_prep {α : Type} (body : SysM α) (ctx : Context)
    (notGrow : ∀ e, body.run {ctx with failedGrowths := some []} = .error e →
      ∀ sp st cnt rem, e ≠ .input (.grewStack sp st cnt rem)) :
    (∀ e, body.run {ctx with failedGrowths := some []} = .error e →
      (growingStacks body).run ctx = .error e) ∧
    (∀ v mid, body.run {ctx with failedGrowths := some []} = .ok (v, mid) →
      (growingStacks body).run ctx = .ok (v, {mid with failedGrowths := ctx.failedGrowths})) := by
  have unfoldGrow : (growingStacks body).run ctx =
      (privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.growingStacksFrom)
        body ctx (ctx.answers.length + 1) ctx.kernel ctx.answers := rfl
  constructor
  · intro e herr
    rw [unfoldGrow]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.growingStacksFrom))))
    rw [herr]
    cases e with
    | input re =>
      cases re with
      | grewStack sp st cnt rem => exact (notGrow _ herr sp st cnt rem rfl).elim
      | _ => rfl
    | _ => rfl
  · intro v mid hok
    rw [unfoldGrow]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.growingStacksFrom))))
    rw [hok]

private theorem sysM_bind_ok_prep {α β : Type} {m : SysM α} {f : α → SysM β} {c c' : Context} {b : β}
    (h : (m >>= f).run c = .ok (b, c')) :
    ∃ a mid, m.run c = .ok (a, mid) ∧ (f a).run mid = .ok (b, c') := by
  rw [StateT.run_bind] at h
  cases hm : m.run c with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem sysM_bind_err_prep {α β : Type} {m : SysM α} {f : α → SysM β} {c : Context} {err : Stop}
    (h : (m >>= f).run c = .error err) :
    m.run c = .error err ∨ ∃ a mid, m.run c = .ok (a, mid) ∧ (f a).run mid = .error err := by
  rw [StateT.run_bind] at h
  cases hm : m.run c with
  | error e => rw [hm] at h; cases h; exact .inl rfl
  | ok p => rw [hm] at h; exact .inr ⟨p.1, p.2, rfl, h⟩

private theorem readAnswer_ok_prep {ctx c' : Context} {a : Answer}
    (h : readAnswer.run ctx = .ok (a, c')) :
    c'.kernel = ctx.kernel ∧ c'.events = ctx.events ∧ c'.failedGrowths = ctx.failedGrowths := by
  cases ctx with | mk k ans ev fg cpu =>
  cases ans with
  | nil => cases h
  | cons x xs => cases h; exact ⟨rfl, rfl, rfl⟩

private theorem readAnswer_err_no_grow {ctx : Context} {err : Stop}
    (h : readAnswer.run ctx = .error err) :
    ∀ sp st cnt rem, err ≠ .input (.grewStack sp st cnt rem) := by
  cases ctx with | mk k ans ev fg cpu =>
  cases ans with
  | nil => cases h; intro _ _ _ _ bad; cases bad
  | cons x xs => cases h

private def NoGrow {α : Type} (m : SysM α) : Prop :=
  ∀ ctx err, m.run ctx = .error err → ∀ sp st cnt rem, err ≠ .input (.grewStack sp st cnt rem)

private def KeepsEvents {α : Type} (m : SysM α) : Prop :=
  ∀ ctx v c', m.run ctx = .ok (v, c') → c'.events = ctx.events

private theorem NoGrow.pure {α} (a : α) : NoGrow (Pure.pure a : SysM α) := by
  intro _ _ h; cases h

private theorem NoGrow.get : NoGrow (MonadState.get : SysM Context) := by
  intro _ _ h; cases h

private theorem NoGrow.throw {α} {e : Stop} (hne : ∀ sp st cnt rem, e ≠ .input (.grewStack sp st cnt rem)) :
    NoGrow (MonadExcept.throw e : SysM α) := by
  intro _ _ h; cases h; exact hne

private theorem NoGrow.readAnswer : NoGrow readAnswer :=
  fun _ _ h => readAnswer_err_no_grow h

private theorem NoGrow.bind {α β} {m : SysM α} {f : α → SysM β}
    (hm : NoGrow m) (hf : ∀ a, NoGrow (f a)) : NoGrow (m >>= f) := by
  intro ctx err h
  rcases sysM_bind_err_prep h with h1 | ⟨a, mid, _, h2⟩
  · exact hm ctx err h1
  · exact hf a mid err h2

private theorem NoGrow.ite {α} {c : Prop} [Decidable c] {t e : SysM α}
    (ht : NoGrow t) (he : NoGrow e) : NoGrow (if c then t else e) := by
  split <;> assumption

private theorem NoGrow.dite {α} {c : Prop} [Decidable c] {t : c → SysM α} {e : ¬ c → SysM α}
    (ht : ∀ h, NoGrow (t h)) (he : ∀ h, NoGrow (e h)) : NoGrow (if h : c then t h else e h) := by
  split
  · exact ht _
  · exact he _

private theorem KeepsEvents.pure {α} (a : α) : KeepsEvents (Pure.pure a : SysM α) := by
  intro _ _ _ h; cases h; rfl

private theorem KeepsEvents.get : KeepsEvents (MonadState.get : SysM Context) := by
  intro _ _ _ h; cases h; rfl

private theorem KeepsEvents.throw {α} (e : Stop) : KeepsEvents (MonadExcept.throw e : SysM α) := by
  intro _ _ _ h; cases h

private theorem KeepsEvents.readAnswer : KeepsEvents readAnswer :=
  fun _ _ _ h => (readAnswer_ok_prep h).2.1

private theorem KeepsEvents.bind {α β} {m : SysM α} {f : α → SysM β}
    (hm : KeepsEvents m) (hf : ∀ a, KeepsEvents (f a)) : KeepsEvents (m >>= f) := by
  intro ctx b c' h
  obtain ⟨a, mid, h1, h2⟩ := sysM_bind_ok_prep h
  exact (hf a mid b c' h2).trans (hm ctx a mid h1)

private theorem KeepsEvents.ite {α} {c : Prop} [Decidable c] {t e : SysM α}
    (ht : KeepsEvents t) (he : KeepsEvents e) : KeepsEvents (if c then t else e) := by
  split <;> assumption

private theorem KeepsEvents.dite {α} {c : Prop} [Decidable c] {t : c → SysM α} {e : ¬ c → SysM α}
    (ht : ∀ h, KeepsEvents (t h)) (he : ∀ h, KeepsEvents (e h)) :
    KeepsEvents (if h : c then t h else e h) := by
  split
  · exact ht _
  · exact he _

private theorem except_bind_ok {α β : Type} {a : α} {f : α → Except Stop β} :
    (Except.ok a >>= f) = f a := rfl

private theorem NoGrow.discardAnswer : NoGrow (discard LinuxUser.Syscalls.readAnswer : SysM PUnit) := by
  rintro ⟨k, answers, events, failed, cpu⟩ err ran
  cases answers <;> cases ran <;> (intro _ _ _ _ bad; cases bad)

private theorem KeepsEvents.discardAnswer :
    KeepsEvents (discard LinuxUser.Syscalls.readAnswer : SysM PUnit) := by
  rintro ⟨k, answers, events, failed, cpu⟩ v c' ran
  cases answers <;> cases ran; rfl

/-- lean-x86: `pipe2` first reads an optional leading `ENFILE`/`ENOMEM` answer
(`Pipe.Allocation.read`). The read never grows the stack and keeps the events. -/
private theorem NoGrow.allocation : NoGrow Pipe.Allocation.read := by
  unfold Pipe.Allocation.read readLeadingError? peekError? peekAnswer?
  repeat' first
    | with_reducible exact NoGrow.discardAnswer
    | with_reducible exact NoGrow.get
    | with_reducible exact NoGrow.readAnswer
    | with_reducible apply NoGrow.pure
    | ((with_reducible apply NoGrow.throw) <;> (intro _ _ _ _ bad; cases bad))
    | with_reducible refine NoGrow.bind ?_ (fun _ => ?_)
    | with_reducible apply NoGrow.dite
    | with_reducible apply NoGrow.ite
    | split
    | intro

private theorem KeepsEvents.allocation : KeepsEvents Pipe.Allocation.read := by
  unfold Pipe.Allocation.read readLeadingError? peekError? peekAnswer?
  repeat' first
    | with_reducible exact KeepsEvents.discardAnswer
    | with_reducible exact KeepsEvents.get
    | with_reducible exact KeepsEvents.readAnswer
    | with_reducible apply KeepsEvents.pure
    | with_reducible apply KeepsEvents.throw
    | with_reducible refine KeepsEvents.bind ?_ (fun _ => ?_)
    | with_reducible apply KeepsEvents.dite
    | with_reducible apply KeepsEvents.ite
    | split
    | intro

/-- lean-x86: a pipe write first reads its `Pipe.WriteChoice`, which only reads answers. -/
private theorem readsWriteChoice (n : Nat) : ProvableZdr.Gate.Proof.Walk.Reads (Pipe.WriteChoice.read n) := by
  have discarded : ProvableZdr.Gate.Proof.Walk.Reads (discard LinuxUser.Syscalls.readAnswer : SysM PUnit) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
    cases answers <;> cases ran; rfl
  unfold Pipe.WriteChoice.read peekAnswers
  repeat' first | with_reducible exact discarded | reads_step

private theorem NoGrow.writeChoice (n : Nat) : NoGrow (Pipe.WriteChoice.read n) := by
  unfold Pipe.WriteChoice.read peekAnswers
  repeat' ((try dsimp only) <;> first
    | with_reducible exact NoGrow.discardAnswer
    | with_reducible exact NoGrow.get
    | with_reducible exact NoGrow.readAnswer
    | with_reducible apply NoGrow.pure
    | ((with_reducible apply NoGrow.throw) <;> (intro _ _ _ _ bad; cases bad))
    | with_reducible refine NoGrow.bind ?_ (fun _ => ?_)
    | with_reducible apply NoGrow.dite
    | with_reducible apply NoGrow.ite
    | split
    | intro)

private theorem KeepsEvents.writeChoice (n : Nat) : KeepsEvents (Pipe.WriteChoice.read n) := by
  unfold Pipe.WriteChoice.read peekAnswers
  repeat' ((try dsimp only) <;> first
    | with_reducible exact KeepsEvents.discardAnswer
    | with_reducible exact KeepsEvents.get
    | with_reducible exact KeepsEvents.readAnswer
    | with_reducible apply KeepsEvents.pure
    | with_reducible apply KeepsEvents.throw
    | with_reducible refine KeepsEvents.bind ?_ (fun _ => ?_)
    | with_reducible apply KeepsEvents.dite
    | with_reducible apply KeepsEvents.ite
    | split
    | intro)

private theorem noGrow_recordedRequire {α : Type} (r : Recorded α) (f : MissingFact) :
    NoGrow (r.require f) := by
  unfold Recorded.require Recorded.requireExcept liftRequire
  cases r with
  | _ o =>
    cases o with
    | none => exact NoGrow.throw (by cases f <;> (intro _ _ _ _ bad; cases bad))
    | some a => exact NoGrow.pure a

private theorem keepsEvents_recordedRequire {α : Type} (r : Recorded α) (f : MissingFact) :
    KeepsEvents (r.require f) := by
  unfold Recorded.require Recorded.requireExcept liftRequire
  cases r with
  | _ o =>
    cases o with
    | none => exact KeepsEvents.throw _
    | some a => exact KeepsEvents.pure a

private theorem reads_err_no_grow_limit (r : Nat) : NoGrow (Files.resourceLimit r) := by
  unfold Files.resourceLimit getProcess
  apply NoGrow.bind
  · apply NoGrow.bind NoGrow.get; intro c
    cases c.kernel.currentProcess? with
    | none => exact NoGrow.throw (by intro _ _ _ _ bad; cases bad)
    | some p => exact NoGrow.pure p
  · intro p; exact noGrow_recordedRequire _ _

private theorem limit_keepsEvents (r : Nat) : KeepsEvents (Files.resourceLimit r) := by
  unfold Files.resourceLimit getProcess
  apply KeepsEvents.bind
  · apply KeepsEvents.bind KeepsEvents.get; intro c
    cases c.kernel.currentProcess? with
    | none => exact KeepsEvents.throw _
    | some p => exact KeepsEvents.pure p
  · intro p; exact keepsEvents_recordedRequire _ _

private theorem reads_err_no_grow_res (tbl : FileTable) (lim : Nat) (ceil : Option Nat) (minFd : Nat) :
    NoGrow (Files.DescriptorReservationChoice.read tbl lim ceil minFd) := by
  unfold Files.DescriptorReservationChoice.read
  apply NoGrow.bind NoGrow.readAnswer
  intro a
  cases a with
  | error e =>
    dsimp only
    apply NoGrow.ite
    · apply NoGrow.dite (fun _ => NoGrow.pure _) fun _ =>
        NoGrow.dite (fun _ => NoGrow.pure _) fun _ =>
          NoGrow.throw (by intro _ _ _ _ bad; cases bad)
    · apply NoGrow.ite
        (NoGrow.dite (fun _ => NoGrow.pure _) fun _ =>
          NoGrow.throw (by intro _ _ _ _ bad; cases bad))
        (NoGrow.throw (by intro _ _ _ _ bad; cases bad))
  | value fd =>
    dsimp only
    exact NoGrow.dite (fun _ => NoGrow.pure _) fun _ =>
      NoGrow.throw (by intro _ _ _ _ bad; cases bad)
  | _ => exact NoGrow.throw (by intro _ _ _ _ bad; cases bad)

private theorem res_keepsEvents (tbl : FileTable) (lim : Nat) (ceil : Option Nat) (minFd : Nat) :
    KeepsEvents (Files.DescriptorReservationChoice.read tbl lim ceil minFd) := by
  unfold Files.DescriptorReservationChoice.read
  apply KeepsEvents.bind KeepsEvents.readAnswer
  intro a
  cases a with
  | error e =>
    dsimp only
    apply KeepsEvents.ite
    · apply KeepsEvents.dite (fun _ => KeepsEvents.pure _) fun _ =>
        KeepsEvents.dite (fun _ => KeepsEvents.pure _) fun _ => KeepsEvents.throw _
    · apply KeepsEvents.ite
        (KeepsEvents.dite (fun _ => KeepsEvents.pure _) fun _ => KeepsEvents.throw _)
        (KeepsEvents.throw _)
  | value fd =>
    dsimp only
    exact KeepsEvents.dite (fun _ => KeepsEvents.pure _) fun _ => KeepsEvents.throw _
  | _ => exact KeepsEvents.throw _

private theorem checkShortCopy_props (count reach : Nat) (ctx : Context) :
    (∀ err, (checkShortCopyFault count reach).run ctx = .error err →
      ∀ sp st cnt rem, err ≠ .input (.grewStack sp st cnt rem)) ∧
    (∀ u c', (checkShortCopyFault count reach).run ctx = .ok (u, c') →
      c'.kernel = ctx.kernel ∧ c'.events = ctx.events) := by
  have hng : NoGrow (checkShortCopyFault count reach) := by
    unfold checkShortCopyFault
    apply NoGrow.ite
    · apply NoGrow.bind NoGrow.readAnswer
      intro a
      cases a with
      | error e =>
        dsimp only
        exact NoGrow.ite (NoGrow.throw (by intro _ _ _ _ bad; cases bad)) (NoGrow.pure ())
      | _ => exact NoGrow.throw (by intro _ _ _ _ bad; cases bad)
    · exact NoGrow.pure ()
  have hke : KeepsEvents (checkShortCopyFault count reach) := by
    unfold checkShortCopyFault
    apply KeepsEvents.ite
    · apply KeepsEvents.bind KeepsEvents.readAnswer
      intro a
      cases a with
      | error e =>
        dsimp only
        exact KeepsEvents.ite (KeepsEvents.throw _) (KeepsEvents.pure ())
      | _ => exact KeepsEvents.throw _
    · exact KeepsEvents.pure ()
  exact ⟨hng ctx, fun u c' hok => ⟨Walk.Reads.fault count reach hok, hke ctx u c' hok⟩⟩

private theorem withDriverRelease_noop_returns {body : SysM Outcome} {ctx mid : Context} {v : BitVec 64}
    (ran : body.run ctx = .ok (.returns v, mid)) (kvm : mid.kernel.allKvmReferenced = true)
    (cur : ∃ t, mid.kernel.currentTask? = some t) :
    (Syscalls.withDriverReleaseOnReturn body).run ctx = .ok (.returns v, mid) := by
  obtain ⟨t, ht⟩ := cur
  exact VM.withDriverReleaseOnReturn_run_returns body ctx mid v ran kvm (by rw [ht]; rfl)

private theorem withDriverRelease_err {body : SysM Outcome} {ctx : Context} {e : Stop}
    (ran : body.run ctx = .error e) :
    (Syscalls.withDriverReleaseOnReturn body).run ctx = .error e := by
  unfold Syscalls.withDriverReleaseOnReturn
  rw [StateT.run_bind, ran]; rfl

private theorem runOutcome_returns {k : KernelData} {answers : List Answer} {cpu}
    {body : SysM Outcome} {v : BitVec 64} {mid : Context} {r : Syscalls.Result}
    (ran : body.run { kernel := k, answers := answers, events := [], failedGrowths := none, cpu := cpu } =
      .ok (.returns v, mid))
    (hexec : Syscalls.runOutcome k answers body cpu = .ok r) :
    r = ⟨.returns v, mid.kernel, mid.events⟩ := by
  unfold Syscalls.runOutcome at hexec
  simp only [Bind.bind, Except.bind, ran] at hexec
  cases hEmpty : mid.answers.isEmpty with
  | false => simp [hEmpty, throw, throwThe, MonadExceptOf.throw] at hexec
  | true => simp [hEmpty, Pure.pure, Except.pure] at hexec; exact hexec.symm

private theorem runOutcome_err {k : KernelData} {answers : List Answer} {cpu}
    {body : SysM Outcome} {e : Stop} {r : Syscalls.Result}
    (ran : body.run { kernel := k, answers := answers, events := [], failedGrowths := none, cpu := cpu } = .error e)
    (hexec : Syscalls.runOutcome k answers body cpu = .ok r) : False := by
  unfold Syscalls.runOutcome at hexec
  simp only [Bind.bind, Except.bind, ran] at hexec
  cases hexec

private theorem map_outcome_returns {α : Type} {f : α → Outcome} {m : SysM α} {ctx mid : Context} {v : α}
    (h : m.run ctx = .ok (v, mid)) : (f <$> m).run ctx = .ok (f v, mid) := by
  change (m.run ctx).map (fun (a, s) => (f a, s)) = _; rw [h]; rfl

private theorem map_outcome_err {α : Type} {f : α → Outcome} {m : SysM α} {ctx : Context} {e : Stop}
    (h : m.run ctx = .error e) : (f <$> m).run ctx = .error e := by
  change (m.run ctx).map (fun (a, s) => (f a, s)) = _; rw [h]; rfl

private theorem pendingSyscall_transfer {k1 k2 : KernelData} {tid : Tid}
    (c : KernelData.PendingSyscall k1 tid) (cur : k2.current = some tid)
    (task : k2.task? tid = some c.task) :
    ∃ c2 : KernelData.PendingSyscall k2 tid,
      k2.pendingSyscall? tid = some c2 ∧ c2.task = c.task ∧ c2.entry = c.entry := by
  have hpres : (k2.task? tid).isSome = true := by rw [task]; rfl
  have htaskEq : (k2.task? tid).get hpres = c.task := by simp [task]
  have hpend : ((k2.task? tid).get hpres).phase.syscallEntry?.isSome = true := by
    rw [htaskEq]; exact c.pending
  refine ⟨⟨⟨hpres⟩, cur, hpend⟩, ?_, htaskEq, ?_⟩
  · unfold KernelData.pendingSyscall? KernelData.taskAt?
    simp only [hpres, ↓reduceDIte, Option.bind_eq_bind, Option.bind_some, cur]
    change (if pending : ((k2.task? tid).get hpres).phase.syscallEntry?.isSome = true then _ else none) = _
    rw [dite_eq_left hpend]; rfl
  · unfold KernelData.PendingSyscall.entry KernelData.PendingSyscall.task KernelData.TaskAt.task
    have : ∀ (t1 t2 : Task) (heq : t1 = t2) (p1 : t1.phase.syscallEntry?.isSome = true)
        (p2 : t2.phase.syscallEntry?.isSome = true),
        t1.phase.syscallEntry?.get p1 = t2.phase.syscallEntry?.get p2 := by
      rintro t _ rfl _ _; rfl
    exact this _ _ htaskEq _ _

/-- Complete a returning PID-1 syscall when `k` keeps PID 1 selected with no pending signals
and `rseqNotify = false`. -/
private theorem completeSyscall_return_prep {h s w u es v k} (inv : Invariant installed h s w)
    (mi : MachineInv s) {call : KernelData.PendingSyscall s.external pid1}
    (curK : k.current = some pid1) (taskK : k.task? pid1 = some call.task)
    (done : Engine.completeSyscall P s pid1 ⟨.returns v, k, []⟩ = .next u es) :
    u = VM.returned s call.entry v (k.setTask pid1 {call.task with phase := .user}) ∧ es = [] := by
  have oldTask : s.external.task? pid1 = some call.task := Option.get_mem call.present
  have noSig : call.task.signalPending = false := (Cleanup.pid1_signals_quiet inv).not_pending oldTask
  have noNot : call.task.rseqNotify = false := noNotify_of_machineInv mi oldTask
  obtain ⟨c2, pendK, c2Task, c2Entry⟩ := pendingSyscall_transfer call curK taskK
  have hret := done
  unfold Engine.completeSyscall Rseq.guardTransition at hret
  cases hkept : Rseq.areasKept s.external k with
  | false => simp [hkept] at hret
  | true =>
    simp only [hkept, ↓reduceIte, pendK] at hret
    cases hrc : (Errno.restartCode? v).isSome with
    | true =>
      -- A returned restart code is one of two gaps (lean-x86 clone-restart split).
      first
        | (simp only [hrc, ↓reduceIte] at hret; exact absurd hret ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next)
        | (simp [hrc] at hret; exact absurd hret ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next)
    | false =>
      simp only [hrc, Bool.false_eq_true, ite_false] at hret
      have resEq : Engine.resumeSyscall {s with external := k} c2
          (Engine.returnFromSyscall c2.entry v) =
          VM.returned s call.entry v (k.setTask pid1 {call.task with phase := .user}) := by
        unfold Engine.resumeSyscall Engine.returnFromSyscall VM.returned
        rw [c2Task, c2Entry]
        cases s; rfl
      rw [resEq] at hret
      let uTask : Task := {call.task with phase := .user}
      let retS : KernelState := VM.returned s call.entry v (k.setTask pid1 uTask)
      change Engine.deliverSignals P retS pid1 [] = .next u es at hret
      have lookup : retS.external.task? pid1 = some uTask := by
        simp [retS, VM.returned, task?_setTask]
      have curRet : retS.external.current = some pid1 := curK
      have noSigU : uTask.signalPending = false := noSig
      have noNotU : uTask.rseqNotify = false := noNot
      simp only [Engine.deliverSignals, lookup, noSigU, Bool.false_eq_true, ite_false] at hret
      revert hret
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Engine `LinuxUser.Engine.finishSignalDelivery))))
      intro hret
      simp only [Rseq.onUserReturn, Rseq.refreshIfNotified, curRet, beq_self_eq_true, lookup,
        Option.any_some, noNotU, Task.Phase.isUser, Bool.and_false,
        Bool.false_eq_true, ite_false] at hret
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj hret
      exact ⟨rfl, rfl⟩

/-- `returned` CPU register lookup: `rax = v`, and every other GPR `r ≠ .rax` equals `entry.context.get r`. -/
private theorem returned_reg_eq (s : KernelState) (entry : SyscallEntry) (v : BitVec 64)
    (k : KernelData) (r : Syntax.Reg) (hne : r ≠ .rax) :
    (VM.returned s entry v k).regValue r = entry.context.get r := by
  change (entry.complete v).get r = entry.context.get r
  simp only [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set]
  have hidx : r.fin.val ≠ Syntax.Reg.rax.fin.val := by cases r <;> simp_all [Syntax.Reg.fin]
  exact Vector.getElem_set_ne _ _ (by omega)

private theorem returned_rax (s : KernelState) (entry : SyscallEntry) (v : BitVec 64) (k : KernelData) :
    (VM.returned s entry v k).regValue .rax = v := by
  change (entry.complete v).get .rax = v
  simp [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set, Syntax.Reg.fin]

private theorem returned_rip (s : KernelState) (entry : SyscallEntry) (v : BitVec 64) (k : KernelData) :
    (VM.returned s entry v k).RIP = entry.returnPoint.rip := rfl

private theorem edge_call_returned {s u : KernelState} {answers : List Answer} {es : List Event}
    {c : KernelData.PendingSyscall s.external pid1} {nr : BitVec 64} {v : BitVec 64} {k : KernelData}
    (hpend : s.external.pendingSyscall? pid1 = some c)
    (hnr : Engine.syscallNumber c.entry.context = nr)
    (uEq : u = VM.returned s c.entry v (k.setTask pid1 {c.task with phase := .user})) :
    (Edge.mk s (.reply answers) u es).call =
      some ⟨pid1, nr.toNat, Engine.syscallArguments c.entry.context, some v.toInt⟩ := by
  have uT : u.external.task? pid1 = some {c.task with phase := .user} := by
    rw [uEq]; simp [VM.returned, task?_setTask]
  have hrax : (Machine.ThreadContext.capture u).get .rax = v := by
    rw [uEq]; exact returned_rax s c.entry v (k.setTask pid1 {c.task with phase := .user})
  unfold Edge.call
  simp only [c.selected, hpend, uT, hnr, hrax, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.map_some]

private theorem returned_solo {s u : KernelState} {entry : SyscallEntry} {v : BitVec 64}
    {k : KernelData} {t : Task}
    (uEq : u = VM.returned s entry v (k.setTask pid1 {t with phase := .user}))
    (curK : k.current = some pid1) (tasksK : k.tasks = s.external.tasks)
    (procsK : k.processes = s.external.processes)
    (only : VM.OnlyTask s pid1) (zomb : VM.NoExternalZombie s.external) : Solo pid1 u := by
  have uExt : u.external = k.setTask pid1 {t with phase := .user} := by rw [uEq]; rfl
  have uCur : u.external.current = some pid1 := by rw [uExt]; exact curK
  have uTask : u.external.task? pid1 = some {t with phase := .user} := by rw [uExt, task?_setTask]; simp
  refine ⟨uCur, ⟨{t with phase := .user}, uTask, rfl⟩, ?_, zomb.of_processes (by rw [uExt]; exact procsK)⟩
  intro tid task ht
  by_cases eq : tid = pid1
  · exact eq
  · rw [uExt, task?_setTask, ite_eq_right (Ne.symm eq)] at ht
    exact only tid task (by simpa only [KernelData.task?, tasksK] using ht)

/-- Generic `RET` (`0xc3`) step at any syscall wrapper (`0x400117`, `0x400170`, `0x400234`). -/
theorem wrapper_ret_step {h s w i u es pc retPC} (inv : Invariant installed h s w) (solo : Solo pid1 s)
    (hpc : pc = 0x400117 ∨ pc = 0x400170 ∨ pc = 0x400234) (atPC : s.RIP = pc)
    (hrsp : s.regValue .rsp = 0x4479c8) (sw : SlotWord s retPC)
    (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ u.RIP = retPC ∧ u.regValue .rsp = 0x4479d0 ∧
      (∀ (g : BitVec 5), g ≠ 4 → u.GPR[gprIndex g] = s.GPR[gprIndex g]) ∧
      u.external = s.external ∧ stackChange ⟨s, .run i, u, es⟩ = .pop ∧ es = [] := by
  have active := selected_of_solo_prep solo
  have m := inv.endpoint.refined.machine
  have hlo : 0x400000 ≤ s.RIP.toNat := by rw [atPC]; rcases hpc with rfl | rfl | rfl <;> decide
  have hhi : s.RIP.toNat < 0x407000 := by rw [atPC]; rcases hpc with rfl | rfl | rfl <;> decide
  have hop : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
    rw [atPC]; rcases hpc with rfl | rfl | rfl <;> decide
  obtain ⟨ord, pop, urip, ursp, ext⟩ := gate_ret_execution m active hlo hhi hop run
  have hes : es = [] := (Step.Result.next.inj (run.symm.trans ord.step)).2
  have htop : stackTop s = retPC := sw.stackTop_eq active hrsp
  have hsp : u.regValue .rsp = 0x4479d0 := by
    change stackPtr u = 0x4479d0
    rw [ursp]; change s.regValue .rsp + 8 = 0x4479d0; rw [hrsp]; decide
  have hregs : ∀ (g : BitVec 5), g ≠ 4 → u.GPR[gprIndex g] = s.GPR[gprIndex g] := by
    have gate := m.gateAt active hlo hhi
    have site : s.RIP ∈ retGuardRows.map RetGuardRow.pc := by
      rw [atPC]; rcases hpc with rfl | rfl | rfl <;> decide +kernel
    obtain ⟨r, _, atR⟩ := List.mem_map.mp site
    have pre := r.pre gate atR.symm i
    obtain ⟨task, live, _⟩ := m.user active
    have text : ∀ x ∈ codeRange s.RIP [0xc3], x ∈ Img.code := by
      rw [atPC]
      rcases hpc with rfl | rfl | rfl
      · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x117 1 <;> decide +kernel
      · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x170 1 <;> decide +kernel
      · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x234 1 <;> decide +kernel
    have fetch := m.fetch active text
    obtain ⟨code, low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
    have single : s.RIP.toNat ∉ ReleasePC.repeatString := by
      rw [atPC]; rcases hpc with rfl | rfl | rfl <;> decide +kernel
    obtain ⟨v, step, _, holds, _⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready single i)
      (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
      (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
      (refusal_of_codeAt s [0xc3] (by decide) code low)
    cases (Step.Result.next.inj (step.symm.trans run)).1
    intro g hg
    exact holds.agrees.agree (.reg g) (by intro hm; simp [retEffect_components] at hm; exact hg hm) rfl
  exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]), urip.trans htop, hsp, hregs, ext, pop, hes⟩

/-- `writeBytes` preserves `readByte?` outside `[addr .. addr + bytes.length)`. -/
private theorem writeBytes_readByte_away {space : AddressSpace} (sep : CryptoBridge.SeparateBacking space)
    {backing written : BackingStore} {addr : Nat} {bytes : List UInt8}
    (stored : space.writeBytes backing addr bytes = some written)
    {x : Nat} (away : ∀ j < bytes.length, x ≠ addr + j) :
    space.readByte? written .read x = space.readByte? backing .read x := by
  unfold AddressSpace.writeBytes at stored
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at stored
  obtain ⟨_, _, rfl⟩ := stored
  change space.readByte? (bytes.zipIdx.foldl (fun b pair => space.writeByte b (addr + pair.2) pair.1) backing) .read x = _
  apply List.foldlRecOn (motive := fun b : BackingStore => space.readByte? b .read x = space.readByte? backing .read x)
    bytes.zipIdx (fun b pair => space.writeByte b (addr + pair.2) pair.1) rfl
  rintro prev hread ⟨val, j⟩ mem
  have lt : j < bytes.length := (List.mem_zipIdx' mem).1
  have neq : x ≠ addr + j := away j lt
  rw [← hread]
  unfold AddressSpace.writeByte AddressSpace.readByte?
  cases res1 : space.resolve (addr + j) with
  | none => rfl
  | some t1 =>
    obtain ⟨m1, p1, o1⟩ := t1
    have o1Lt : o1 < BackingStore.pageSize := by
      unfold AddressSpace.resolve at res1
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at res1
      obtain ⟨_, _, _, _, h3⟩ := res1; obtain ⟨_, _, rfl⟩ := Prod.mk.inj h3
      exact Nat.mod_lt _ (by decide)
    have loc1 : LinuxUserProofs.Memory.location space (addr + j) = some (p1, o1) := by
      simp [LinuxUserProofs.Memory.location, res1]
    cases res2 : space.resolve x with
    | none => rfl
    | some t2 =>
      obtain ⟨m2, p2, o2⟩ := t2
      have o2Lt : o2 < BackingStore.pageSize := by
        unfold AddressSpace.resolve at res2
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at res2
        obtain ⟨_, _, _, _, h3⟩ := res2; obtain ⟨_, _, rfl⟩ := Prod.mk.inj h3
        exact Nat.mod_lt _ (by decide)
      have loc2 : LinuxUserProofs.Memory.location space x = some (p2, o2) := by
        simp [LinuxUserProofs.Memory.location, res2]
      have neP : (p1, o1) ≠ (p2, o2) := by
        intro same; obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        exact neq (sep x (addr + j) (p1, o1) loc2 loc1)
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · congr 1
        rw [LinuxUserProofs.Memory.read_write prev p1 o1 p2 o2 val o1Lt o2Lt]
        simp [neP]
      · rfl

/-- `writeBytes` reads back `bytes[j]` at `addr + j` on a single allocated BSS page. -/
private theorem writeBytes_readByte_self {space : AddressSpace} (sep : CryptoBridge.SeparateBacking space)
    {backing written : BackingStore} {addr : Nat} {m : AddressSpace.Mapping} {bp : BackingStore.PageId}
    {bytes : List UInt8}
    (page : space.mappingAt? addr = some m) (back : m.backing = some bp)
    (rPerm : m.permissions.read = true) (alloc : bp < backing.nextPage)
    (samePage : addr + bytes.length ≤ (addr / BackingStore.pageSize + 1) * BackingStore.pageSize)
    (stored : space.writeBytes backing addr bytes = some written)
    (j : Nat) (hj : j < bytes.length) :
    space.readByte? written .read (addr + j) = some bytes[j] := by
  have locAt : ∀ k < bytes.length, space.resolve (addr + k) = some (m, bp, (addr + k) % BackingStore.pageSize) := by
    intro k hk
    have hdiv : (addr + k) / BackingStore.pageSize = addr / BackingStore.pageSize := by
      unfold BackingStore.pageSize at samePage ⊢; omega
    unfold AddressSpace.resolve
    have hm : space.mappingAt? (addr + k) = some m := by
      change space.mapping? ((addr + k) / BackingStore.pageSize) = some m
      rw [hdiv]; exact page
    rw [hm]; simp [back]
  have hb := VM.byte_writeBytes_self stored
    (fun k hk => ⟨bp, (addr + k) % BackingStore.pageSize, by simp [LinuxUserProofs.Memory.location, locAt k hk], alloc⟩)
    (fun a ha b hb hne cell fa fb => hne (by
      have heq := sep (addr + a) (addr + b) cell fa fb; omega))
    j hj
  unfold AddressSpace.readByte?
  rw [locAt j hj]
  have hr : m.permissions.allows .read = true := by simp [AddressSpace.Permissions.allows, rPerm]
  simp only [Option.bind_eq_bind, Option.bind_some, hr, ↓reduceIte]
  exact congrArg some (by simpa [LinuxUserProofs.Memory.byte, LinuxUserProofs.Memory.location, locAt j hj] using hb)

private theorem littleEndianBytes_get (n j : Nat) (hj : j < 4) :
    (littleEndianBytes n 4)[j]'(by simp [littleEndianBytes]; omega) = UInt8.ofNat (n >>> (8 * j)) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [littleEndianBytes, Nat.shiftRight_eq_div_pow]

private theorem little_littleEndianBytes_4 {n : Nat} (hlt : n < 2^32) :
    Spec.Gate.little (octets (littleEndianBytes n 4)) = n := by
  have hlist : (octets (littleEndianBytes n 4)).toList =
      [UInt8.ofNat (n / 1), UInt8.ofNat (n / 256), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 16777216)] := by
    have hsz : (octets (littleEndianBytes n 4)).size = 4 := by
      simp [octets, littleEndianBytes, ByteArray.size]
    unfold ByteArray.toList
    iterate 5 (rw [ByteArray.toList.loop]; simp only [hsz, Nat.reduceLT, Nat.reduceAdd,
      ite_true, ite_false, Nat.lt_irrefl])
    simp [octets, littleEndianBytes, ByteArray.get!, List.range, List.range.loop]
  unfold Spec.Gate.little
  rw [hlist]
  have htoNat (k : Nat) : (UInt8.ofNat k).toNat = k % 256 := by
    simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
  simp only [List.foldr_cons, List.foldr_nil, htoNat]
  omega

private theorem freshPipe_ne {k : KernelData} {id : PipeId} {p : LinuxUser.Pipe}
    (h : k.pipe? id = some p) : k.freshPipe ≠ id := by
  intro eq
  have hmem : k.freshPipe ∈ k.pipes := by
    rw [eq]; exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some h)
  unfold KernelData.freshPipe at hmem
  cases top : k.pipes.maxKey? with
  | none =>
    rw [top] at hmem
    have hemp : k.pipes.contains 0 = false :=
      Std.TreeMap.contains_of_isEmpty (Std.TreeMap.maxKey?_eq_none_iff.mp top)
    rw [Std.TreeMap.contains_iff_mem.mpr hmem] at hemp; cases hemp
  | some highest =>
    rw [top] at hmem
    have le := (Std.TreeMap.maxKey?_eq_some_iff_mem_and_forall.mp top).2 _ hmem
    revert le
    simp [compare, compareOfLessAndEq]

private theorem mapEpolls_get?_pipe (of : OpenFileTable) (g : Epoll.State → Epoll.State)
    {oid : OpenFileId} {f : OpenFile} {id : PipeId}
    (h : of.openFiles.get? oid = some f) (hp : f.target = .pipe id) :
    (of.mapEpolls g).openFiles.get? oid = some f := by
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  have h' : of.openFiles[oid]? = some f := by simpa only [Std.TreeMap.get?_eq_getElem?] using h
  rw [h']
  simp [hp, OpenTarget.testEpoll]

private theorem installed_pipe_ne_of_occupied {table : FileTable} {limit fd rd : Nat}
    (occ : table.occupied fd = true) (low : table.LowestFree limit 0 rd) : fd ≠ rd := by
  intro eq; subst eq
  have hfree := (lowestFree_spec low).1
  rw [occ] at hfree; cases hfree

private theorem installed_pipe_ne_of_occupied2 {table : FileTable} {limit fd rd wr : Nat}
    {ent : DescriptorEntry}
    (occ : table.occupied fd = true) (low : (table.insert rd ent).LowestFree limit 0 wr) : fd ≠ wr := by
  intro eq; subst eq
  have hfree := (lowestFree_spec low).1
  rw [occupied_insert, occ] at hfree
  simp at hfree

private theorem table_occupied_of_descriptorFile {s : KernelState} {t : Task} {table : FileTable}
    {fd : Nat} {f : OpenFile}
    (ht : s.external.task? pid1 = some t) (htbl : s.external.fileTable? t.fileTable = some table)
    (hfd : descriptorFile? s pid1 fd = some f) : table.occupied fd = true := by
  simp only [descriptorFile?, ht, htbl, Option.bind_eq_bind, Option.bind_some] at hfd
  cases hent : table.descriptors.get? fd with
  | none => rw [hent] at hfd; cases hfd
  | some e =>
    have hmem : fd ∈ table.descriptors := Std.TreeMap.mem_iff_isSome_getElem?.mpr (by
      rw [← Std.TreeMap.get?_eq_getElem?, hent]; rfl)
    simp [FileTable.occupied, hmem]

private theorem openFile_ne_fresh {k : KernelData} {oid : OpenFileId} {f : OpenFile}
    (h : k.openFiles.openFiles.get? oid = some f) : oid ≠ k.freshOpenFile := by
  intro eq; subst eq
  have hn := LinuxUserProofs.VM.freshOpenFile_get? k
  rw [hn] at h; cases h

private theorem array_getElem?_modify_prep {α : Type} (xs : Array α) (i j : Nat) (f : α → α) :
    (xs.modify i f)[j]? = if j = i then xs[i]?.map f else xs[j]? := by
  have hsz : (xs.modify i f).size = xs.size := Array.size_modify ..
  by_cases hj : j < xs.size
  · rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hj]
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, Array.getElem?_eq_getElem hj, Option.map_some, Array.getElem_modify_self]
    · rw [ite_eq_right hji, Array.getElem_modify_of_ne (Ne.symm hji)]
  · by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, Array.getElem?_eq_none (by omega : (xs.modify i f).size ≤ i),
        Array.getElem?_eq_none (by omega : xs.size ≤ i)]
      rfl
    · rw [ite_eq_right hji, Array.getElem?_eq_none (by omega : (xs.modify i f).size ≤ j),
        Array.getElem?_eq_none (by omega : xs.size ≤ j)]

private theorem modifyAttempt_phase (a : Monitor) (f : Attempt → Attempt) :
    ((obsFn% modifyAttempt) a f).session.phase = a.session.phase := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.modifyAttempt))))
  cases a.active <;> rfl

private theorem modifyAttempt_attempts_active (a : Monitor) {i : Nat} {q : Attempt}
    (hact : a.active = some i) (hq : a.attempts[i]? = some q) (f : Attempt → Attempt) :
    ((obsFn% modifyAttempt) a f).attempts[i]? = some (f q) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.modifyAttempt))))
  simp [hact, array_getElem?_modify_prep, hq]

/-- Generic `SYSCALL` (`0f 05`) entry helper preserving any subset of caller GPRs. -/
private theorem syscall_enter_prep {h s w i u es pc} (inv : Invariant installed h s w) (solo : Solo pid1 s)
    (atPC : s.RIP = pc) (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat < 0x407000)
    (single : pc.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange pc [0x0f, 0x05], x ∈ Img.code)
    (keepPC : gateKeepsFrames pc.toNat = true)
    (run : Engine.step P s (.run i) = .next u es) :
    ∃ c : KernelData.PendingSyscall u.external pid1,
      u.external.pendingSyscall? pid1 = some c ∧
      Engine.syscallNumber c.entry.context = ((s.regValue .rax).setWidth 32).setWidth 64 ∧
      c.entry.returnPoint.rip = BitVec.add pc 2 ∧
      (∀ (n : Nat) (hn : n < 32), n ≠ 1 → n ≠ 11 →
        c.entry.context.GPR[n]'(by omega) = s.GPR[n]'(by omega)) ∧
      VM.OnlyTask u pid1 ∧ VM.NoExternalZombie u.external ∧
      u.external.fileTables = s.external.fileTables ∧
      u.external.openFiles = s.external.openFiles ∧
      u.external.pipes = s.external.pipes ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (∀ addr, Control.gateByte u addr = Control.gateByte s addr) ∧
      (∀ fd f, descriptorFile? s pid1 fd = some f → descriptorFile? u pid1 fd = some f) ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] := by
  have active := selected_of_solo_prep solo
  have m := inv.endpoint.refined.machine
  obtain ⟨caller, _, _⟩ := m.user active
  have htask : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
  have huser : caller.task.phase = .user := by
    have h2 : caller.task.phase.isUser = true := caller.user
    cases hp : caller.task.phase with
    | user => rfl
    | _ => rw [hp] at h2; cases h2
  have hready := (m.gateAt active (atPC ▸ lo) (atPC ▸ hi)).ready (atPC ▸ single) i
  have hsetup := m.syscall active
  have ⟨bytes, bound⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP [0x0f, 0x05]) s from atPC ▸ m.fetch active text)
    (by decide) (by decide)
  have ran := Syscall.engineStep_syscall s pid1 caller.task i active.1 htask huser
    caller.spacePresent hready hsetup.lstar hsetup.sce bytes bound
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (run.symm.trans ran)
  let entry := Syscall.entryOf (attemptState s i.bits)
  have uCur : (Syscall.pending s pid1 caller.task i.bits).external.current = some pid1 := active.1
  have uTask : (Syscall.pending s pid1 caller.task i.bits).external.task? pid1 =
      some {caller.task with phase := .syscall entry} := by
    simp [Syscall.pending, entry, Syscall.entryOf, task?_setTask]
  have hpres : ((Syscall.pending s pid1 caller.task i.bits).external.task? pid1).isSome = true := by
    rw [uTask]; rfl
  have hpend : (((Syscall.pending s pid1 caller.task i.bits).external.task? pid1).get hpres).phase.syscallEntry?.isSome = true := by
    simp [uTask, Task.Phase.syscallEntry?]
  let cU : KernelData.PendingSyscall (Syscall.pending s pid1 caller.task i.bits).external pid1 :=
    ⟨⟨hpres⟩, uCur, hpend⟩
  have uPend : (Syscall.pending s pid1 caller.task i.bits).external.pendingSyscall? pid1 = some cU := by
    unfold KernelData.pendingSyscall? KernelData.taskAt?
    simp only [hpres, ↓reduceDIte, Option.bind_eq_bind, Option.bind_some, uCur]
    change (if pending : (((Syscall.pending s pid1 caller.task i.bits).external.task? pid1).get hpres).phase.syscallEntry?.isSome = true then _ else none) = _
    rw [dite_eq_left hpend]; rfl
  have hcEntry : cU.entry = entry := by
    unfold KernelData.PendingSyscall.entry KernelData.PendingSyscall.task KernelData.TaskAt.task
    simp [uTask, Task.Phase.syscallEntry?]
  refine ⟨cU, uPend, ?_, ?_, ?_, ?_, solo.zombies, rfl, rfl, rfl, rfl, ?_, ?_,
    stackChange_of_keepPC (by rw [atPC]; exact keepPC), rfl⟩
  · rw [hcEntry]
    unfold Engine.syscallNumber
    have hrax := Syscall.afterSyscall_rax (attemptState s i.bits)
    change ((Syscall.afterSyscall (attemptState s i.bits)).GPR[0].setWidth 32).setWidth 64 = _
    change (Syscall.afterSyscall (attemptState s i.bits)).GPR[0] = (attemptState s i.bits).GPR[0] at hrax
    rw [hrax]; rfl
  · rw [hcEntry, Syscall.entryOf_returnPoint]
    exact congrArg (BitVec.add · 2) atPC
  · intro n hn h1 h11
    rw [hcEntry]
    change (Syscall.afterSyscall (attemptState s i.bits)).GPR[n]'_ = s.GPR[n]'_
    rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
  · intro tid t ht
    by_cases eq : tid = pid1
    · exact eq
    · exact solo.only tid t (by simpa [Syscall.pending, task?_setTask, Ne.symm eq] using ht)
  · intro addr
    unfold Control.gateByte
    simp only [htask, uTask, Option.bind_eq_bind, Option.bind_some]; rfl
  · intro fd f hfd
    unfold descriptorFile? at hfd ⊢
    simp only [htask, uTask, Option.bind_eq_bind, Option.bind_some] at hfd ⊢
    exact hfd

/-! ## `f_400100` (`pipe2`, nr 293) -/

local macro "dl_pipe2_site " pc:num "," bytes:term "," len:num "," idx:num "," depth:num "," step:term "," exactModel:term : term =>
  `(DeadlinesGateSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_400100.fn, Img.place_f_400100⟩, 0, $idx, Img.Fn.f_400100.b0 Img.place_f_400100⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact dl_lifted_pre g,$depth) (by intro s; rfl))

private noncomputable def p2Row400100 : DeadlinesGateSite :=
  dl_pipe2_site 0x400100, [0xbe, 0x00, 0x00, 0x08, 0x00], 5, 0, 1,
    (fun tsc pf => StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400100 0xbe (by decide +kernel) 0x80000) tsc pf),
    (fun tsc pf => StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400100 0xbe (by decide +kernel) 0x80000) tsc pf)

private noncomputable def p2Row400105 : DeadlinesGateSite :=
  dl_pipe2_site 0x400105, [0x31, 0xd2], 2, 1, 3,
    (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_effect_step 0x400105 0xd2 (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (xor_r32_r32_effect_exact 0x400105 0xd2 (by decide +kernel)) tsc pf)

private noncomputable def p2Row400107 : DeadlinesGateSite :=
  dl_pipe2_site 0x400107, [0x45, 0x31, 0xd2], 3, 2, 5,
    (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400107 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x400107 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def p2Row40010a : DeadlinesGateSite :=
  dl_pipe2_site 0x40010a, [0x45, 0x31, 0xc0], 3, 3, 7,
    (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x40010a 0x45 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x40010a 0x45 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def p2Row40010d : DeadlinesGateSite :=
  dl_pipe2_site 0x40010d, [0x45, 0x31, 0xc9], 3, 4, 9,
    (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x40010d 0x45 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x40010d 0x45 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def p2Row400110 : DeadlinesGateSite :=
  dl_pipe2_site 0x400110, [0xb8, 0x25, 0x01, 0x00, 0x00], 5, 5, 11,
    (fun tsc pf => StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400110 0xb8 (by decide +kernel) 0x125) tsc pf),
    (fun tsc pf => StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400110 0xb8 (by decide +kernel) 0x125) tsc pf)

/-- Preserved registers across `pipe2` (`f_400100`). -/
structure Pipe2PreState (fildes : BitVec 64) (s : KernelState) : Prop where
  pc : s.RIP ∈ ([0x400100, 0x400105, 0x400107, 0x40010a, 0x40010d, 0x400110, 0x400115] : List (BitVec 64))
  rdi : s.regValue .rdi = fildes
  rsi : s.RIP ≠ 0x400100 → s.regValue .rsi = 0x80000
  rax : s.RIP = 0x400115 → s.regValue .rax = 293
  rbx : s.regValue .rbx = 0x44e040
  r15 : s.regValue .r15 = 0x451090
  rsp : s.regValue .rsp = 0x4479c8

theorem Pipe2PreState.of_quietView {fildes s u} (qv : PrepQuietView s u) (h : Pipe2PreState fildes s) :
    Pipe2PreState fildes u := by
  have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
  have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
  exact ⟨hrip ▸ h.pc, (hreg .rdi).trans h.rdi, fun hne => (hreg .rsi).trans (h.rsi (hrip ▸ hne)),
    fun heq => (hreg .rax).trans (h.rax (hrip ▸ heq)), (hreg .rbx).trans h.rbx,
    (hreg .r15).trans h.r15, (hreg .rsp).trans h.rsp⟩

theorem pipe2_prelude_step {h s w i u es fildes} (inv : Invariant installed h s w) (solo : Solo pid1 s)
    (st : Pipe2PreState fildes s) (notSys : s.RIP ≠ 0x400115)
    (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ Pipe2PreState fildes u ∧ u.external = s.external ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] := by
  have active := selected_of_solo_prep solo
  have m := inv.endpoint.refined.machine
  have hpc := st.pc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · obtain ⟨holds, ext, _, rfl⟩ := p2Row400100.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x400105 := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [p2Row400100, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       (fun _ => holds.writes), (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [p2Row400100, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 15) (by simp [p2Row400100, DeadlinesGateSite.ofModels]; decide) rfl) st.r15,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [p2Row400100, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := p2Row400105.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x400107 := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [p2Row400105, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       (fun _ => Eq.trans (holds.agrees.agree (.reg 6) (by simp [p2Row400105, DeadlinesGateSite.ofModels]; decide) rfl) (st.rsi (by rw [hpc]; decide))),
       (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [p2Row400105, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 15) (by simp [p2Row400105, DeadlinesGateSite.ofModels]; decide) rfl) st.r15,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [p2Row400105, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := p2Row400107.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x40010a := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [p2Row400107, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       (fun _ => Eq.trans (holds.agrees.agree (.reg 6) (by simp [p2Row400107, DeadlinesGateSite.ofModels]; decide) rfl) (st.rsi (by rw [hpc]; decide))),
       (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [p2Row400107, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 15) (by simp [p2Row400107, DeadlinesGateSite.ofModels]; decide) rfl) st.r15,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [p2Row400107, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := p2Row40010a.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x40010d := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [p2Row40010a, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       (fun _ => Eq.trans (holds.agrees.agree (.reg 6) (by simp [p2Row40010a, DeadlinesGateSite.ofModels]; decide) rfl) (st.rsi (by rw [hpc]; decide))),
       (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [p2Row40010a, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 15) (by simp [p2Row40010a, DeadlinesGateSite.ofModels]; decide) rfl) st.r15,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [p2Row40010a, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := p2Row40010d.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x400110 := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [p2Row40010d, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       (fun _ => Eq.trans (holds.agrees.agree (.reg 6) (by simp [p2Row40010d, DeadlinesGateSite.ofModels]; decide) rfl) (st.rsi (by rw [hpc]; decide))),
       (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [p2Row40010d, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 15) (by simp [p2Row40010d, DeadlinesGateSite.ofModels]; decide) rfl) st.r15,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [p2Row40010d, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := p2Row400110.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x400115 := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [p2Row400110, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       (fun _ => Eq.trans (holds.agrees.agree (.reg 6) (by simp [p2Row400110, DeadlinesGateSite.ofModels]; decide) rfl) (st.rsi (by rw [hpc]; decide))),
       (fun _ => holds.writes),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [p2Row400110, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 15) (by simp [p2Row400110, DeadlinesGateSite.ofModels]; decide) rfl) st.r15,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [p2Row400110, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · exact (notSys hpc).elim

/-- Pending `pipe2(fildes, 0x80000)` syscall state. -/
structure PendingPipe2 (fildes retPC : BitVec 64) (s : KernelState) : Prop where
  call : ∃ c : KernelData.PendingSyscall s.external pid1,
    s.external.pendingSyscall? pid1 = some c ∧
    Engine.syscallNumber c.entry.context = 293 ∧
    (Engine.syscallArguments c.entry.context).arg1 = fildes ∧
    (Engine.syscallArguments c.entry.context).arg2 = 0x80000 ∧
    c.entry.returnPoint.rip = 0x400117 ∧
    c.entry.context.get .rbx = 0x44e040 ∧
    c.entry.context.get .r15 = 0x451090 ∧
    c.entry.context.get .rsp = 0x4479c8
  slot : SlotWord s retPC
  only : VM.OnlyTask s pid1
  zombies : VM.NoExternalZombie s.external

theorem PendingPipe2.of_quietView {fildes retPC s u} (qv : PrepQuietView s u)
    (h : PendingPipe2 fildes retPC s) : PendingPipe2 fildes retPC u := by
  obtain ⟨c, pend, nr, a1, a2, rip, rbx, r15, rsp⟩ := h.call
  have uCur : u.external.current = some pid1 := qv.view.current.trans c.selected
  have uTask : u.external.task? pid1 = some c.task := by
    simpa only [KernelData.task?, qv.view.tasks, KernelData.PendingSyscall.task, KernelData.TaskAt.task] using
      (Option.some_get c.present).symm
  obtain ⟨c2, pendU, _, hE⟩ := pendingSyscall_transfer c uCur uTask
  exact ⟨⟨c2, pendU, hE ▸ nr, hE ▸ a1, hE ▸ a2, hE ▸ rip, hE ▸ rbx, hE ▸ r15, hE ▸ rsp⟩,
    h.slot.of_quietView qv,
    fun tid t ht => h.only tid t (by simpa only [KernelData.task?, qv.view.tasks] using ht),
    h.zombies.of_processes qv.view.processes⟩

theorem pipe2_syscall_step {h s w i u es fildes retPC} (inv : Invariant installed h s w)
    (solo : Solo pid1 s) (st : Pipe2PreState fildes s) (atSys : s.RIP = 0x400115)
    (sw : SlotWord s retPC) (run : Engine.step P s (.run i) = .next u es) :
    PendingPipe2 fildes retPC u ∧
      u.external.fileTables = s.external.fileTables ∧ u.external.openFiles = s.external.openFiles ∧
      u.external.pipes = s.external.pipes ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (∀ addr, Control.gateByte u addr = Control.gateByte s addr) ∧
      (∀ fd f, descriptorFile? s pid1 fd = some f → descriptorFile? u pid1 fd = some f) ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] := by
  have text : ∀ x ∈ codeRange 0x400115 [0x0f, 0x05], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x115 2 <;> decide +kernel
  obtain ⟨c, pend, nr, rip, gpr, only, zomb, ft, of, pp, nsm, gb, hfd, sc, rfl⟩ :=
    syscall_enter_prep inv solo atSys (by decide) (by decide) (by decide +kernel) text
      (by decide +kernel) run
  have hnr : Engine.syscallNumber c.entry.context = 293 := by rw [nr, st.rax atSys]; decide
  have ha1 : (Engine.syscallArguments c.entry.context).arg1 = fildes := by
    change c.entry.context.GPR[7] = fildes
    rw [gpr 7 (by decide) (by decide) (by decide)]; exact st.rdi
  have ha2 : (Engine.syscallArguments c.entry.context).arg2 = 0x80000 := by
    change c.entry.context.GPR[6] = 0x80000
    rw [gpr 6 (by decide) (by decide) (by decide)]; exact st.rsi (by rw [atSys]; decide)
  have hrbx : c.entry.context.get .rbx = 0x44e040 := by
    change c.entry.context.GPR[3] = 0x44e040
    rw [gpr 3 (by decide) (by decide) (by decide)]; exact st.rbx
  have hr15 : c.entry.context.get .r15 = 0x451090 := by
    change c.entry.context.GPR[15] = 0x451090
    rw [gpr 15 (by decide) (by decide) (by decide)]; exact st.r15
  have hrsp : c.entry.context.get .rsp = 0x4479c8 := by
    change c.entry.context.GPR[4] = 0x4479c8
    rw [gpr 4 (by decide) (by decide) (by decide)]; exact st.rsp
  exact ⟨⟨⟨c, pend, hnr, ha1, ha2, rip, hrbx, hr15, hrsp⟩, fun j hj => (gb _).trans (sw j hj), only, zomb⟩,
    ft, of, pp, nsm, gb, hfd, sc, rfl⟩

/-- Exact outcome of `Pipe.create fildes 0x80000` on a single-page BSS `fildes`. -/
private theorem pipe_create_bss_outcome {h s w} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1}
    (fildes : BitVec 64) (lo : 0x408000 ≤ fildes.toNat) (hi : fildes.toNat + 8 ≤ 0x554728)
    (samePage : fildes.toNat + 8 ≤ (fildes.toNat / BackingStore.pageSize + 1) * BackingStore.pageSize)
    (ctx : Context) (hk : ctx.kernel = s.external) (hev : ctx.events = []) :
    (∀ err, (Pipe.create fildes 0x80000).run ctx = .error err →
      ∀ sp st cnt rem, err ≠ .input (.grewStack sp st cnt rem)) ∧
    (∀ v mid, (Pipe.create fildes 0x80000).run ctx = .ok (v, mid) →
      mid.events = [] ∧
      ((v.msb = true ∧ v.toInt < 0 ∧
          mid.kernel.current = s.external.current ∧ mid.kernel.tasks = s.external.tasks ∧
          mid.kernel.processes = s.external.processes ∧ mid.kernel.spaces = s.external.spaces ∧
          mid.kernel.fileTables = s.external.fileTables ∧ mid.kernel.openFiles = s.external.openFiles ∧
          mid.kernel.pipes = s.external.pipes ∧ mid.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
          mid.kernel.drivers.kvm = s.external.drivers.kvm ∧
          ∃ space bytes b', s.external.space? ⟨0⟩ = some space ∧ bytes.length ≤ 8 ∧
            space.writeBytes s.external.backing fildes.toNat bytes = some b' ∧
            mid.kernel.backing = b') ∨
       (v = 0 ∧ ∃ (space : AddressSpace) (table : FileTable) (limit rd wr : Nat) (ent : DescriptorEntry)
          (b' : BackingStore) (f1 f2 : OpenFile) (idNew : PipeId),
          s.external.space? ⟨0⟩ = some space ∧
          s.external.fileTable? call.task.fileTable = some table ∧
          table.LowestFree limit 0 rd ∧ (table.insert rd ent).LowestFree limit 0 wr ∧
          idNew = s.external.freshPipe ∧
          f1 = { target := .pipe idNew, offset := 0, status := OpenFlags.O_RDONLY } ∧
          f2 = { target := .pipe idNew, offset := 0, status := OpenFlags.O_WRONLY } ∧
          space.writeBytes s.external.backing fildes.toNat
            (littleEndianBytes rd 4 ++ littleEndianBytes wr 4) = some b' ∧
          let k1 : KernelData := {s.external with backing := b'}
          mid.kernel = { (k1.installOpenFile call.task.fileTable rd f1 true).installOpenFile
            call.task.fileTable wr f2 true with pipes := s.external.pipes.insert idNew {} }))) := by
  obtain ⟨space, mp, bp, vm, page, back, wPerm, rPerm, alloc, kind, _, accW, _, noPastW⟩ :=
    bss_page_props inv fildes.toNat 8 lo hi (by decide) samePage
  have oldTask : s.external.task? pid1 = some call.task := Option.get_mem call.present
  have curTask : s.external.currentTask? = some call.task := by
    simp [KernelData.currentTask?, call.selected, oldTask]
  have taskSp : call.task.space = ⟨0⟩ := inv.endpoint.refined.machine.images.taskSpace call.task oldTask
  have curSp : s.external.currentSpace? = some space := by
    unfold KernelData.currentSpace?; rw [curTask]; simp [taskSp]; exact vm
  have copySelfLe : ∀ n ≤ 8, s.external.copyFilePages ⟨0⟩ fildes.toNat n = s.external := fun n hn =>
    bss_copyFilePages_self vm page kind (by omega)
  have priv : Files.PrivatePages (fun _ : BackingStore.PageId => False) s.external :=
    ⟨inv.endpoint.refined.machine.privateWrites.anonymous, fun _ _ _ _ _ _ _ _ h => h⟩
  have write_props (c : Context) (hck : c.kernel = s.external) (hce : c.events = [])
      (bytes : List UInt8) (hlen : bytes.length = 8) :
      (∀ err, (writeUserBytes fildes bytes).run c = .error err →
        ∀ sp st cnt rem, err ≠ .input (.grewStack sp st cnt rem)) ∧
      (∀ ok mid, (writeUserBytes fildes bytes).run c = .ok (ok, mid) →
        mid.events = [] ∧
        ∃ n b', n ≤ 8 ∧ (ok = true → n = 8) ∧
          space.writeBytes s.external.backing fildes.toNat (bytes.take n) = some b' ∧
          mid.kernel = {s.external with backing := b'}) := by
    have leTask : decide (fildes.toNat ≤ Memory.Range.taskSize) = true := decide_eq_true (by
      unfold Memory.Range.taskSize AddressSpace.userAddressLimit BackingStore.pageSize; omega)
    have min8 : min bytes.length (Memory.Range.taskSize - fildes.toNat) = 8 := by
      rw [hlen]; unfold Memory.Range.taskSize AddressSpace.userAddressLimit BackingStore.pageSize; omega
    have gtTask : decide (fildes.toNat > Memory.Range.taskSize) = false := decide_eq_false (by
      unfold Memory.Range.taskSize AddressSpace.userAddressLimit BackingStore.pageSize; omega)
    have withCount (cnt : Nat) (c2 : Context) (hc2k : c2.kernel = s.external) (hc2e : c2.events = []) :
        (∀ err, (writeUserBytesWithCount fildes bytes cnt false).run c2 = .error err →
          ∀ sp st cnt' rem, err ≠ .input (.grewStack sp st cnt' rem)) ∧
        (∀ ok mid, (writeUserBytesWithCount fildes bytes cnt false).run c2 = .ok (ok, mid) →
          mid.events = [] ∧
          ∃ n b', n ≤ 8 ∧ (ok = true → n = 8) ∧
            space.writeBytes s.external.backing fildes.toNat (bytes.take n) = some b' ∧
            mid.kernel = {s.external with backing := b'}) := by
      have chk : (checkUserAccess .write fildes.toNat 8).run c2 = .ok ((), c2) :=
        checkUserAccess_noop_prep (by rw [hc2k]; exact curTask) taskSp (by rw [hc2k]; exact vm)
          (by rw [hc2k]; exact accW) (by rw [hc2k]; exact noPastW)
      have hcurSp : c2.kernel.currentSpace? = some space := by rw [hc2k]; exact curSp
      have hspRun : getAddressSpace.run c2 = .ok (space, c2) := by
        unfold getAddressSpace
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hcurSp]
        rfl
      have hacc2 : space.accessiblePrefix c2.kernel.backing .write fildes.toNat 8 = 8 := by
        rw [hc2k]; exact accW
      have hStBind : ∀ {α β} (m : SysM α) (f : α → SysM β) (c : Context),
          (StateT.bind m f).run c = (m.run c).bind (fun p => (f p.1).run p.2) := fun _ _ _ => rfl
      have hcond : (decide (fildes.toNat ≤ Memory.Range.taskSize) &&
          (!false || AddressSpace.isUserRange fildes.toNat bytes.length)) = true := by
        rw [leTask]; rfl
      have hbad : (decide (fildes.toNat > Memory.Range.taskSize) ||
          (false && !AddressSpace.isUserRange fildes.toNat bytes.length)) = false := by
        rw [gtTask]; rfl
      -- lean-x86: `writeUserBytesWithCount` is `writeUserBytesEnd` compared with
      -- `.completed`; the copy itself is the old body with a `CopyEnd` result.
      have endEq : (writeUserBytesEnd fildes bytes cnt false).run c2 =
          (if cnt > 8 then .error (.input .invalid)
           else match c2.kernel.copyToUser fildes.toNat (bytes.take cnt) with
           | none => .error (.input .invalid)
           | some copied =>
             (do checkShortCopyFault cnt 8; setKernel copied
                 pure (if cnt == bytes.length then CopyEnd.completed
                   else if cnt < 8 then CopyEnd.environmentFault else CopyEnd.memoryFault)).run c2) := by
        unfold writeUserBytesEnd
        rw [ite_eq_left hcond]
        rw [StateT.run_bind, min8, chk]
        dsimp only [bind, Except.bind]
        rw [hStBind, show (get : SysM Context).run c2 = .ok (c2, c2) from rfl]
        dsimp only [Except.bind]
        rw [hStBind, hspRun]
        dsimp only [Except.bind]
        rw [ite_eq_right (by rw [hbad]; decide)]
        split
        · rfl
        · cases c2.kernel.copyToUser fildes.toNat (bytes.take cnt) with
          | none => rfl
          | some copied =>
            dsimp only
            rw [hacc2]
      have flag : ((if cnt == bytes.length then CopyEnd.completed
          else if cnt < 8 then CopyEnd.environmentFault else CopyEnd.memoryFault) == CopyEnd.completed) =
            (cnt == 8) := by
        rw [hlen]
        by_cases c8 : cnt = 8
        · subst c8; decide
        · have ne : (cnt == 8) = false := by simpa using c8
          rw [ne]
          simp only [Bool.false_eq_true, if_false]
          split <;> decide
      have stepEq : (writeUserBytesWithCount fildes bytes cnt false).run c2 =
          (if cnt > 8 then .error (.input .invalid)
           else match c2.kernel.copyToUser fildes.toNat (bytes.take cnt) with
           | none => .error (.input .invalid)
           | some copied =>
             (do checkShortCopyFault cnt 8; setKernel copied; pure (cnt == 8)).run c2) := by
        unfold writeUserBytesWithCount
        rw [StateT.run_bind, endEq]
        by_cases big : cnt > 8
        · rw [if_pos big, if_pos big]; rfl
        · rw [if_neg big, if_neg big]
          cases c2.kernel.copyToUser fildes.toNat (bytes.take cnt) with
          | none => rfl
          | some copied =>
            dsimp only
            rw [← flag]
            simp only [StateT.run_bind]
            cases (checkShortCopyFault cnt 8).run c2 <;> rfl
      rw [stepEq, hc2k]
      by_cases hgt : cnt > 8
      · rw [if_pos hgt]
        exact ⟨(fun _ h _ _ _ _ => by cases h; intro bad; cases bad), (fun _ _ h => by cases h)⟩
      · rw [if_neg hgt]
        cases hcopy : s.external.copyToUser fildes.toNat (bytes.take cnt) with
        | none =>
          exact ⟨(fun _ h _ _ _ _ => by cases h; intro bad; cases bad), (fun _ _ h => by cases h)⟩
        | some copied =>
          have htakeLen : (bytes.take cnt).length ≤ 8 := by rw [List.length_take, hlen]; omega
          obtain ⟨copiedEq, _, _⟩ := Files.private_copy_memory priv curTask taskSp hcopy
          have written : space.writeBytes s.external.backing fildes.toNat (bytes.take cnt) = some copied.backing := by
            unfold KernelData.copyToUser at hcopy
            rw [curTask] at hcopy
            simp only [Option.bind_eq_bind, Option.bind_some, taskSp, copySelfLe _ htakeLen, curSp] at hcopy
            cases hw : space.writeBytes s.external.backing fildes.toNat (bytes.take cnt) with
            | none => rw [hw] at hcopy; cases hcopy
            | some b => rw [hw] at hcopy; simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hcopy; rw [← hcopy]
          simp only [StateT.run_bind, StateT.run_pure, setKernel, StateT.run_modify, pure_bind]
          constructor
          · intro err herr sp st cnt' rem
            cases hs : (checkShortCopyFault cnt 8).run c2 with
            | error e =>
              rw [hs] at herr; cases herr
              exact (checkShortCopy_props cnt 8 c2).1 err hs sp st cnt' rem
            | ok p =>
              rw [hs] at herr; cases herr
          · intro ok mid hok
            cases hs : (checkShortCopyFault cnt 8).run c2 with
            | error e => rw [hs] at hok; cases hok
            | ok p =>
              rw [hs] at hok
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hok)
              have ev3 := ((checkShortCopy_props cnt 8 c2).2 p.1 p.2 hs).2.trans hc2e
              refine ⟨ev3, cnt, copied.backing, by omega, ?_, written, copiedEq⟩
              intro hokT
              have : cnt = 8 := beq_iff_eq.mp hokT
              omega
    constructor
    · intro err herr sp st cnt' rem
      unfold writeUserBytes at herr
      rcases sysM_bind_err_prep herr with h | ⟨a, c2, h, herr⟩
      · exact readAnswer_err_no_grow h sp st cnt' rem
      · cases a <;> try (cases herr; intro bad; cases bad)
        have eq := readAnswer_ok_prep h
        exact (withCount _ c2 (eq.1.trans hck) (eq.2.1.trans hce)).1 err herr sp st cnt' rem
    · intro ok mid hok
      unfold writeUserBytes at hok
      obtain ⟨a, c2, h, hok⟩ := sysM_bind_ok_prep hok
      cases a <;> try (cases hok)
      have eq := readAnswer_ok_prep h
      exact (withCount _ c2 (eq.1.trans hck) (eq.2.1.trans hce)).2 ok mid hok
  have hflags1 : ((0x80000 : BitVec 32) &&& ~~~(OpenFlags.O_CLOEXEC ||| OpenFlags.O_NONBLOCK ||| OpenFlags.O_DIRECT ||| Pipe.O_NOTIFICATION_PIPE) != 0) = false := by decide
  have hflags2 : ((0x80000 : BitVec 32) &&& OpenFlags.O_DIRECT != 0) = false := by decide
  have hflags3 : ((0x80000 : BitVec 32) &&& Pipe.O_NOTIFICATION_PIPE != 0) = false := by decide
  have hclo : ((0x80000 : BitVec 32) &&& OpenFlags.O_CLOEXEC != 0) = true := by decide
  have hnonb : ((0x80000 : BitVec 32) &&& OpenFlags.O_NONBLOCK) = 0 := by decide
  have errResult_neg : ∀ e : Errno, e = Errno.ENFILE ∨ e = Errno.ENOMEM ∨ e = Errno.EMFILE ∨ e = Errno.EFAULT →
      e.result.msb = true ∧ e.result.toInt < 0 := by
    rintro e (rfl | rfl | rfl | rfl) <;> decide
  have fail_res : ∀ {tbl lim ceil minFd} (f : Files.DescriptorReservationFailure tbl lim ceil minFd),
      f.error.toErrno.result.msb = true ∧ f.error.toErrno.result.toInt < 0 := by
    intro _ _ _ _ f; cases f.error with
    | descriptorTableFull => decide
    | growthFailed g => cases g <;> decide
  have run_getFileTable : ∀ {tbl c c'}, getFileTable.run c = .ok (tbl, c') →
      c' = c ∧ c.kernel.currentFileTable? = some tbl := by
    intro tbl c c' h
    unfold getFileTable at h
    rw [StateT.run_bind, StateT.run_get, pure_bind] at h
    dsimp only at h
    cases ht : c.kernel.currentFileTable? with
    | none => rw [ht] at h; cases h
    | some t => rw [ht] at h; cases h; exact ⟨rfl, rfl⟩
  have run_getCurrentTask : ∀ {t c c'}, getCurrentTask.run c = .ok (t, c') →
      c' = c ∧ c.kernel.currentTask? = some t := by
    intro t c c' h
    unfold getCurrentTask at h
    rw [StateT.run_bind, StateT.run_get, pure_bind] at h
    dsimp only at h
    cases ht : c.kernel.currentTask? with
    | none => rw [ht] at h; cases h
    | some tk => rw [ht] at h; cases h; exact ⟨rfl, rfl⟩
  have res_events : ∀ {tbl lim ceil minFd} {c c' : Context} {r},
      (Files.DescriptorReservationChoice.read tbl lim ceil minFd).run c = .ok (r, c') →
      c'.events = c.events := fun h => res_keepsEvents _ _ _ _ _ _ _ h
  have limit_events : ∀ {r : Nat} {c c' : Context} {v},
      (Files.resourceLimit r).run c = .ok (v, c') → c'.events = c.events := fun h =>
    limit_keepsEvents _ _ _ _ h
  have body_after_enfile (c0 : Context) (hc0k : c0.kernel = s.external) (hc0e : c0.events = []) :
      (∀ err, (do
          let table ← getFileTable
          let limit := (← Files.resourceLimit RLIMIT_NOFILE).soft.toNat
          let ceiling := (← get).kernel.descriptorCeilingNat
          match ← Files.DescriptorReservationChoice.read table limit ceiling 0 with
          | .failed failure => return failure.error.toErrno.result
          | .reserved readEnd =>
            let taken := table.insert readEnd.descriptor { openFileId := (← get).kernel.freshOpenFile, closeOnExec := true }
            match ← Files.DescriptorReservationChoice.read taken limit ceiling 0 with
            | .failed failure => return failure.error.toErrno.result
            | .reserved writeEnd =>
              let result := littleEndianBytes readEnd.descriptor (Pipe.resultSize / 2) ++
                littleEndianBytes writeEnd.descriptor (Pipe.resultSize / 2)
              if !(← writeUserBytes fildes result) then return Errno.EFAULT.result
              let fileTable := (← getCurrentTask).fileTable
              let id := (← get).kernel.freshPipe
              let status := (0x80000 : BitVec 32) &&& OpenFlags.O_NONBLOCK
              for (descriptor, access) in
                  [(readEnd.descriptor, OpenFlags.O_RDONLY), (writeEnd.descriptor, OpenFlags.O_WRONLY)] do
                modifyKernel (·.installOpenFile fileTable descriptor
                  { target := .pipe id, offset := 0, status := access ||| status } true)
              modifyKernel fun kernel => { kernel with pipes := kernel.pipes.insert id {} }
              return 0).run c0 = .error err →
        ∀ sp st cnt rem, err ≠ .input (.grewStack sp st cnt rem)) ∧
      (∀ v mid, (do
          let table ← getFileTable
          let limit := (← Files.resourceLimit RLIMIT_NOFILE).soft.toNat
          let ceiling := (← get).kernel.descriptorCeilingNat
          match ← Files.DescriptorReservationChoice.read table limit ceiling 0 with
          | .failed failure => return failure.error.toErrno.result
          | .reserved readEnd =>
            let taken := table.insert readEnd.descriptor { openFileId := (← get).kernel.freshOpenFile, closeOnExec := true }
            match ← Files.DescriptorReservationChoice.read taken limit ceiling 0 with
            | .failed failure => return failure.error.toErrno.result
            | .reserved writeEnd =>
              let result := littleEndianBytes readEnd.descriptor (Pipe.resultSize / 2) ++
                littleEndianBytes writeEnd.descriptor (Pipe.resultSize / 2)
              if !(← writeUserBytes fildes result) then return Errno.EFAULT.result
              let fileTable := (← getCurrentTask).fileTable
              let id := (← get).kernel.freshPipe
              let status := (0x80000 : BitVec 32) &&& OpenFlags.O_NONBLOCK
              for (descriptor, access) in
                  [(readEnd.descriptor, OpenFlags.O_RDONLY), (writeEnd.descriptor, OpenFlags.O_WRONLY)] do
                modifyKernel (·.installOpenFile fileTable descriptor
                  { target := .pipe id, offset := 0, status := access ||| status } true)
              modifyKernel fun kernel => { kernel with pipes := kernel.pipes.insert id {} }
              return 0).run c0 = .ok (v, mid) →
        mid.events = [] ∧
        ((v.msb = true ∧ v.toInt < 0 ∧
            mid.kernel.current = s.external.current ∧ mid.kernel.tasks = s.external.tasks ∧
            mid.kernel.processes = s.external.processes ∧ mid.kernel.spaces = s.external.spaces ∧
            mid.kernel.fileTables = s.external.fileTables ∧ mid.kernel.openFiles = s.external.openFiles ∧
            mid.kernel.pipes = s.external.pipes ∧ mid.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
            mid.kernel.drivers.kvm = s.external.drivers.kvm ∧
            ∃ space bytes b', s.external.space? ⟨0⟩ = some space ∧ bytes.length ≤ 8 ∧
              space.writeBytes s.external.backing fildes.toNat bytes = some b' ∧
              mid.kernel.backing = b') ∨
         (v = 0 ∧ ∃ (space : AddressSpace) (table : FileTable) (limit rd wr : Nat) (ent : DescriptorEntry)
          (b' : BackingStore) (f1 f2 : OpenFile) (idNew : PipeId),
            s.external.space? ⟨0⟩ = some space ∧
            s.external.fileTable? call.task.fileTable = some table ∧
            table.LowestFree limit 0 rd ∧ (table.insert rd ent).LowestFree limit 0 wr ∧
            idNew = s.external.freshPipe ∧
            f1 = { target := .pipe idNew, offset := 0, status := OpenFlags.O_RDONLY } ∧
            f2 = { target := .pipe idNew, offset := 0, status := OpenFlags.O_WRONLY } ∧
            space.writeBytes s.external.backing fildes.toNat
              (littleEndianBytes rd 4 ++ littleEndianBytes wr 4) = some b' ∧
            let k1 : KernelData := {s.external with backing := b'}
            mid.kernel = { (k1.installOpenFile call.task.fileTable rd f1 true).installOpenFile
              call.task.fileTable wr f2 true with pipes := s.external.pipes.insert idNew {} }))) := by
    have zeroWrite : space.writeBytes s.external.backing fildes.toNat [] = some s.external.backing := by
      simp [AddressSpace.writeBytes, AddressSpace.accessiblePrefix, AddressSpace.showsFileIn, guard, pure]
    constructor
    · intro err herr0 sp st cnt rem
      rcases sysM_bind_err_prep herr0 with h1 | ⟨table, c1, h1, herr1⟩
      · unfold getFileTable at h1
        rcases sysM_bind_err_prep h1 with h1a | ⟨_, _, _, h1b⟩
        · cases h1a
        · split at h1b <;> (cases h1b; try (intro bad; cases bad))
      · obtain ⟨hc1, _⟩ := run_getFileTable h1
        have hc1k : c1.kernel = s.external := hc1 ▸ hc0k
        have hc1e : c1.events = [] := hc1 ▸ hc0e
        rcases sysM_bind_err_prep herr1 with h2 | ⟨lim, c2, h2, herr2⟩
        · exact reads_err_no_grow_limit _ _ _ h2 sp st cnt rem
        · have hc2k : c2.kernel = s.external := (Walk.Reads.limit _ h2).trans hc1k
          have hc2e : c2.events = [] := (limit_events h2).trans hc1e
          rcases sysM_bind_err_prep herr2 with h3 | ⟨_, c3, h3, herr3⟩
          · cases h3
          · cases h3
            rcases sysM_bind_err_prep herr3 with h4 | ⟨res1, c4, h4, herr4⟩
            · exact reads_err_no_grow_res _ _ _ _ _ _ h4 sp st cnt rem
            · cases res1 with
              | failed _ => cases herr4
              | reserved readEnd =>
                have hc4k : c4.kernel = s.external := (Walk.Reads.reservation _ _ _ _ h4).trans hc2k
                have hc4e : c4.events = [] := (res_events h4).trans hc2e
                dsimp only at herr4
                rcases sysM_bind_err_prep herr4 with h5 | ⟨_, c5, h5, herr5⟩
                · cases h5
                · cases h5
                  rcases sysM_bind_err_prep herr5 with h6 | ⟨res2, c6, h6, herr6⟩
                  · exact reads_err_no_grow_res _ _ _ _ _ _ h6 sp st cnt rem
                  · cases res2 with
                    | failed _ => cases herr6
                    | reserved writeEnd =>
                      have hc6k : c6.kernel = s.external := (Walk.Reads.reservation _ _ _ _ h6).trans hc4k
                      have hc6e : c6.events = [] := (res_events h6).trans hc4e
                      dsimp only at herr6
                      rcases sysM_bind_err_prep herr6 with h7 | ⟨ok, c7, h7, herr7⟩
                      · exact (write_props c6 hc6k hc6e _ (by simp [Pipe.resultSize, littleEndianBytes])).1 err h7 sp st cnt rem
                      · cases ok with
                        | false => cases herr7
                        | true =>
                          obtain ⟨_, _, _, _, _, _, hc7k⟩ := (write_props c6 hc6k hc6e _ (by simp [Pipe.resultSize, littleEndianBytes])).2 true c7 h7
                          rcases sysM_bind_err_prep herr7 with h8 | ⟨t, c8, h8, herr8⟩
                          · unfold getCurrentTask at h8
                            rw [StateT.run_bind, StateT.run_get, pure_bind] at h8
                            have : c7.kernel.currentTask? = some call.task := by rw [hc7k]; exact curTask
                            simp [this, StateT.run_pure] at h8; cases h8
                          · obtain ⟨hc8, _⟩ := run_getCurrentTask h8
                            simp only [List.forIn_cons, List.forIn_nil, StateT.run_bind, StateT.run_get,
                              modifyKernel, pure_bind, StateT.run_pure] at herr8
                            cases herr8
    · intro v mid hok0
      obtain ⟨table, c1, h1, hok1⟩ := sysM_bind_ok_prep hok0
      obtain ⟨hc1, htbl1⟩ := run_getFileTable h1
      have hc1k : c1.kernel = s.external := hc1 ▸ hc0k
      have hc1e : c1.events = [] := hc1 ▸ hc0e
      have htbl : s.external.fileTable? call.task.fileTable = some table := by
        rw [hc0k] at htbl1
        simpa [KernelData.currentFileTable?, curTask] using htbl1
      obtain ⟨lim, c2, h2, hok2⟩ := sysM_bind_ok_prep hok1
      have hc2k : c2.kernel = s.external := (Walk.Reads.limit _ h2).trans hc1k
      have hc2e : c2.events = [] := (limit_events h2).trans hc1e
      obtain ⟨_, c3, h3, hok3⟩ := sysM_bind_ok_prep hok2
      cases h3
      obtain ⟨res1, c4, h4, hok4⟩ := sysM_bind_ok_prep hok3
      have hc4k : c4.kernel = s.external := (Walk.Reads.reservation _ _ _ _ h4).trans hc2k
      have hc4e : c4.events = [] := (res_events h4).trans hc2e
      cases res1 with
      | failed failure =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hok4)
        obtain ⟨hm, hi⟩ := fail_res failure
        exact ⟨hc4e, .inl ⟨hm, hi, by rw [hc4k], by rw [hc4k], by rw [hc4k], by rw [hc4k],
          by rw [hc4k], by rw [hc4k], by rw [hc4k], by rw [hc4k], by rw [hc4k],
          space, [], s.external.backing, vm, by decide, zeroWrite, by rw [hc4k]⟩⟩
      | reserved readEnd =>
        obtain ⟨_, c5, h5, hok5⟩ := sysM_bind_ok_prep hok4
        cases h5
        obtain ⟨res2, c6, h6, hok6⟩ := sysM_bind_ok_prep hok5
        have hc6k : c6.kernel = s.external := (Walk.Reads.reservation _ _ _ _ h6).trans hc4k
        have hc6e : c6.events = [] := (res_events h6).trans hc4e
        cases res2 with
        | failed failure =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hok6)
          obtain ⟨hm, hi⟩ := fail_res failure
          exact ⟨hc6e, .inl ⟨hm, hi, by rw [hc6k], by rw [hc6k], by rw [hc6k], by rw [hc6k],
            by rw [hc6k], by rw [hc6k], by rw [hc6k], by rw [hc6k], by rw [hc6k],
            space, [], s.external.backing, vm, by decide, zeroWrite, by rw [hc6k]⟩⟩
        | reserved writeEnd =>
          obtain ⟨ok, c7, h7, hok7⟩ := sysM_bind_ok_prep hok6
          obtain ⟨hc7e, n, b', hnLe, hok8, hwr, hc7k⟩ :=
            (write_props c6 hc6k hc6e _ (by simp [Pipe.resultSize, littleEndianBytes])).2 ok c7 h7
          cases ok with
          | false =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hok7)
            obtain ⟨hm, hi⟩ := errResult_neg .EFAULT (.inr (.inr (.inr rfl)))
            exact ⟨hc7e, .inl ⟨hm, hi, by rw [hc7k], by rw [hc7k], by rw [hc7k], by rw [hc7k],
              by rw [hc7k], by rw [hc7k], by rw [hc7k], by rw [hc7k], by rw [hc7k],
              space, _, b', vm, by rw [List.length_take]; simp [Pipe.resultSize, littleEndianBytes]; omega,
              hwr, by rw [hc7k]⟩⟩
          | true =>
            have hn8 := hok8 rfl
            rw [hn8, List.take_of_length_le (by simp [Pipe.resultSize, littleEndianBytes])] at hwr
            obtain ⟨t, c8, hget, hok8'⟩ := sysM_bind_ok_prep hok7
            obtain ⟨hc8, ht8⟩ := run_getCurrentTask hget
            have htEq : t = call.task := Option.some.inj (ht8.symm.trans (by rw [hc7k]; exact curTask))
            subst htEq
            rw [hc8] at hok8'
            simp only [List.forIn_cons, List.forIn_nil, StateT.run_bind, StateT.run_get,
              modifyKernel, pure_bind, StateT.run_pure] at hok8'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hok8')
            have hfreshEq : c7.kernel.freshPipe = s.external.freshPipe := by rw [hc7k]; rfl
            have hwrEq : (littleEndianBytes readEnd.descriptor (Pipe.resultSize / 2) ++
                littleEndianBytes writeEnd.descriptor (Pipe.resultSize / 2)) =
                (littleEndianBytes readEnd.descriptor 4 ++ littleEndianBytes writeEnd.descriptor 4) := rfl
            rw [hwrEq] at hwr
            refine ⟨hc7e, .inr ⟨rfl, space, table, lim.soft.toNat, readEnd.descriptor, writeEnd.descriptor,
              ⟨c4.kernel.freshOpenFile, true⟩, b',
              { target := .pipe s.external.freshPipe, offset := 0, status := OpenFlags.O_RDONLY },
              { target := .pipe s.external.freshPipe, offset := 0, status := OpenFlags.O_WRONLY },
              s.external.freshPipe, vm, htbl,
              Files.DescriptorReservation.lowest readEnd, Files.DescriptorReservation.lowest writeEnd,
              rfl, rfl, rfl, hwr, ?_⟩⟩
            simp only [hc7k]
            rfl
  unfold Pipe.create
  simp only [hflags1, hflags2, hflags3, hclo, Bool.false_eq_true, ite_false]
  -- lean-x86: the optional leading `ENFILE`/`ENOMEM` answer is `Pipe.Allocation.read`.
  constructor
  · intro err herr sp st cnt rem
    rcases sysM_bind_err_prep herr with h | ⟨a, c1, h, herr⟩
    · exact NoGrow.allocation _ _ h sp st cnt rem
    · have k1 : c1.kernel = ctx.kernel := ProvableZdr.Gate.Proof.Walk.Reads.allocation h
      have e1 : c1.events = ctx.events := KeepsEvents.allocation _ _ _ h
      cases a with
      | failed e allowed => cases herr
      | allocated => exact (body_after_enfile c1 (k1.trans hk) (e1.trans hev)).1 err herr sp st cnt rem
  · intro v mid hok
    obtain ⟨a, c1, h, hok⟩ := sysM_bind_ok_prep hok
    have k1 : c1.kernel = ctx.kernel := ProvableZdr.Gate.Proof.Walk.Reads.allocation h
    have e1 : c1.events = ctx.events := KeepsEvents.allocation _ _ _ h
    cases a with
    | allocated => exact (body_after_enfile c1 (k1.trans hk) (e1.trans hev)).2 v mid hok
    | failed e allowed =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hok)
      have al : e = Errno.ENFILE ∨ e = Errno.ENOMEM := allowed
      obtain ⟨hm, hi⟩ := errResult_neg e (by rcases al with h' | h'; exact .inl h'; exact .inr (.inl h'))
      have zeroWrite : space.writeBytes s.external.backing fildes.toNat [] = some s.external.backing := by
        simp [AddressSpace.writeBytes, AddressSpace.accessiblePrefix, AddressSpace.showsFileIn, guard, pure]
      exact ⟨e1.trans hev, .inl ⟨hm, hi, by rw [k1, hk], by rw [k1, hk],
        by rw [k1, hk], by rw [k1, hk], by rw [k1, hk], by rw [k1, hk],
        by rw [k1, hk], by rw [k1, hk], by rw [k1, hk],
        space, [], s.external.backing, vm, by decide, zeroWrite, by rw [k1, hk]⟩⟩

/-- Monitor update for a PID-1 `pipe2(fildes, 0x80000)` reply edge with `es = []` and silent NSM. -/
private theorem pipe2_monitor_update {h s w u w' answers} (inv : Invariant installed h s w)
    (inv' : Invariant installed (h ++ [⟨s, .reply answers, u, []⟩]) u w')
    {c : Call} (hcall : (Edge.mk s (.reply answers) u []).call = some c)
    (htid : c.tid = pid1) (hnr : c.nr = 293) (ha2 : c.args.arg2 = 0x80000)
    {v : BitVec 64} (hres : c.result = some v.toInt)
    (nsmEq : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    ∃ keys i q,
      (monAt installed h).session.phase = .starting keys i ∧
      (monAt installed h).active = some i ∧
      (monAt installed h).attempts[i]? = some q ∧
      q.pipes.size < 3 ∧
      (monAt installed (h ++ [⟨s, .reply answers, u, []⟩])).session.phase = .starting keys i ∧
      (v.toInt < 0 →
        ∃ q', (monAt installed (h ++ [⟨s, .reply answers, u, []⟩])).attempts[i]? = some q' ∧
          q'.setupFailed = true) ∧
      (¬ v.toInt < 0 →
        ∃ id q', createdPipe ⟨s, .reply answers, u, []⟩ c = some id ∧
          (monAt installed (h ++ [⟨s, .reply answers, u, []⟩])).attempts[i]? = some q' ∧
          q'.pipes = q.pipes.push id ∧ q'.setupFailed = q.setupFailed ∧ q'.inputClosed = q.inputClosed) := by
  let e : Edge := ⟨s, .reply answers, u, []⟩
  have hvalid' : (monAt installed (h ++ [e])).valid = true := inv'.endpoint.monitor
  have hnsm : installed.nsm.observe e = ([], []) := by
    simp [installed, nsmAPI, e, nsmEq, guard, bind, Option.bind, failure, Alternative.failure]
  let a := monAt installed h
  have hobsV : (observe installed a e).valid = true := by
    simpa [monAt, monitor, List.foldl_append, a] using hvalid'
  have hcond : ((293 == 57 || 293 == 293 || 293 == 61 || 293 == 62) : Bool) = true := by decide
  cases hact : a.active with
  | none =>
    unfold observe at hobsV
    simp [Id.run, pure, bind, e, hnsm, hcall, htid, hnr, hact] at hobsV
  | some i =>
    cases hq : a.attempts[i]? with
    | none =>
      unfold observe at hobsV
      simp [Id.run, pure, bind, e, hnsm, hcall, htid, hnr, hact, hq] at hobsV
    | some q =>
      have hstep : observe installed a e = (obsFn% requestStep) a q e c v.toInt := by
        unfold observe
        simp only [Id.run, pure, bind, e, List.filterMap_nil, List.forIn_nil, hnsm, List.isEmpty_nil,
          Bool.not_true, Bool.false_eq_true, ite_false, hcall, htid, bne_self_eq_false, hnr, hres,
          hact, hq, Option.bind_some, Option.isNone_some, Bool.and_false,
          show (293 == 62) = false by decide, show (293 == 1) = false by decide,
          show (293 == 34) = false by decide, show (293 == 2) = false by decide,
          show (293 == 230) = false by decide, show (293 == 0) = false by decide,
          show (293 == 318) = false by decide, Bool.false_and]
        cases a.session.phase <;> simp only [ite_self]
      have hvReq : ((obsFn% requestStep) a q e c v.toInt).valid = true := by
        rw [← hstep]; exact hobsV
      have hmNext : monAt installed (h ++ [e]) = {(obsFn% requestStep) a q e c v.toInt with pos := a.pos + 1} := by
        unfold monAt monitor; rw [List.foldl_append]
        change {observe installed a e with pos := a.pos + 1} = _
        rw [hstep]
      revert hvReq hmNext
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.requestStep))))
      intro hvReq hmNext
      simp only [Id.run, pure, hnr, ha2, bne_self_eq_false, Bool.or_false] at hvReq hmNext
      cases hp : a.session.phase with
      | starting keys idx =>
        have hidx : idx = i := by
          have ⟨_, hact', _⟩ := monAt_starting_invariants inv.endpoint.monitor hp
          exact Option.some.inj (hact'.symm.trans hact)
        subst idx
        simp only [hp] at hvReq hmNext
        by_cases hge : 3 ≤ q.pipes.size
        · simp [hge] at hvReq
        · simp only [decide_eq_false hge, Bool.false_eq_true, ite_false] at hvReq hmNext
          refine ⟨keys, i, q, rfl, rfl, hq, by omega, ?_, ?_, ?_⟩
          · by_cases hneg : v.toInt < 0
            · simp only [hneg, ↓reduceIte] at hmNext
              rw [hmNext]; exact (modifyAttempt_phase a _).trans hp
            · simp only [hneg, ↓reduceIte] at hvReq hmNext
              cases hcp : createdPipe e c with
              | none => simp [hcp] at hvReq
              | some id => simp only [hcp] at hmNext; rw [hmNext]; exact (modifyAttempt_phase a _).trans hp
          · intro hneg
            simp only [hneg, ↓reduceIte] at hmNext
            refine ⟨{q with setupFailed := true}, ?_, rfl⟩
            rw [hmNext]; exact modifyAttempt_attempts_active a hact hq _
          · intro hnn
            simp only [hnn, ↓reduceIte] at hvReq hmNext
            cases hcp : createdPipe e c with
            | none => simp [hcp] at hvReq
            | some id =>
              simp only [hcp] at hmNext
              refine ⟨id, {q with pipes := q.pipes.push id}, rfl, ?_, rfl, rfl, rfl⟩
              rw [hmNext]; exact modifyAttempt_attempts_active a hact hq _
      | _ => simp [hp] at hvReq

/-- Reply step for `pipe2(fildes, 0x80000)` (`fildes ∈ {0x451080, 0x451088, 0x451090}`). -/
theorem pipe2_reply_step {h s w u w' es answers fildes retPC}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (inv' : Invariant installed (h ++ [⟨s, .reply answers, u, es⟩]) u w') (mi' : MachineInv u)
    (hfildes : fildes = 0x451080 ∨ fildes = 0x451088 ∨ fildes = 0x451090)
    (pend : PendingPipe2 fildes retPC s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Solo pid1 u ∧ u.RIP = 0x400117 ∧ u.regValue .rbx = 0x44e040 ∧ u.regValue .r15 = 0x451090 ∧
      u.regValue .rsp = 0x4479c8 ∧ SlotWord u retPC ∧
      stackChange ⟨s, .reply answers, u, es⟩ = .keep ∧ es = [] ∧
      ∃ keys i q,
        (monAt installed h).session.phase = .starting keys i ∧
        (monAt installed h).attempts[i]? = some q ∧ q.pipes.size < 3 ∧
        (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session.phase = .starting keys i ∧
        (((u.regValue .rax).msb = true ∧
          ∃ q', (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).attempts[i]? = some q' ∧
            q'.setupFailed = true) ∨
         (u.regValue .rax = 0 ∧
          ∃ idNew q', (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).attempts[i]? = some q' ∧
            q'.pipes = q.pipes.push idNew ∧ q'.setupFailed = q.setupFailed ∧ q'.inputClosed = q.inputClosed ∧
            (fildes = 0x451080 → ∃ fd0, Pipe0Slot u idNew fd0) ∧
            (fildes ≠ 0x451080 → ∀ id0 fd0, Pipe0Slot s id0 fd0 → Pipe0Slot u id0 fd0))) := by
  obtain ⟨c, hpend, hnr, ha1, ha2, hrip, hrbx, hr15, hrsp⟩ := pend.call
  have hlo : 0x408000 ≤ fildes.toNat := by rcases hfildes with rfl | rfl | rfl <;> decide
  have hhi : fildes.toNat + 8 ≤ 0x554728 := by rcases hfildes with rfl | rfl | rfl <;> decide
  have hsp : fildes.toNat + 8 ≤ (fildes.toNat / BackingStore.pageSize + 1) * BackingStore.pageSize := by
    rcases hfildes with rfl | rfl | rfl <;> decide
  have hdisjSlot : ∀ j < 8, ∀ k < 8, 0x4479c8 + j ≠ fildes.toNat + k := by
    rcases hfildes with rfl | rfl | rfl <;> (intro j hj k hk; simp [BitVec.toNat_ofNat]; omega)
  have allow := inv.endpoint.pid1Process.seccomp c
  have step' := step
  simp only [Engine.step, c.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, hpend, Engine.replySyscall, allow, hnr] at step'
  cases hexec : Syscalls.execute s.external 293 (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) with
  | error err => rw [hexec] at step'; cases err <;> contradiction
  | ok r =>
    rw [hexec] at step'
    have hcat : Syscalls.catalog.lookup 293 =
        some (Syscalls.Handler.returning fun raw => growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) := rfl
    unfold Syscalls.execute at hexec
    rw [hcat] at hexec
    dsimp only [Syscalls.Handler.returning] at hexec
    have ha2w : (Engine.syscallArguments c.entry.context).arg2.setWidth 32 = 0x80000 := by
      rw [ha2]; decide
    rw [ha1, ha2w] at hexec
    let ctx0 : Context := { kernel := s.external, answers := answers, events := [], failedGrowths := none, cpu := Engine.cpuInfo P }
    have hbody := pipe_create_bss_outcome inv (call := c) fildes hlo hhi hsp
      {ctx0 with failedGrowths := some []} rfl rfl
    have hgs := growingStacks_single_prep (Pipe.create fildes 0x80000) ctx0 hbody.1
    cases hrun : (Pipe.create fildes 0x80000).run {ctx0 with failedGrowths := some []} with
    | error e =>
      exact (runOutcome_err (withDriverRelease_err (map_outcome_err (hgs.1 e hrun))) hexec).elim
    | ok pair =>
      obtain ⟨v, mid⟩ := pair
      have hgok := hgs.2 v mid hrun
      obtain ⟨hev, hres⟩ := hbody.2 v mid hrun
      have oldTask : s.external.task? pid1 = some c.task := Option.get_mem c.present
      have taskSp : c.task.space = ⟨0⟩ := inv.endpoint.refined.machine.images.taskSpace c.task oldTask
      have hcurMid : mid.kernel.current = some pid1 := by
        rcases hres with ⟨_, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmk⟩
        · exact h1.trans c.selected
        · rw [hmk]; exact c.selected
      have htasksMid : mid.kernel.tasks = s.external.tasks := by
        rcases hres with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmk⟩
        · exact h1
        · rw [hmk]; rfl
      have hprocsMid : mid.kernel.processes = s.external.processes := by
        rcases hres with ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmk⟩
        · exact h1
        · rw [hmk]; rfl
      have hspacesMid : mid.kernel.spaces = s.external.spaces := by
        rcases hres with ⟨_, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmk⟩
        · exact h1
        · rw [hmk]; rfl
      have hnsmMid : mid.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests := by
        rcases hres with ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmk⟩
        · exact h1
        · rw [hmk]; rfl
      have htaskMid : mid.kernel.task? pid1 = some c.task := by
        simpa only [KernelData.task?, htasksMid] using oldTask
      have allKvm : mid.kernel.allKvmReferenced = true := by
        have hno : VM.NoKvm mid.kernel := by
          rcases hres with ⟨_, _, _, _, _, _, _, hof, _, _, hkvm, _⟩ |
            ⟨_, _, _, _, rd, wr, _, b', f1, f2, idNew, _, _, _, _, _, hf1, hf2, _, hmk⟩
          · exact ⟨fun id f hf o => inv.endpoint.noKvm.files id f (by rw [hof] at hf; exact hf) o,
              by rw [hkvm]; exact inv.endpoint.noKvm.vms⟩
          · refine ⟨fun id f hf o => ?_, by rw [hmk]; exact inv.endpoint.noKvm.vms⟩
            rw [hmk] at hf
            let k1 : KernelData := {s.external with backing := b'}
            change ((k1.installOpenFile c.task.fileTable rd f1 true).installOpenFile
              c.task.fileTable wr f2 true).openFiles.openFiles.get? id = some f at hf
            rw [openFiles_installOpenFile] at hf
            split at hf
            · cases hf; rw [hf2]; intro bad; cases bad
            · rw [openFiles_installOpenFile] at hf
              split at hf
              · cases hf; rw [hf1]; intro bad; cases bad
              · exact inv.endpoint.noKvm.files id f hf o
        exact hno.allKvmReferenced
      have hrun2 : (Syscalls.withDriverReleaseOnReturn (Outcome.returns <$> growingStacks (Pipe.create fildes 0x80000))).run ctx0 =
          .ok (.returns v, {mid with failedGrowths := none}) :=
        withDriverRelease_noop_returns (map_outcome_returns hgok) allKvm
          ⟨c.task, by simp [KernelData.currentTask?, hcurMid, htaskMid]⟩
      have hrEq : r = ⟨.returns v, mid.kernel, mid.events⟩ :=
        runOutcome_returns (mid := {mid with failedGrowths := none}) hrun2 hexec
      subst r
      dsimp only at step'
      rw [hev] at step'
      obtain ⟨uEq, rfl⟩ := completeSyscall_return_prep inv mi hcurMid htaskMid step'
      have su := returned_solo uEq hcurMid htasksMid hprocsMid pend.only pend.zombies
      have urip : u.RIP = 0x400117 := by rw [uEq]; exact (returned_rip ..).trans hrip
      have urbx : u.regValue .rbx = 0x44e040 := by rw [uEq]; exact (returned_reg_eq _ _ _ _ .rbx (by decide)).trans hrbx
      have ur15 : u.regValue .r15 = 0x451090 := by rw [uEq]; exact (returned_reg_eq _ _ _ _ .r15 (by decide)).trans hr15
      have ursp : u.regValue .rsp = 0x4479c8 := by rw [uEq]; exact (returned_reg_eq _ _ _ _ .rsp (by decide)).trans hrsp
      have urax : u.regValue .rax = v := by rw [uEq]; exact returned_rax ..
      have uExt : u.external = mid.kernel.setTask pid1 {c.task with phase := .user} := by rw [uEq]; rfl
      have hnsmEq : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [uExt]; exact hnsmMid
      have hcall : (Edge.mk s (.reply answers) u []).call =
          some ⟨pid1, 293, Engine.syscallArguments c.entry.context, some v.toInt⟩ :=
        edge_call_returned hpend hnr uEq
      have hslotU : SlotWord u retPC := by
        rcases hres with ⟨_, _, _, _, _, _, _, _, _, _, _, space, bytes, b', vm, hlen, hwr, hbk⟩ |
          ⟨_, space, _, _, rd, wr, _, b', _, _, _, vm, _, _, _, _, _, _, hwr, hmk⟩
        · intro j hj
          have away : ∀ k < bytes.length, 0x4479c8 + j ≠ fildes.toNat + k := fun k hk =>
            hdisjSlot j hj k (by omega)
          have hrb := writeBytes_readByte_away (inv.endpoint.refined.machine.separateBacking space vm) hwr away
          have oldB := pend.slot j hj
          have uT : u.external.task? pid1 = some {c.task with phase := .user} := by rw [uExt, task?_setTask]; simp
          have uSp : u.external.space? ⟨0⟩ = some space := by rw [uExt]; simpa only [KernelData.setTask, KernelData.space?, hspacesMid] using vm
          unfold Control.gateByte at oldB ⊢
          simp only [oldTask, uT, taskSp, vm, uSp, Option.bind_eq_bind, Option.bind_some] at oldB ⊢
          rw [uExt]; simp only [KernelData.setTask]; rw [hbk]; simpa only [hrb] using oldB
        · intro j hj
          have away : ∀ k < (littleEndianBytes rd 4 ++ littleEndianBytes wr 4).length, 0x4479c8 + j ≠ fildes.toNat + k := by
            intro k hk; simp [littleEndianBytes] at hk; exact hdisjSlot j hj k hk
          have hrb := writeBytes_readByte_away (inv.endpoint.refined.machine.separateBacking space vm) hwr away
          have oldB := pend.slot j hj
          have uT : u.external.task? pid1 = some {c.task with phase := .user} := by rw [uExt, task?_setTask]; simp
          have uSp : u.external.space? ⟨0⟩ = some space := by rw [uExt]; simpa only [KernelData.setTask, KernelData.space?, hspacesMid] using vm
          have hbk : mid.kernel.backing = b' := by rw [hmk]; rfl
          unfold Control.gateByte at oldB ⊢
          simp only [oldTask, uT, taskSp, vm, uSp, Option.bind_eq_bind, Option.bind_some] at oldB ⊢
          rw [uExt]; simp only [KernelData.setTask]; rw [hbk]; simpa only [hrb] using oldB
      obtain ⟨keys, i, q, hph, _, hq, hsz, hph', hnegM, hposM⟩ :=
        pipe2_monitor_update inv inv' hcall rfl rfl ha2 rfl hnsmEq
      refine ⟨su, urip, urbx, ur15, ursp, hslotU, stackChange_of_nonrun (fun _ h => by cases h), rfl,
        keys, i, q, hph, hq, hsz, hph', ?_⟩
      rcases hres with ⟨hmsb, hint, _⟩ |
        ⟨hv0, space, table, limit, rd, wr, ent, b', f1, f2, idNew, vm, htbl, low1, low2, hidNew, hf1, hf2, hwr, hmk⟩
      · left
        obtain ⟨q', hq', hsf⟩ := hnegM hint
        exact ⟨by rw [urax]; exact hmsb, q', hq', hsf⟩
      · right
        subst hv0
        have hnn : ¬ (0 : BitVec 64).toInt < 0 := by decide
        obtain ⟨idObs, q', hcp, hq', hqp, hqsf, hqic⟩ := hposM hnn
        -- Show `rd ≠ wr`, `descriptorFile? u pid1 rd = some f1`, `descriptorFile? u pid1 wr = some f2`
        have hneRW : wr ≠ rd := by
          have h1 := (lowestFree_spec low2).1
          rw [occupied_insert] at h1
          intro eq; subst eq; simp at h1
        have uT : u.external.task? pid1 = some {c.task with phase := .user} := by rw [uExt, task?_setTask]; simp
        have hbk : mid.kernel.backing = b' := by rw [hmk]; rfl
        have hftU : u.external.fileTables = mid.kernel.fileTables := by rw [uExt]; rfl
        have hofU : u.external.openFiles = mid.kernel.openFiles := by rw [uExt]; rfl
        have hpU : u.external.pipes = mid.kernel.pipes := by rw [uExt]; rfl
        let k1 : KernelData := {s.external with backing := b'}
        let k2 : KernelData := k1.installOpenFile c.task.fileTable rd f1 true
        let k3 : KernelData := k2.installOpenFile c.task.fileTable wr f2 true
        have hk1Task : k1.task? pid1 = some c.task := oldTask
        have hk1Tbl : k1.fileTable? c.task.fileTable = some table := htbl
        have hk2Task : k2.task? pid1 = some c.task := oldTask
        have hk2Tbl : k2.fileTable? c.task.fileTable = some (table.insert rd ⟨k1.freshOpenFile, true⟩) :=
          fileTable?_installed k1 hk1Tbl rd f1 true
        have hdescU : ∀ n, descriptorFile? u pid1 n =
            if n = wr then some f2 else if n = rd then some f1 else descriptorFile? s pid1 n := by
          intro n
          have hEq : descriptorFile? u pid1 n = descriptorFile? {s with external := k3} pid1 n := by
            unfold descriptorFile?
            have hT3 : k3.task? pid1 = some c.task := oldTask
            have hft3 : u.external.fileTables = k3.fileTables := by rw [hftU, hmk]
            have hof3 : u.external.openFiles = k3.openFiles := by rw [hofU, hmk]
            simp only [uT, hT3, Option.bind_eq_bind, Option.bind_some, KernelData.fileTable?, hft3, hof3]
          rw [hEq]
          have step2 := descriptorFile?_installed s k2 hk2Task hk2Tbl wr f2 true n
          have step1 := descriptorFile?_installed s k1 hk1Task hk1Tbl rd f1 true n
          rw [step2]; split
          · rfl
          · rw [step1]; split
            · rfl
            · rfl
        have hdescRd : descriptorFile? u pid1 rd = some f1 := by
          rw [hdescU rd, ite_eq_right (Ne.symm hneRW), ite_eq_left rfl]
        have hdescWr : descriptorFile? u pid1 wr = some f2 := by
          rw [hdescU wr, ite_eq_left rfl]
        have hrdLt : rd < 8 := by
          rcases Nat.lt_or_ge rd 8 with hlt | hge
          · exact hlt
          · have hnone := mi'.fds.1.2.2.2.2.2.2.2.2 rd hge
            rw [hdescRd] at hnone; cases hnone
        have hwrLt : wr < 8 := by
          rcases Nat.lt_or_ge wr 8 with hlt | hge
          · exact hlt
          · have hnone := mi'.fds.1.2.2.2.2.2.2.2.2 wr hge
            rw [hdescWr] at hnone; cases hnone
        -- Show `idObs = idNew` by evaluating `createdPipe` at `fildes`
        obtain ⟨sp2, mp2, bp2, vm2, page2, back2, _, rPerm2, alloc2, _, _, _, _, _⟩ :=
          bss_page_props inv fildes.toNat 8 hlo hhi (by decide) hsp
        cases Option.some.inj (vm.symm.trans vm2)
        have hlen4 (x : Nat) : (littleEndianBytes x 4).length = 4 := rfl
        have hlen8 : (littleEndianBytes rd 4 ++ littleEndianBytes wr 4).length = 8 := rfl
        have hbytesAt : ∀ (j : Nat) (hj : j < 8), Control.gateByte u (fildes.toNat + j) =
            some ((littleEndianBytes rd 4 ++ littleEndianBytes wr 4)[j]'(by rw [hlen8]; omega)) := by
          intro j hj
          have hself := writeBytes_readByte_self (inv.endpoint.refined.machine.separateBacking space vm)
            page2 back2 rPerm2 alloc2 (by rw [hlen8]; exact hsp) hwr j (by rw [hlen8]; omega)
          have uSp : u.external.space? ⟨0⟩ = some space := by rw [uExt]; simpa only [KernelData.setTask, KernelData.space?, hspacesMid] using vm
          have userA : AddressSpace.isUserAddress (fildes.toNat + j) = true := by
            change decide (fildes.toNat + j < 2^47 - BackingStore.pageSize) = true
            apply decide_eq_true; unfold BackingStore.pageSize; omega
          unfold Control.gateByte
          simp only [uT, taskSp, uSp, userA, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
          rw [uExt]; simp only [KernelData.setTask]; rw [hbk]; exact hself
        have hmem4 : Spec.Gate.memory u pid1 fildes.toNat 4 = some (octets (littleEndianBytes rd 4)) := by
          have uSp : u.external.space? ⟨0⟩ = some space := by rw [uExt]; simpa only [KernelData.setTask, KernelData.space?, hspacesMid] using vm
          have hrb4 : ∀ (j : Nat) (hj : j < 4), space.readByte? b' .read (fildes.toNat + j) =
              some ((littleEndianBytes rd 4)[j]'(by rw [hlen4]; omega)) := by
            intro j hj
            have h := writeBytes_readByte_self (inv.endpoint.refined.machine.separateBacking space vm)
              page2 back2 rPerm2 alloc2 (by rw [hlen8]; exact hsp) hwr j (by rw [hlen8]; omega)
            rw [List.getElem_append_left (by rw [hlen4]; omega)] at h
            exact h
          have huA : ∀ k < 4, AddressSpace.isUserAddress (fildes.toNat + k) = true := by
            intro k hk
            change decide (fildes.toNat + k < 2^47 - BackingStore.pageSize) = true
            apply decide_eq_true; unfold BackingStore.pageSize; omega
          have hreadP : (space.readPrefix b' .read fildes.toNat 4).bytes = littleEndianBytes rd 4 := by
            have hr0 := hrb4 0 (by decide); have hr1 := hrb4 1 (by decide)
            have hr2 := hrb4 2 (by decide); have hr3 := hrb4 3 (by decide)
            have hu0 := huA 0 (by decide); have hu1 := huA 1 (by decide)
            have hu2 := huA 2 (by decide); have hu3 := huA 3 (by decide)
            simp only [Nat.add_zero] at hr0 hu0
            simp only [AddressSpace.readPrefix, hu0, hu1, hu2, hu3, Bool.not_true, Bool.false_eq_true,
              ite_false, hr0, hr1, show fildes.toNat + 1 + 1 = fildes.toNat + 2 by omega, hr2,
              show fildes.toNat + 2 + 1 = fildes.toNat + 3 by omega, hr3]
            simp [littleEndianBytes, List.range, List.range.loop]
          have hbkU : u.external.backing = b' := by rw [uExt]; exact hbk
          unfold Spec.Gate.memory
          simp only [uT, taskSp, uSp, hbkU, hreadP, Option.bind_eq_bind, Option.bind_some]
          simp [hlen4, guard, pure]
        have hidEq : idObs = idNew := by
          unfold createdPipe at hcp
          simp only [ha1, hmem4, little_littleEndianBytes_4 (show rd < 2^32 by omega),
            show (293 == 293 && some (BitVec.toInt (0 : BitVec 64)) == some 0) = true by decide, ↓reduceIte,
            hdescRd, hf1, guard, pure, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hcp
          exact hcp.symm
        subst idObs
        refine ⟨urax, idNew, q', hq', hqp, hqsf, hqic, ?_, ?_⟩
        · intro h0
          refine ⟨wr, hwrLt, ?_, ⟨f2, hdescWr, hf2 ▸ rfl, by rw [hf2]; simp [OpenFile.Writable, OpenFlags.O_WRONLY, OpenFile.hasFlag, OpenFlags.O_PATH]⟩, ?_, ?_⟩
          · intro j hj
            have hb := hbytesAt (4 + j) (by omega)
            rw [h0] at hb
            have hadd : (0x451080 : BitVec 64).toNat + (4 + j) = 0x451084 + j := by change 0x451080 + (4 + j) = 0x451084 + j; omega
            rw [hadd] at hb
            rw [List.getElem_append_right (by rw [hlen4]; omega)] at hb
            have hsub : 4 + j - (littleEndianBytes rd 4).length = j := by rw [hlen4]; omega
            simp only [hsub, littleEndianBytes_get wr j hj] at hb
            exact hb
          · refine ⟨k1.freshOpenFile, f1, ?_, hf1 ▸ rfl, by rw [hf1]; simp [OpenFile.Readable, OpenFlags.O_RDONLY, OpenFile.hasFlag, OpenFlags.O_PATH]⟩
            rw [hofU, hmk]
            change (k2.installOpenFile c.task.fileTable wr f2 true).openFiles.openFiles.get? k1.freshOpenFile = some f1
            have hk2At : k2.openFiles.openFiles.get? k1.freshOpenFile = some f1 := by
              rw [openFiles_installOpenFile]; simp
            rw [openFiles_installOpenFile, ite_eq_right (openFile_ne_fresh hk2At)]
            exact hk2At
          · rw [KernelData.pipe?, hpU, hmk]
            simp [Std.TreeMap.get?_eq_getElem?]
        · intro hne0 id0 fd0 p0
          obtain ⟨wrF, wrAt, wrT, wrW⟩ := p0.wrExist
          obtain ⟨rdOid, rdF, rdAt, rdT, rdR⟩ := p0.rdExist
          have hocc : table.occupied fd0 = true := table_occupied_of_descriptorFile oldTask htbl wrAt
          have hneRd : fd0 ≠ rd := installed_pipe_ne_of_occupied hocc low1
          have hneWr : fd0 ≠ wr := installed_pipe_ne_of_occupied2 hocc low2
          have hdisjFd : ∀ j < 4, ∀ k < 8, 0x451084 + j ≠ fildes.toNat + k := by
            rcases hfildes with rfl | rfl | rfl
            · exact (hne0 rfl).elim
            · intro j hj k hk; simp [BitVec.toNat_ofNat]; omega
            · intro j hj k hk; simp [BitVec.toNat_ofNat]; omega
          have hbytesP : ∀ j < 4, Control.gateByte u (0x451084 + j) = some (UInt8.ofNat (fd0 >>> (8 * j))) := by
            intro j hj
            have away : ∀ k < (littleEndianBytes rd 4 ++ littleEndianBytes wr 4).length,
                0x451084 + j ≠ fildes.toNat + k := by
              intro k hk; rw [hlen8] at hk; exact hdisjFd j hj k hk
            have hrb := writeBytes_readByte_away (inv.endpoint.refined.machine.separateBacking space vm) hwr away
            have oldB := p0.fd0Bytes j hj
            have uSp : u.external.space? ⟨0⟩ = some space := by rw [uExt]; simpa only [KernelData.setTask, KernelData.space?, hspacesMid] using vm
            unfold Control.gateByte at oldB ⊢
            simp only [oldTask, uT, taskSp, vm, uSp, Option.bind_eq_bind, Option.bind_some] at oldB ⊢
            rw [uExt]; simp only [KernelData.setTask]; rw [hbk]; simpa only [hrb] using oldB
          have hwrU : descriptorFile? u pid1 fd0 = some wrF := by
            rw [hdescU fd0, ite_eq_right hneWr, ite_eq_right hneRd]; exact wrAt
          have hrdU : u.external.openFiles.openFiles.get? rdOid = some rdF := by
            rw [hofU, hmk]
            change (k2.installOpenFile c.task.fileTable wr f2 true).openFiles.openFiles.get? rdOid = some rdF
            have hk1Rd : k1.openFiles.openFiles.get? rdOid = some rdF := rdAt
            have hk2Rd : k2.openFiles.openFiles.get? rdOid = some rdF := by
              rw [openFiles_installOpenFile, ite_eq_right (openFile_ne_fresh hk1Rd)]; exact hk1Rd
            rw [openFiles_installOpenFile, ite_eq_right (openFile_ne_fresh hk2Rd)]; exact hk2Rd
          have hpipeU : u.external.pipe? id0 = some {} := by
            rw [KernelData.pipe?, hpU, hmk]
            have hneId : idNew ≠ id0 := hidNew ▸ freshPipe_ne p0.pipeEmpty
            have hcmp : compare idNew id0 ≠ .eq := fun h => hneId (Nat.compare_eq_eq.mp h)
            simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, hcmp, ↓reduceIte]
            simpa only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?] using p0.pipeEmpty
          exact ⟨p0.fd0Lt, hbytesP, ⟨wrF, hwrU, wrT, wrW⟩, ⟨rdOid, rdF, hrdU, rdT, rdR⟩, hpipeU⟩

/-! ## `f_400160` (`write`, nr 1) -/

local macro "dl_write_site " pc:num "," bytes:term "," len:num "," idx:num "," depth:num "," step:term "," exactModel:term : term =>
  `(DeadlinesGateSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_400160.fn, Img.place_f_400160⟩, 0, $idx, Img.Fn.f_400160.b0 Img.place_f_400160⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact dl_lifted_pre g,$depth) (by intro s; rfl))

private noncomputable def wrRow400160 : DeadlinesGateSite :=
  dl_write_site 0x400160, [0x45, 0x31, 0xd2], 3, 0, 1,
    (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400160 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x400160 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def wrRow400163 : DeadlinesGateSite :=
  dl_write_site 0x400163, [0x45, 0x31, 0xc0], 3, 1, 3,
    (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400163 0x45 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x400163 0x45 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def wrRow400166 : DeadlinesGateSite :=
  dl_write_site 0x400166, [0x45, 0x31, 0xc9], 3, 2, 5,
    (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400166 0x45 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x400166 0x45 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def wrRow400169 : DeadlinesGateSite :=
  dl_write_site 0x400169, [0xb8, 0x01, 0x00, 0x00, 0x00], 5, 3, 7,
    (fun tsc pf => StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400169 0xb8 (by decide +kernel) 0x1) tsc pf),
    (fun tsc pf => StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400169 0xb8 (by decide +kernel) 0x1) tsc pf)

/-- Preserved registers across `write(fd0, 0x447bb0, count)` (`f_400160`). -/
structure WritePreState (fd0 : Nat) (count : BitVec 64) (s : KernelState) : Prop where
  pc : s.RIP ∈ ([0x400160, 0x400163, 0x400166, 0x400169, 0x40016e] : List (BitVec 64))
  rdi : s.regValue .rdi = BitVec.ofNat 64 fd0
  rsi : s.regValue .rsi = 0x447bb0
  rdx : s.regValue .rdx = count
  rax : s.RIP = 0x40016e → s.regValue .rax = 1
  rbx : s.regValue .rbx = 0x44e040
  rbp : s.regValue .rbp = BitVec.ofNat 64 fd0
  r12 : s.regValue .r12 = 0x447bb0
  r13 : s.regValue .r13 = count
  rsp : s.regValue .rsp = 0x4479c8

theorem WritePreState.of_quietView {fd0 count s u} (qv : PrepQuietView s u) (h : WritePreState fd0 count s) :
    WritePreState fd0 count u := by
  have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
  have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
  exact ⟨hrip ▸ h.pc, (hreg .rdi).trans h.rdi, (hreg .rsi).trans h.rsi, (hreg .rdx).trans h.rdx,
    fun heq => (hreg .rax).trans (h.rax (hrip ▸ heq)), (hreg .rbx).trans h.rbx,
    (hreg .rbp).trans h.rbp, (hreg .r12).trans h.r12, (hreg .r13).trans h.r13,
    (hreg .rsp).trans h.rsp⟩

theorem write_prelude_step {h s w i u es fd0 count} (inv : Invariant installed h s w) (solo : Solo pid1 s)
    (st : WritePreState fd0 count s) (notSys : s.RIP ≠ 0x40016e)
    (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ WritePreState fd0 count u ∧ u.external = s.external ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] := by
  have active := selected_of_solo_prep solo
  have m := inv.endpoint.refined.machine
  have hpc := st.pc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with hpc | hpc | hpc | hpc | hpc
  · obtain ⟨holds, ext, _, rfl⟩ := wrRow400160.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x400163 := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [wrRow400160, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       Eq.trans (holds.agrees.agree (.reg 6) (by simp [wrRow400160, DeadlinesGateSite.ofModels]; decide) rfl) st.rsi,
       Eq.trans (holds.agrees.agree (.reg 2) (by simp [wrRow400160, DeadlinesGateSite.ofModels]; decide) rfl) st.rdx,
       (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [wrRow400160, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 5) (by simp [wrRow400160, DeadlinesGateSite.ofModels]; decide) rfl) st.rbp,
       Eq.trans (holds.agrees.agree (.reg 12) (by simp [wrRow400160, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
       Eq.trans (holds.agrees.agree (.reg 13) (by simp [wrRow400160, DeadlinesGateSite.ofModels]; decide) rfl) st.r13,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [wrRow400160, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := wrRow400163.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x400166 := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [wrRow400163, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       Eq.trans (holds.agrees.agree (.reg 6) (by simp [wrRow400163, DeadlinesGateSite.ofModels]; decide) rfl) st.rsi,
       Eq.trans (holds.agrees.agree (.reg 2) (by simp [wrRow400163, DeadlinesGateSite.ofModels]; decide) rfl) st.rdx,
       (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [wrRow400163, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 5) (by simp [wrRow400163, DeadlinesGateSite.ofModels]; decide) rfl) st.rbp,
       Eq.trans (holds.agrees.agree (.reg 12) (by simp [wrRow400163, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
       Eq.trans (holds.agrees.agree (.reg 13) (by simp [wrRow400163, DeadlinesGateSite.ofModels]; decide) rfl) st.r13,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [wrRow400163, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := wrRow400166.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x400169 := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [wrRow400166, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       Eq.trans (holds.agrees.agree (.reg 6) (by simp [wrRow400166, DeadlinesGateSite.ofModels]; decide) rfl) st.rsi,
       Eq.trans (holds.agrees.agree (.reg 2) (by simp [wrRow400166, DeadlinesGateSite.ofModels]; decide) rfl) st.rdx,
       (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [wrRow400166, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 5) (by simp [wrRow400166, DeadlinesGateSite.ofModels]; decide) rfl) st.rbp,
       Eq.trans (holds.agrees.agree (.reg 12) (by simp [wrRow400166, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
       Eq.trans (holds.agrees.agree (.reg 13) (by simp [wrRow400166, DeadlinesGateSite.ofModels]; decide) rfl) st.r13,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [wrRow400166, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := wrRow400169.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x40016e := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [wrRow400169, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       Eq.trans (holds.agrees.agree (.reg 6) (by simp [wrRow400169, DeadlinesGateSite.ofModels]; decide) rfl) st.rsi,
       Eq.trans (holds.agrees.agree (.reg 2) (by simp [wrRow400169, DeadlinesGateSite.ofModels]; decide) rfl) st.rdx,
       (fun _ => holds.writes),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [wrRow400169, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 5) (by simp [wrRow400169, DeadlinesGateSite.ofModels]; decide) rfl) st.rbp,
       Eq.trans (holds.agrees.agree (.reg 12) (by simp [wrRow400169, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
       Eq.trans (holds.agrees.agree (.reg 13) (by simp [wrRow400169, DeadlinesGateSite.ofModels]; decide) rfl) st.r13,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [wrRow400169, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · exact (notSys hpc).elim

/-- Pending `write(fd0, 0x447bb0, count)` syscall state. -/
structure PendingPipeWrite (id0 : PipeId) (fd0 : Nat) (count : BitVec 64) (s : KernelState) : Prop where
  call : ∃ c : KernelData.PendingSyscall s.external pid1,
    s.external.pendingSyscall? pid1 = some c ∧
    Engine.syscallNumber c.entry.context = 1 ∧
    (Engine.syscallArguments c.entry.context).arg1 = BitVec.ofNat 64 fd0 ∧
    (Engine.syscallArguments c.entry.context).arg2 = 0x447bb0 ∧
    (Engine.syscallArguments c.entry.context).arg3 = count ∧
    c.entry.returnPoint.rip = 0x400170 ∧
    c.entry.context.get .rbx = 0x44e040 ∧
    c.entry.context.get .rbp = BitVec.ofNat 64 fd0 ∧
    c.entry.context.get .r12 = 0x447bb0 ∧
    c.entry.context.get .r13 = count ∧
    c.entry.context.get .rsp = 0x4479c8
  countPos : 1 ≤ count.toNat ∧ count.toNat ≤ 0x3fe
  pipe0 : Pipe0Slot s id0 fd0
  slot : SlotWord s 0x40337e
  only : VM.OnlyTask s pid1
  zombies : VM.NoExternalZombie s.external

theorem PendingPipeWrite.of_quietView {id0 fd0 count s u} (qv : PrepQuietView s u)
    (h : PendingPipeWrite id0 fd0 count s) : PendingPipeWrite id0 fd0 count u := by
  obtain ⟨c, pend, nr, a1, a2, a3, rip, rbx, rbp, r12, r13, rsp⟩ := h.call
  have uCur : u.external.current = some pid1 := qv.view.current.trans c.selected
  have uTask : u.external.task? pid1 = some c.task := by
    simpa only [KernelData.task?, qv.view.tasks, KernelData.PendingSyscall.task, KernelData.TaskAt.task] using
      (Option.some_get c.present).symm
  obtain ⟨c2, pendU, _, hE⟩ := pendingSyscall_transfer c uCur uTask
  exact ⟨⟨c2, pendU, hE ▸ nr, hE ▸ a1, hE ▸ a2, hE ▸ a3, hE ▸ rip, hE ▸ rbx, hE ▸ rbp,
      hE ▸ r12, hE ▸ r13, hE ▸ rsp⟩, h.countPos,
    h.pipe0.of_quietView qv, h.slot.of_quietView qv,
    fun tid t ht => h.only tid t (by simpa only [KernelData.task?, qv.view.tasks] using ht),
    h.zombies.of_processes qv.view.processes⟩

theorem write_syscall_step {h s w i u es id0 fd0 count} (inv : Invariant installed h s w)
    (solo : Solo pid1 s) (st : WritePreState fd0 count s) (atSys : s.RIP = 0x40016e)
    (hc : 1 ≤ count.toNat ∧ count.toNat ≤ 0x3fe) (p0 : Pipe0Slot s id0 fd0)
    (sw : SlotWord s 0x40337e) (run : Engine.step P s (.run i) = .next u es) :
    PendingPipeWrite id0 fd0 count u ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] := by
  have text : ∀ x ∈ codeRange 0x40016e [0x0f, 0x05], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x16e 2 <;> decide +kernel
  obtain ⟨c, pend, nr, rip, gpr, only, zomb, ft, of, pp, nsm, gb, hfd, sc, rfl⟩ :=
    syscall_enter_prep inv solo atSys (by decide) (by decide) (by decide +kernel) text
      (by decide +kernel) run
  have hnr : Engine.syscallNumber c.entry.context = 1 := by rw [nr, st.rax atSys]; decide
  have ha1 : (Engine.syscallArguments c.entry.context).arg1 = BitVec.ofNat 64 fd0 := by
    change c.entry.context.GPR[7] = _; rw [gpr 7 (by decide) (by decide) (by decide)]; exact st.rdi
  have ha2 : (Engine.syscallArguments c.entry.context).arg2 = 0x447bb0 := by
    change c.entry.context.GPR[6] = _; rw [gpr 6 (by decide) (by decide) (by decide)]; exact st.rsi
  have ha3 : (Engine.syscallArguments c.entry.context).arg3 = count := by
    change c.entry.context.GPR[2] = _; rw [gpr 2 (by decide) (by decide) (by decide)]; exact st.rdx
  have p0U : Pipe0Slot u id0 fd0 := by
    obtain ⟨wrF, wrAt, wrT, wrW⟩ := p0.wrExist
    obtain ⟨rdOid, rdF, rdAt, rdT, rdR⟩ := p0.rdExist
    exact ⟨p0.fd0Lt, fun j hj => (gb _).trans (p0.fd0Bytes j hj),
      ⟨wrF, hfd fd0 wrF wrAt, wrT, wrW⟩, ⟨rdOid, rdF, by rw [of]; exact rdAt, rdT, rdR⟩,
      by rw [KernelData.pipe?, pp]; exact p0.pipeEmpty⟩
  refine ⟨⟨⟨c, pend, hnr, ha1, ha2, ha3, rip,
      by change c.entry.context.GPR[3] = _; rw [gpr 3 (by decide) (by decide) (by decide)]; exact st.rbx,
      by change c.entry.context.GPR[5] = _; rw [gpr 5 (by decide) (by decide) (by decide)]; exact st.rbp,
      by change c.entry.context.GPR[12] = _; rw [gpr 12 (by decide) (by decide) (by decide)]; exact st.r12,
      by change c.entry.context.GPR[13] = _; rw [gpr 13 (by decide) (by decide) (by decide)]; exact st.r13,
      by change c.entry.context.GPR[4] = _; rw [gpr 4 (by decide) (by decide) (by decide)]; exact st.rsp⟩,
    hc, p0U, fun j hj => (gb _).trans (sw j hj), only, zomb⟩, nsm, sc, rfl⟩

private theorem empty_pipe_writeChunks {count : Nat} (hc : 1 ≤ count ∧ count ≤ 0x3fe) :
    ({} : LinuxUser.Pipe).writeChunks count true = [count] := by
  unfold LinuxUser.Pipe.writeChunks LinuxUser.Pipe.mergeLength LinuxUser.Pipe.freeSlots
    LinuxUser.Pipe.slots LinuxUser.Pipe.pageSize BackingStore.pageSize
  simp only [List.getLast?_nil, ite_true, Nat.sub_zero, List.length_nil, List.nil_append]
  have hdiv : (count + 4096 - 1) / 4096 = 1 := by omega
  rw [hdiv, show min 16 1 = 1 by decide]
  simp [Nat.min_eq_right (show count ≤ 4096 by omega)]

/-- `pipe_write_bss_outcome` with the shape of the open-file table: the write changes only the
epoll instances (`mapEpolls`). -/
private theorem pipe_write_bss_outcome_files {h s w} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1} {id0 : PipeId} {fd0 : Nat} {count : BitVec 64}
    (hc : 1 ≤ count.toNat ∧ count.toNat ≤ 0x3fe) (p0 : Pipe0Slot s id0 fd0)
    (ctx : Context) (hk : ctx.kernel = s.external) (hev : ctx.events = []) :
    (∀ err, (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩).run ctx = .error err →
      ∀ sp st cnt rem, err ≠ .input (.grewStack sp st cnt rem)) ∧
    (∀ out mid, (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩).run ctx = .ok (out, mid) →
      mid.events = [] ∧
      mid.kernel.current = s.external.current ∧ mid.kernel.tasks = s.external.tasks ∧
      mid.kernel.processes = s.external.processes ∧ mid.kernel.spaces = s.external.spaces ∧
      mid.kernel.backing = s.external.backing ∧ mid.kernel.fileTables = s.external.fileTables ∧
      mid.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ VM.NoKvm mid.kernel ∧
      (∀ oid f, s.external.openFiles.openFiles.get? oid = some f → f.target = .pipe id0 →
        mid.kernel.openFiles.openFiles.get? oid = some f) ∧
      (∃ g, mid.kernel.openFiles = s.external.openFiles.mapEpolls g) ∧
      ∃ v, out = .returns v ∧
        ((v.msb = true ∧ v.toInt < 0 ∧ v.toInt ≠ -4 ∧ v ≠ BitVec.ofInt 64 (-4)) ∨ v = count)) := by
  have hlo : 0x408000 ≤ 0x447bb0 := by decide
  have hhi : 0x447bb0 + count.toNat ≤ 0x554728 := by omega
  have hsp : 0x447bb0 + count.toNat ≤ (0x447bb0 / BackingStore.pageSize + 1) * BackingStore.pageSize := by
    unfold BackingStore.pageSize; omega
  obtain ⟨space, mp, bp, vm, page, back, wPerm, rPerm, alloc, kind, accR, _, noPastR, _⟩ :=
    bss_page_props inv 0x447bb0 count.toNat hlo hhi (by omega) hsp
  have oldTask : s.external.task? pid1 = some call.task := Option.get_mem call.present
  have curTask : s.external.currentTask? = some call.task := by
    simp [KernelData.currentTask?, call.selected, oldTask]
  have taskSp : call.task.space = ⟨0⟩ := inv.endpoint.refined.machine.images.taskSpace call.task oldTask
  have curSp : s.external.currentSpace? = some space := by
    unfold KernelData.currentSpace?; rw [curTask]; simp [taskSp]; exact vm
  obtain ⟨wrFile, wrAt, wrTarget, wrWritable⟩ := p0.wrExist
  have hfdParts : ∃ table entry, s.external.currentFileTable? = some table ∧
      table.descriptors.get? fd0 = some entry ∧
      s.external.openFiles.openFiles.get? entry.openFileId = some wrFile := by
    unfold descriptorFile? at wrAt
    simp only [oldTask, Option.bind_eq_bind, Option.bind_some] at wrAt
    cases htbl : s.external.fileTable? call.task.fileTable with
    | none => rw [htbl] at wrAt; cases wrAt
    | some tbl =>
      rw [htbl] at wrAt; simp only [Option.bind_some] at wrAt
      cases hent : tbl.descriptors.get? fd0 with
      | none => rw [hent] at wrAt; cases wrAt
      | some ent =>
        rw [hent] at wrAt
        exact ⟨tbl, ent, by simp [KernelData.currentFileTable?, curTask, htbl], hent, wrAt⟩
  obtain ⟨table, entry, curTbl, entAt, ofAt⟩ := hfdParts
  have hfdNat : (BitVec.ofNat 32 fd0).toNat = fd0 := by
    have := p0.fd0Lt; simp [BitVec.toNat_ofNat]; omega
  have huserRange : AddressSpace.isUserRange 0x447bb0 count.toNat = true := by
    unfold AddressSpace.isUserRange AddressSpace.userAddressLimit BackingStore.pageSize
    apply decide_eq_true; omega
  have hwrSome : wrFile.writable? = some ⟨wrWritable⟩ := by
    unfold OpenFile.writable?; simp [wrWritable]
  have hminCount : min count.toNat Files.maxRwCount = count.toNat := by
    unfold Files.maxRwCount; omega
  have hchunks := empty_pipe_writeChunks hc
  have hhasR := p0.pipeHasReader
  have hreadBuf : ∀ (c : Context) (faultSeg : Option Nat), c.kernel = s.external → c.events = [] →
      (∀ err, (Files.readBuffers [⟨0x447bb0, count.toNat⟩] count.toNat faultSeg).run c = .error err →
        ∀ sp st cnt rem, err ≠ .input (.grewStack sp st cnt rem)) ∧
      (∀ res c', (Files.readBuffers [⟨0x447bb0, count.toNat⟩] count.toNat faultSeg).run c = .ok (res, c') →
        c'.kernel = s.external ∧ c'.events = []) := by
    intro c faultSeg hck hce
    unfold Files.readBuffers
    have hchk : (checkUserAccess .read 0x447bb0 count.toNat).run c = .ok ((), c) :=
      checkUserAccess_noop_prep (by rw [hck]; exact curTask) taskSp (by rw [hck]; exact vm)
        (by rw [hck]; exact accR) (by rw [hck]; exact noPastR)
    have hne0 : (count.toNat == 0) = false := by simp; omega
    simp only [List.forIn_cons, List.forIn_nil, hne0, Bool.false_eq_true, ite_false, Nat.min_self,
      StateT.run_bind, hchk, except_bind_ok]
    cases faultSeg with
    | none =>
      have hneSeg : ((none : Option Nat) == some 0) = false := rfl
      simp only [hneSeg, Bool.false_eq_true, Option.isSome_none,
        StateT.run_bind, StateT.run_get, getAddressSpace, hck, curSp, huserRange, ↓reduceIte,
        pure_bind, StateT.run_pure]
      cases space.readBytes s.external.backing 0x447bb0 count.toNat with
      | none =>
        have hstepN : (StateT.run (if (count.toNat != 0) = true then (pure none : SysM (Option (List UInt8)))
            else pure (some [])) c) = Except.ok (none, c) := by
          simp only [bne, hne0, Bool.not_false, ↓reduceIte, StateT.run_pure]; rfl
        have hdefEq : (∀ err, (StateT.run (if (count.toNat != 0) = true then (pure none : SysM (Option (List UInt8)))
            else pure (some [])) c) = Except.error err → ∀ sp st cnt rem, err ≠ .input (.grewStack sp st cnt rem)) ∧
          (∀ res c', (StateT.run (if (count.toNat != 0) = true then (pure none : SysM (Option (List UInt8)))
            else pure (some [])) c) = Except.ok (res, c') → c'.kernel = s.external ∧ c'.events = []) := by
          rw [hstepN]; exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h; exact ⟨hck, hce⟩)⟩
        exact hdefEq
      | some bs =>
        simp only [Nat.sub_self]
        exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h; exact ⟨hck, hce⟩)⟩
    | some seg =>
      by_cases hs0 : seg = 0
      · subst hs0
        simp only [beq_self_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
        exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h; exact ⟨hck, hce⟩)⟩
      · have hne : (some seg == some 0) = false := by simp [hs0]
        simp only [hne, Bool.false_eq_true, Option.isSome_some,
          StateT.run_bind, StateT.run_get, getAddressSpace, hck, curSp, huserRange, ↓reduceIte,
          pure_bind, StateT.run_pure]
        cases space.readBytes s.external.backing 0x447bb0 count.toNat with
        | none =>
          exact ⟨(fun _ h _ _ _ _ => by cases h; intro bad; cases bad), (fun _ _ h => by cases h)⟩
        | some bs =>
          exact ⟨(fun _ h _ _ _ _ => by cases h; intro bad; cases bad), (fun _ _ h => by cases h)⟩
  -- Reduce `Write.execute` directly to `Pipe.write`
  have hexecEq : (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩).run ctx =
      (Pipe.write entry.openFileId wrFile id0 0x447bb0 count).run ctx := by
    cases ctx with | mk k ans ev fg cpu =>
    dsimp only at hk; subst hk
    unfold Files.Write.execute
    have hdc : (descriptorContext? s.external table fd0).run ⟨s.external, ans, ev, fg, cpu⟩ =
        .ok (some ⟨fd0, entry, wrFile, entAt, ofAt⟩, ⟨s.external, ans, ev, fg, cpu⟩) := by
      simpa [Pure.pure, Except.pure] using VM.descriptorContext_run s.external table fd0 entry wrFile ⟨s.external, ans, ev, fg, cpu⟩ entAt ofAt
    simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, getFileTable, getAddressSpace,
      pure_bind, except_bind_ok, curTbl, curSp, hfdNat, hdc, Files.checkWrite, hwrSome,
      Files.transferSupport, wrTarget, OpenTarget.properties,
      show (0x447bb0 : BitVec 64).toNat = 0x447bb0 by decide, huserRange, ↓reduceDIte,
      Files.FileOperations.write]
    split <;> try (rw [wrTarget] at *; contradiction)
    rename_i id ht
    rw [wrTarget] at ht; cases ht; rfl
  rw [hexecEq]
  unfold Pipe.write
  simp only [hminCount, show (count.toNat == 0) = false by simp; omega, Bool.false_eq_true, ite_false]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  have hpipeOf : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id0).run ctx = .ok ({}, ctx) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
    simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hk, p0.pipeEmpty]
    rfl
  have hmerge0 : (LinuxUser.Pipe.mergeLength {} count.toNat != 0) = false := by
    simp [LinuxUser.Pipe.mergeLength]
  simp only [StateT.run_bind, hpipeOf, StateT.run_get, pure_bind, except_bind_ok,
    hk, hhasR, Bool.not_true, Bool.false_eq_true, ite_false, hchunks, hmerge0, Bool.and_false,
    show (0x447bb0 : BitVec 64).toNat = 0x447bb0 by decide]
  -- Helper for after failure-choice parsing
  let simWrite (fail : Option (Nat × Errno × Nat)) : SysM Outcome := do
    let mut remaining := [UserBuffer.mk 0x447bb0 count.toNat]
    let mut pipe : LinuxUser.Pipe := {}
    let mut placed := 0
    let mut stopped : Option Errno := none
    for (size, index) in [count.toNat].zipIdx do
      let merge := false && index == 0
      let chosen := (fail.filter fun (atIndex, _) => atIndex == index).map Prod.snd
      let error := chosen.map Prod.fst
      if error == some Errno.ENOMEM then
        if merge || pipe.cachedPages != 0 then throw (.input .invalid)
        stopped := error
        break
      unless merge do pipe := { pipe with cachedPages := pipe.cachedPages - 1 }
      let some bytes ← Files.readBuffers remaining size (chosen.map Prod.snd) | do
        if fail.isSome && error.isNone then throw (.input .invalid)
        unless merge do pipe := pipe.recyclePages 1
        stopped := some Errno.EFAULT
        break
      pipe := if merge then pipe.merge bytes else pipe.push bytes
      remaining := Files.advanceBuffers remaining size
      placed := placed + size
    modifyKernel fun kernel => { kernel with pipes := kernel.pipes.insert id0 pipe }
    let written := 0 + placed
    if let some error := stopped then
      modifyKernel (·.notifyPipeReaders id0 (Poll.readableMask.setWidth 32))
      return Outcome.returns (if written == 0 then error.result else BitVec.ofNat 64 written)
    if placed == count.toNat then
      modifyKernel (·.notifyPipeReaders id0 (Poll.readableMask.setWidth 32))
      return Outcome.returns (BitVec.ofNat 64 written)
    if wrFile.hasFlag OpenFlags.O_NONBLOCK then
      modifyKernel (·.notifyPipeReaders id0 (Poll.readableMask.setWidth 32))
      return Outcome.returns (if written == 0 then Errno.EAGAIN.result else BitVec.ofNat 64 written)
    return Outcome.returns 0
  have afterFail : ∀ (fail : Option (Nat × Errno × Nat)) (c1 : Context),
      c1.kernel = s.external → c1.events = [] →
      (∀ err, (simWrite fail).run c1 = .error err →
        ∀ sp st cnt rem, err ≠ .input (.grewStack sp st cnt rem)) ∧
      (∀ out mid, (simWrite fail).run c1 = .ok (out, mid) →
        mid.events = [] ∧
        mid.kernel.current = s.external.current ∧ mid.kernel.tasks = s.external.tasks ∧
        mid.kernel.processes = s.external.processes ∧ mid.kernel.spaces = s.external.spaces ∧
        mid.kernel.backing = s.external.backing ∧ mid.kernel.fileTables = s.external.fileTables ∧
        mid.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ VM.NoKvm mid.kernel ∧
        (∀ oid f, s.external.openFiles.openFiles.get? oid = some f → f.target = .pipe id0 →
          mid.kernel.openFiles.openFiles.get? oid = some f) ∧
        (∃ g, mid.kernel.openFiles = s.external.openFiles.mapEpolls g) ∧
        ∃ v, out = .returns v ∧
          ((v.msb = true ∧ v.toInt < 0 ∧ v.toInt ≠ -4 ∧ v ≠ BitVec.ofInt 64 (-4)) ∨ v = count)) := by
    intro fail c1 hc1k hc1e
    dsimp only [simWrite]
    have hzip : [count.toNat].zipIdx = [(count.toNat, 0)] := rfl
    simp only [hzip, List.forIn_cons, List.forIn_nil, Bool.false_and, Bool.false_or,
      Bool.false_eq_true, ite_false]
    by_cases hnomem : ((((fail.filter fun (atIndex, _) => atIndex == 0).map Prod.snd).map Prod.fst) == some Errno.ENOMEM) = true
    · have herrEq : (((fail.filter fun (atIndex, _) => atIndex == 0).map Prod.snd).map Prod.fst) = some Errno.ENOMEM :=
        beq_iff_eq.mp hnomem
      simp only [herrEq, ↓reduceIte, show (({} : LinuxUser.Pipe).cachedPages != 0) = false by decide,
        Bool.false_eq_true, StateT.run_bind, StateT.run_get, StateT.run_pure, modifyKernel,
        setKernel, StateT.run_modify, pure_bind, Nat.add_zero, beq_self_eq_true]
      constructor
      · intro err h; cases h
      · intro out mid h; cases h
        refine ⟨hc1e, by rw [hc1k]; rfl, by rw [hc1k]; rfl, by rw [hc1k]; rfl, by rw [hc1k]; rfl, by rw [hc1k]; rfl,
          by rw [hc1k]; rfl, by rw [hc1k]; rfl,
          VM.noKvm_mapEpolls ⟨by rw [hc1k]; exact inv.endpoint.noKvm.files, by rw [hc1k]; exact inv.endpoint.noKvm.vms⟩ _,
          ?_, ⟨_, by rw [← hc1k]; rfl⟩, Errno.ENOMEM.result, rfl, .inl (by decide)⟩
        intro oid f hf hp
        exact mapEpolls_get?_pipe _ _ (by rw [hc1k]; exact hf) hp
    · have hnomemF : ((((fail.filter fun (atIndex, _) => atIndex == 0).map Prod.snd).map Prod.fst) == some Errno.ENOMEM) = false :=
        Bool.eq_false_iff.mpr hnomem
      simp only [hnomemF, Bool.false_eq_true, ite_false, StateT.run_bind]
      cases hrb : (Files.readBuffers [⟨0x447bb0, count.toNat⟩] count.toNat
          (((fail.filter fun (atIndex, _) => atIndex == 0).map Prod.snd).map Prod.snd)).run c1 with
      | error e =>
        exact ⟨fun err h => by cases h; exact (hreadBuf c1 _ hc1k hc1e).1 e hrb, fun _ _ h => by cases h⟩
      | ok p =>
        obtain ⟨res, c2⟩ := p
        obtain ⟨hc2k, hc2e⟩ := (hreadBuf c1 _ hc1k hc1e).2 res c2 hrb
        cases res with
        | none =>
          simp only [StateT.run_bind, StateT.run_get, modifyKernel, setKernel,
            StateT.run_modify, pure_bind]
          split
          · exact ⟨(fun _ h _ _ _ _ => by cases h; intro bad; cases bad), (fun _ _ h => by cases h)⟩
          · constructor
            · intro _ h; cases h
            · intro out mid h; cases h
              refine ⟨hc2e, by rw [hc2k]; rfl, by rw [hc2k]; rfl, by rw [hc2k]; rfl, by rw [hc2k]; rfl, by rw [hc2k]; rfl,
                by rw [hc2k]; rfl, by rw [hc2k]; rfl,
                VM.noKvm_mapEpolls ⟨by rw [hc2k]; exact inv.endpoint.noKvm.files, by rw [hc2k]; exact inv.endpoint.noKvm.vms⟩ _,
                ?_, ⟨_, by rw [← hc2k]; rfl⟩, Errno.EFAULT.result, rfl, .inl (by decide)⟩
              intro oid f hf hp
              exact mapEpolls_get?_pipe _ _ (by rw [hc2k]; exact hf) hp
        | some bs =>
          simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, modifyKernel, setKernel,
            StateT.run_modify, pure_bind, except_bind_ok, Nat.zero_add]
          let c3 : Context := { c2 with kernel := { c2.kernel with pipes := c2.kernel.pipes.insert id0 (LinuxUser.Pipe.push {} bs) } }
          change (∀ err, (StateT.run (if (count.toNat == count.toNat) = true then
              (do modifyKernel (·.notifyPipeReaders id0 (Poll.readableMask.setWidth 32))
                  pure (Outcome.returns (BitVec.ofNat 64 count.toNat))) else _) c3) = Except.error err → _) ∧
            (∀ out mid, (StateT.run (if (count.toNat == count.toNat) = true then
              (do modifyKernel (·.notifyPipeReaders id0 (Poll.readableMask.setWidth 32))
                  pure (Outcome.returns (BitVec.ofNat 64 count.toNat))) else _) c3) = Except.ok (out, mid) → _)
          simp only [beq_self_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure,
            modifyKernel, setKernel, StateT.run_modify, pure_bind]
          constructor
          · intro _ h; cases h
          · intro out mid h; cases h
            dsimp only [c3]
            refine ⟨hc2e, by rw [hc2k]; rfl, by rw [hc2k]; rfl, by rw [hc2k]; rfl, by rw [hc2k]; rfl, by rw [hc2k]; rfl,
              by rw [hc2k]; rfl, by rw [hc2k]; rfl,
              VM.noKvm_mapEpolls ⟨by rw [hc2k]; exact inv.endpoint.noKvm.files, by rw [hc2k]; exact inv.endpoint.noKvm.vms⟩ _,
              ?_, ⟨_, by rw [← hc2k]; rfl⟩, BitVec.ofNat 64 count.toNat, rfl, .inr (by apply BitVec.eq_of_toNat_eq; simp)⟩
            intro oid f hf hp
            exact mapEpolls_get?_pipe _ _ (by rw [hc2k]; exact hf) hp
  -- Match on `ctx.answers` for the failure choice header
  let pipeWriteBody (fail : Option (Nat × Errno × Nat)) : SysM Outcome := do
    let mut remaining := [UserBuffer.mk 0x447bb0 count.toNat]
    let mut pipe : LinuxUser.Pipe := {}
    let mut placed := 0
    let mut stopped : Option Errno := none
    for (size, index) in [count.toNat].zipIdx do
      let merge := false && index == 0
      let chosen := (fail.filter fun (atIndex, _) => atIndex == index).map Prod.snd
      let error := chosen.map Prod.fst
      if error == some Errno.ENOMEM then
        if merge || pipe.cachedPages != 0 then throw (.input .invalid)
        stopped := error
        break
      unless merge do pipe := { pipe with cachedPages := pipe.cachedPages - 1 }
      let some bytes ← Files.readBuffers remaining size (chosen.map Prod.snd) | do
        if fail.isSome && error.isNone then throw (.input .invalid)
        unless merge do pipe := pipe.recyclePages 1
        stopped := some Errno.EFAULT
        break
      pipe := if merge then pipe.merge bytes else pipe.push bytes
      remaining := Files.advanceBuffers remaining size
      placed := placed + size
    (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id0 pipe
    let written := 0 + placed
    if let some error := stopped then
      (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id0 true
      return Outcome.returns ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult) written error)
    if placed == count.toNat then
      (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id0 true
      return Outcome.returns (BitVec.ofNat 64 written)
    if wrFile.hasFlag OpenFlags.O_NONBLOCK then
      (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id0 true
      return Outcome.returns ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult) written Errno.EAGAIN)
    if placed != 0 && (← getCurrentTask).signalPending then
      (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id0 true
      return Outcome.returns (BitVec.ofNat 64 written)
    if ({} : LinuxUser.Pipe).isEmpty then
      (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id0
    block (match remaining with
      | [b] => .pipeWrite entry.openFileId (BitVec.ofNat 64 b.address) (count.toNat - placed) written
      | _ => .pipeWritev entry.openFileId remaining (count.toNat - placed) written)
  have hstepEq : ∀ fail c1, (pipeWriteBody fail).run c1 = (simWrite fail).run c1 := by
    intro fail c1
    dsimp only [pipeWriteBody, simWrite]
    have hzip : [count.toNat].zipIdx = [(count.toNat, 0)] := rfl
    simp only [hzip, List.forIn_cons, List.forIn_nil, Bool.false_and, Bool.false_or,
      Bool.false_eq_true, ite_false]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold
      $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.setPipe))
      $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))
      $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyReaders))
      $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writeResult))))
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, StateT.run_bind]
    split
    · rename_i hne
      have herrEq := beq_iff_eq.mp hne
      split
      · rfl
      · simp only [herrEq, StateT.run_bind, StateT.run_get, StateT.run_pure, modifyKernel, setKernel,
          StateT.run_modify, pure_bind]
    · simp only [StateT.run_bind]
      cases hrb : (Files.readBuffers [⟨0x447bb0, count.toNat⟩] count.toNat
          (((fail.filter fun (atIndex, _) => atIndex == 0).map Prod.snd).map Prod.snd)).run c1 with
      | error e => rfl
      | ok p =>
        obtain ⟨opt, c2⟩ := p
        cases opt with
        | none =>
          split
          · rfl
          · simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, modifyKernel, setKernel,
              StateT.run_modify, pure_bind, except_bind_ok]
        | some bs =>
          simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, modifyKernel, setKernel,
            StateT.run_modify, pure_bind, except_bind_ok, Nat.zero_add]
          let c3 : Context := { c2 with kernel := { c2.kernel with pipes := c2.kernel.pipes.insert id0 (LinuxUser.Pipe.push {} bs) } }
          change (if (count.toNat == count.toNat) = true then
              (do modifyKernel (·.notifyPipeReaders id0 (Poll.readableMask.setWidth 32))
                  let _ ← get; pure ()
                  pure (Outcome.returns (BitVec.ofNat 64 count.toNat))) else _).run c3 =
            (if (count.toNat == count.toNat) = true then
              (do modifyKernel (·.notifyPipeReaders id0 (Poll.readableMask.setWidth 32))
                  pure (Outcome.returns (BitVec.ofNat 64 count.toNat))) else _).run c3
          simp only [beq_self_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure,
            modifyKernel, setKernel, StateT.run_modify, pure_bind]
  have finishFail : ∀ (f : Option (Nat × Errno × Nat)) (c : Context),
      c.kernel = s.external → c.events = [] →
      (∀ err, (pipeWriteBody f).run c = .error err →
        ∀ sp st cnt rem, err ≠ .input (.grewStack sp st cnt rem)) ∧
      (∀ out mid, (pipeWriteBody f).run c = .ok (out, mid) →
        mid.events = [] ∧
        mid.kernel.current = s.external.current ∧ mid.kernel.tasks = s.external.tasks ∧
        mid.kernel.processes = s.external.processes ∧ mid.kernel.spaces = s.external.spaces ∧
        mid.kernel.backing = s.external.backing ∧ mid.kernel.fileTables = s.external.fileTables ∧
        mid.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ VM.NoKvm mid.kernel ∧
        (∀ oid f, s.external.openFiles.openFiles.get? oid = some f → f.target = .pipe id0 →
          mid.kernel.openFiles.openFiles.get? oid = some f) ∧
        (∃ g, mid.kernel.openFiles = s.external.openFiles.mapEpolls g) ∧
        ∃ v, out = .returns v ∧
          ((v.msb = true ∧ v.toInt < 0 ∧ v.toInt ≠ -4 ∧ v ≠ BitVec.ofInt 64 (-4)) ∨ v = count)) := by
    intro f c hck hce
    simp only [hstepEq]
    exact afterFail f c hck hce
  -- lean-x86: the failure header is a `Pipe.WriteChoice` over the one copy; each choice
  -- runs the loop of the failure it names.
  have hL1 : ∀ i : Fin (({} : LinuxUser.Pipe).writeChunks count.toNat true).length, i.val = 0 := by
    intro i
    have h1 : (({} : LinuxUser.Pipe).writeChunks count.toNat true).length = 1 := by rw [hchunks]; rfl
    have := i.isLt
    omega
  have hwcR : ProvableZdr.Gate.Proof.Walk.Reads
      (Pipe.WriteChoice.read (({} : LinuxUser.Pipe).writeChunks count.toNat true).length) :=
    readsWriteChoice _
  constructor
  · intro err herr sp st cnt rem
    cases hwc : (Pipe.WriteChoice.read (({} : LinuxUser.Pipe).writeChunks count.toNat true).length).run ctx with
    | error e =>
      rw [hwc] at herr
      cases herr
      exact NoGrow.writeChoice _ _ _ hwc sp st cnt rem
    | ok p =>
      obtain ⟨ch, c1⟩ := p
      rw [hwc] at herr
      have k1 : c1.kernel = s.external := (hwcR hwc).trans hk
      have e1 : c1.events = [] := (KeepsEvents.writeChoice _ _ _ _ hwc).trans hev
      cases ch with
      | copied => exact (finishFail none c1 k1 e1).1 err herr sp st cnt rem
      | faulted i seg =>
        obtain ⟨iv, hiv⟩ := i
        obtain rfl : iv = 0 := hL1 ⟨iv, hiv⟩
        exact (finishFail (some (0, Errno.EFAULT, seg)) c1 k1 e1).1 err herr sp st cnt rem
      | outOfMemory i =>
        obtain ⟨iv, hiv⟩ := i
        obtain rfl : iv = 0 := hL1 ⟨iv, hiv⟩
        exact (finishFail (some (0, Errno.ENOMEM, 0)) c1 k1 e1).1 err herr sp st cnt rem
  · intro out mid hok
    cases hwc : (Pipe.WriteChoice.read (({} : LinuxUser.Pipe).writeChunks count.toNat true).length).run ctx with
    | error e =>
      rw [hwc] at hok
      cases hok
    | ok p =>
      obtain ⟨ch, c1⟩ := p
      rw [hwc] at hok
      have k1 : c1.kernel = s.external := (hwcR hwc).trans hk
      have e1 : c1.events = [] := (KeepsEvents.writeChoice _ _ _ _ hwc).trans hev
      cases ch with
      | copied => exact (finishFail none c1 k1 e1).2 out mid hok
      | faulted i seg =>
        obtain ⟨iv, hiv⟩ := i
        obtain rfl : iv = 0 := hL1 ⟨iv, hiv⟩
        exact (finishFail (some (0, Errno.EFAULT, seg)) c1 k1 e1).2 out mid hok
      | outOfMemory i =>
        obtain ⟨iv, hiv⟩ := i
        obtain rfl : iv = 0 := hL1 ⟨iv, hiv⟩
        exact (finishFail (some (0, Errno.ENOMEM, 0)) c1 k1 e1).2 out mid hok

/-- Projection of `pipe_write_bss_outcome_files`. -/
private theorem pipe_write_bss_outcome {h s w} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1} {id0 : PipeId} {fd0 : Nat} {count : BitVec 64}
    (hc : 1 ≤ count.toNat ∧ count.toNat ≤ 0x3fe) (p0 : Pipe0Slot s id0 fd0)
    (ctx : Context) (hk : ctx.kernel = s.external) (hev : ctx.events = []) :
    (∀ err, (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩).run ctx = .error err →
      ∀ sp st cnt rem, err ≠ .input (.grewStack sp st cnt rem)) ∧
    (∀ out mid, (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩).run ctx = .ok (out, mid) →
      mid.events = [] ∧
      mid.kernel.current = s.external.current ∧ mid.kernel.tasks = s.external.tasks ∧
      mid.kernel.processes = s.external.processes ∧ mid.kernel.spaces = s.external.spaces ∧
      mid.kernel.backing = s.external.backing ∧ mid.kernel.fileTables = s.external.fileTables ∧
      mid.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ VM.NoKvm mid.kernel ∧
      (∀ oid f, s.external.openFiles.openFiles.get? oid = some f → f.target = .pipe id0 →
        mid.kernel.openFiles.openFiles.get? oid = some f) ∧
      ∃ v, out = .returns v ∧
        ((v.msb = true ∧ v.toInt < 0 ∧ v.toInt ≠ -4 ∧ v ≠ BitVec.ofInt 64 (-4)) ∨ v = count)) := by
  have full := pipe_write_bss_outcome_files inv (call := call) hc p0 ctx hk hev
  refine ⟨full.1, fun out mid ran => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, a12⟩ := full.2 out mid ran
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a12⟩

/-- Monitor update for PID 1's `write(fd0, 0x447bb0, count)` on pipe `id0`. -/
private theorem pipe_write_monitor_update {h s w u w' answers id0 fd0 count}
    (inv : Invariant installed h s w) (_inv' : Invariant installed (h ++ [⟨s, .reply answers, u, []⟩]) u w')
    {keys i q} (hph : (monAt installed h).session.phase = .starting keys i)
    (hq : (monAt installed h).attempts[i]? = some q) (hq0 : q.pipes[0]? = some id0)
    (p0 : Pipe0Slot s id0 fd0)
    {c : Call} (hcall : (Edge.mk s (.reply answers) u []).call = some c)
    (htid : c.tid = pid1) (hnr : c.nr = 1) (ha1 : c.args.arg1 = BitVec.ofNat 64 fd0)
    (_ha3 : c.args.arg3 = count) {v : BitVec 64} (hres : c.result = some v.toInt)
    (nsmEq : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    (monAt installed (h ++ [⟨s, .reply answers, u, []⟩])).session.phase = .starting keys i ∧
    ((v.toInt < 0 ∧ v.toInt ≠ -4) →
      ∃ q', (monAt installed (h ++ [⟨s, .reply answers, u, []⟩])).attempts[i]? = some q' ∧
        q'.setupFailed = true) ∧
    (0 < v.toInt →
      (monAt installed (h ++ [⟨s, .reply answers, u, []⟩])).attempts[i]? = some q) := by
  let e : Edge := ⟨s, .reply answers, u, []⟩
  have ⟨_, hact, _, hq', _, _, hqt, _⟩ := monAt_starting_invariants inv.endpoint.monitor hph
  cases Option.some.inj (hq'.symm.trans hq)
  obtain ⟨wrFile, wrAt, wrTarget, wrWritable⟩ := p0.wrExist
  have hcf : e.callFile c = some wrFile := by
    unfold Edge.callFile
    simp only [e, htid, ha1]
    have hw : (BitVec.ofNat 64 fd0).setWidth 32 = BitVec.ofNat 32 fd0 := by
      apply BitVec.eq_of_toNat_eq; have := p0.fd0Lt; simp [BitVec.toNat_ofNat]
    rw [hw, show (BitVec.ofNat 32 fd0).toNat = fd0 by have := p0.fd0Lt; simp [BitVec.toNat_ofNat]; omega]
    exact wrAt
  have hpeer : installed.vsock.peer s wrFile = none := by
    simp [installed, vsockAPI, KernelData.socketForTarget?, wrTarget]
  have hnsm : installed.nsm.observe e = ([], []) := by
    simp [installed, nsmAPI, e, nsmEq, guard, bind, Option.bind, failure, Alternative.failure]
  let a := monAt installed h
  have hactA : a.active = some i := hact
  have hqA : a.attempts[i]? = some q := hq
  have hphA : a.session.phase = .starting keys i := hph
  have hstep : observe installed a e = (obsFn% requestStep) a q e c v.toInt := by
    unfold observe
    simp only [Id.run, pure, bind, e, List.filterMap_nil, List.forIn_nil, hnsm, List.isEmpty_nil,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcall, htid, bne_self_eq_false, hnr, hres,
      hactA, hqA, Option.bind_some, Option.isNone_some, hcf, wrTarget, hpeer, hphA, hq0, hqt,
      Option.isNone_none, beq_self_eq_true, Bool.and_self, Bool.and_false, Option.any_some,
      show ((none : Option (Nat × Nat)) == some (3, 5000)) = false by decide,
      show (1 == 62) = false by decide, show (1 == 34) = false by decide,
      show (1 == 2) = false by decide, show (1 == 318) = false by decide,
      Bool.false_and]
  have hmNext : monAt installed (h ++ [e]) = {(obsFn% requestStep) a q e c v.toInt with pos := a.pos + 1} := by
    unfold monAt monitor; rw [List.foldl_append]
    change {observe installed a e with pos := a.pos + 1} = _
    rw [hstep]
  revert hmNext
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.requestStep))))
  intro hmNext
  simp only [Id.run, pure, hnr, show (1 == 3) = false by decide, Bool.false_and,
    Bool.false_eq_true, hqt, Option.isNone_none, ↓reduceIte, hcf, wrTarget, hq0,
    beq_self_eq_true, decide_eq_true wrWritable, Bool.and_self, Bool.true_and] at hmNext
  refine ⟨?_, ?_, ?_⟩
  · rw [hmNext]; split
    · exact (modifyAttempt_phase a _).trans hph
    · exact hph
  · rintro ⟨hneg, hne4⟩
    have hcond : ((decide (v.toInt < 0) && (v.toInt != -4)) || (v.toInt == 0 && c.args.arg3 != 0)) = true := by
      simp [hneg, hne4]
    rw [hmNext, ite_eq_left hcond]
    exact ⟨{q with setupFailed := true}, modifyAttempt_attempts_active a hact hq _, rfl⟩
  · intro hpos
    have hcond : ((decide (v.toInt < 0) && (v.toInt != -4)) || (v.toInt == 0 && c.args.arg3 != 0)) = false := by
      have h1 : ¬ (v.toInt < 0) := by omega
      have h2 : v.toInt ≠ 0 := by omega
      simp [h1, h2]
    rw [hmNext, ite_eq_right (by rw [hcond]; decide)]
    exact hq

/-- Reply step for `write(fd0, 0x447bb0, count)` on the fresh input pipe `id0`. -/
theorem pipe_write_reply_step {h s w u w' es answers id0 fd0 count keys i q}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (inv' : Invariant installed (h ++ [⟨s, .reply answers, u, es⟩]) u w')
    (hph : (monAt installed h).session.phase = .starting keys i)
    (hq : (monAt installed h).attempts[i]? = some q) (hq0 : q.pipes[0]? = some id0)
    (pend : PendingPipeWrite id0 fd0 count s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Solo pid1 u ∧ u.RIP = 0x400170 ∧
      u.regValue .rbx = 0x44e040 ∧ u.regValue .rbp = BitVec.ofNat 64 fd0 ∧
      u.regValue .r12 = 0x447bb0 ∧ u.regValue .r13 = count ∧
      u.regValue .rsp = 0x4479c8 ∧ SlotWord u 0x40337e ∧ Pipe0CloseSlot u id0 fd0 ∧
      stackChange ⟨s, .reply answers, u, es⟩ = .keep ∧ es = [] ∧
      (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session.phase = .starting keys i ∧
      (((u.regValue .rax).msb = true ∧ u.regValue .rax ≠ BitVec.ofInt 64 (-4) ∧
        ∃ q', (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).attempts[i]? = some q' ∧
          q'.setupFailed = true) ∨
       (u.regValue .rax = count ∧
        (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).attempts[i]? = some q)) := by
  obtain ⟨c, hpend, hnr, ha1, ha2, ha3, hrip, hrbx, hrbp, hr12, hr13, hrsp⟩ := pend.call
  have allow := inv.endpoint.pid1Process.seccomp c
  have step' := step
  simp only [Engine.step, c.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, hpend, Engine.replySyscall, allow, hnr] at step'
  cases hexec : Syscalls.execute s.external 1 (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) with
  | error err => rw [hexec] at step'; cases err <;> contradiction
  | ok r =>
    rw [hexec] at step'
    have hcat : Syscalls.catalog.lookup 1 =
        some (fun raw => growingStacks (Files.Write.execute (Files.Write.Arguments.decode raw))) := rfl
    unfold Syscalls.execute at hexec
    rw [hcat] at hexec
    dsimp only at hexec
    have hdec : Files.Write.Arguments.decode (Engine.syscallArguments c.entry.context) =
        ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩ := by
      unfold Files.Write.Arguments.decode
      rw [ha1, ha2, ha3]
      congr 1
      apply BitVec.eq_of_toNat_eq; have := pend.pipe0.fd0Lt; simp [BitVec.toNat_ofNat]
    rw [hdec] at hexec
    let ctx0 : Context := { kernel := s.external, answers := answers, events := [], failedGrowths := none, cpu := Engine.cpuInfo P }
    have hbody := pipe_write_bss_outcome inv (call := c) pend.countPos pend.pipe0
      {ctx0 with failedGrowths := some []} rfl rfl
    have hgs := growingStacks_single_prep (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩) ctx0 hbody.1
    cases hrun : (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩).run {ctx0 with failedGrowths := some []} with
    | error e =>
      exact (runOutcome_err (withDriverRelease_err (hgs.1 e hrun)) hexec).elim
    | ok pair =>
      obtain ⟨out, mid⟩ := pair
      have hgok := hgs.2 out mid hrun
      obtain ⟨hev, hcur, htasks, hprocs, hspaces, hback, hft, hnsm, hno, hpipeF, v, rfl, hvCase⟩ :=
        hbody.2 out mid hrun
      have oldTask : s.external.task? pid1 = some c.task := Option.get_mem c.present
      have hcurMid : mid.kernel.current = some pid1 := hcur.trans c.selected
      have htaskMid : mid.kernel.task? pid1 = some c.task := by simpa only [KernelData.task?, htasks] using oldTask
      have hrun2 : (Syscalls.withDriverReleaseOnReturn
          (growingStacks (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩))).run ctx0 =
          .ok (.returns v, {mid with failedGrowths := none}) :=
        withDriverRelease_noop_returns hgok hno.allKvmReferenced
          ⟨c.task, by simp [KernelData.currentTask?, hcurMid, htaskMid]⟩
      have hrEq : r = ⟨.returns v, mid.kernel, mid.events⟩ :=
        runOutcome_returns (mid := {mid with failedGrowths := none}) hrun2 hexec
      subst r
      dsimp only at step'
      rw [hev] at step'
      obtain ⟨uEq, rfl⟩ := completeSyscall_return_prep inv mi hcurMid htaskMid step'
      have su := returned_solo uEq hcurMid htasks hprocs pend.only pend.zombies
      have urip : u.RIP = 0x400170 := by rw [uEq]; exact (returned_rip ..).trans hrip
      have urax : u.regValue .rax = v := by rw [uEq]; exact returned_rax ..
      have urbx : u.regValue .rbx = 0x44e040 := by rw [uEq]; exact (returned_reg_eq _ _ _ _ .rbx (by decide)).trans hrbx
      have urbp : u.regValue .rbp = BitVec.ofNat 64 fd0 := by rw [uEq]; exact (returned_reg_eq _ _ _ _ .rbp (by decide)).trans hrbp
      have ur12 : u.regValue .r12 = 0x447bb0 := by rw [uEq]; exact (returned_reg_eq _ _ _ _ .r12 (by decide)).trans hr12
      have ur13 : u.regValue .r13 = count := by rw [uEq]; exact (returned_reg_eq _ _ _ _ .r13 (by decide)).trans hr13
      have ursp : u.regValue .rsp = 0x4479c8 := by rw [uEq]; exact (returned_reg_eq _ _ _ _ .rsp (by decide)).trans hrsp
      have uExt : u.external = mid.kernel.setTask pid1 {c.task with phase := .user} := by rw [uEq]; rfl
      have hgb : ∀ addr, Control.gateByte u addr = Control.gateByte s addr := by
        intro addr
        have uT : u.external.task? pid1 = some {c.task with phase := .user} := by rw [uExt, task?_setTask]; simp
        unfold Control.gateByte
        simp only [oldTask, uT, Option.bind_eq_bind, Option.bind_some]
        rw [uExt]; simp only [KernelData.setTask, KernelData.space?, hspaces, hback]
      have hslotU : SlotWord u 0x40337e := fun j hj => (hgb _).trans (pend.slot j hj)
      have hp0U : Pipe0CloseSlot u id0 fd0 := by
        obtain ⟨wrFile, wrAt, wrTarget, wrWritable⟩ := pend.pipe0.wrExist
        refine ⟨pend.pipe0.fd0Lt, fun j hj => (hgb _).trans (pend.pipe0.fd0Bytes j hj),
          ⟨wrFile, ?_, wrTarget, wrWritable⟩⟩
        have uT : u.external.task? pid1 = some {c.task with phase := .user} := by rw [uExt, task?_setTask]; simp
        unfold descriptorFile? KernelData.fileTable? at wrAt ⊢
        simp only [oldTask, uT, Option.bind_eq_bind, Option.bind_some] at wrAt ⊢
        rw [uExt]; simp only [KernelData.setTask, hft]
        cases htbl : s.external.fileTables.get? c.task.fileTable with
        | none => rw [htbl] at wrAt; cases wrAt
        | some tbl =>
          rw [htbl] at wrAt; simp only [Option.bind_some] at wrAt ⊢
          cases hent : tbl.descriptors.get? fd0 with
          | none => rw [hent] at wrAt; cases wrAt
          | some ent =>
            rw [hent] at wrAt; simp only [Option.bind_some] at wrAt ⊢
            exact hpipeF ent.openFileId wrFile wrAt wrTarget
      have hcall : (Edge.mk s (.reply answers) u []).call =
          some ⟨pid1, 1, Engine.syscallArguments c.entry.context, some v.toInt⟩ :=
        edge_call_returned hpend hnr uEq
      have hnsmEq : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [uExt]; exact hnsm
      have hmon := pipe_write_monitor_update inv inv' hph hq hq0 pend.pipe0 hcall rfl rfl ha1 ha3 rfl hnsmEq
      refine ⟨su, urip, urbx, urbp, ur12, ur13, ursp, hslotU, hp0U,
        stackChange_of_nonrun (fun _ h => by cases h), rfl, hmon.1, ?_⟩
      rw [urax]
      rcases hvCase with ⟨hmsb, hneg, hne4, hneBv4⟩ | rfl
      · exact .inl ⟨hmsb, hneBv4, hmon.2.1 ⟨hneg, hne4⟩⟩
      · have hpos : 0 < v.toInt := by
          have ⟨hlo, hhi⟩ := pend.countPos
          rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
          omega
        exact .inr ⟨rfl, hmon.2.2 hpos⟩

/-- The kernel half of `pipe_write_reply_step`: the input write's reply changes the open-file
table only by `mapEpolls` and keeps the descriptor tables. -/
theorem pipe_write_reply_step_files {h s w u es answers id0 fd0 count}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (pend : PendingPipeWrite id0 fd0 count s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    (∃ g, u.external.openFiles = s.external.openFiles.mapEpolls g) ∧
      u.external.fileTables = s.external.fileTables := by
  obtain ⟨c, hpend, hnr, ha1, ha2, ha3, hrip, hrbx, hrbp, hr12, hr13, hrsp⟩ := pend.call
  have allow := inv.endpoint.pid1Process.seccomp c
  have step' := step
  simp only [Engine.step, c.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, hpend, Engine.replySyscall, allow, hnr] at step'
  cases hexec : Syscalls.execute s.external 1 (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) with
  | error err => rw [hexec] at step'; cases err <;> contradiction
  | ok r =>
    rw [hexec] at step'
    have hcat : Syscalls.catalog.lookup 1 =
        some (fun raw => growingStacks (Files.Write.execute (Files.Write.Arguments.decode raw))) := rfl
    unfold Syscalls.execute at hexec
    rw [hcat] at hexec
    dsimp only at hexec
    have hdec : Files.Write.Arguments.decode (Engine.syscallArguments c.entry.context) =
        ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩ := by
      unfold Files.Write.Arguments.decode
      rw [ha1, ha2, ha3]
      congr 1
      apply BitVec.eq_of_toNat_eq; have := pend.pipe0.fd0Lt; simp [BitVec.toNat_ofNat]
    rw [hdec] at hexec
    let ctx0 : Context := { kernel := s.external, answers := answers, events := [], failedGrowths := none, cpu := Engine.cpuInfo P }
    have hbody := pipe_write_bss_outcome_files inv (call := c) pend.countPos pend.pipe0
      {ctx0 with failedGrowths := some []} rfl rfl
    have hgs := growingStacks_single_prep (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩) ctx0 hbody.1
    cases hrun : (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩).run {ctx0 with failedGrowths := some []} with
    | error e =>
      exact (runOutcome_err (withDriverRelease_err (hgs.1 e hrun)) hexec).elim
    | ok pair =>
      obtain ⟨out, mid⟩ := pair
      have hgok := hgs.2 out mid hrun
      obtain ⟨hev, hcur, htasks, -, -, -, hft, -, hno, -, hopen, v, rfl, -⟩ :=
        hbody.2 out mid hrun
      have oldTask : s.external.task? pid1 = some c.task := Option.get_mem c.present
      have hcurMid : mid.kernel.current = some pid1 := hcur.trans c.selected
      have htaskMid : mid.kernel.task? pid1 = some c.task := by simpa only [KernelData.task?, htasks] using oldTask
      have hrun2 : (Syscalls.withDriverReleaseOnReturn
          (growingStacks (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩))).run ctx0 =
          .ok (.returns v, {mid with failedGrowths := none}) :=
        withDriverRelease_noop_returns hgok hno.allKvmReferenced
          ⟨c.task, by simp [KernelData.currentTask?, hcurMid, htaskMid]⟩
      have hrEq : r = ⟨.returns v, mid.kernel, mid.events⟩ :=
        runOutcome_returns (mid := {mid with failedGrowths := none}) hrun2 hexec
      subst r
      dsimp only at step'
      rw [hev] at step'
      obtain ⟨uEq, -⟩ := completeSyscall_return_prep inv mi hcurMid htaskMid step'
      have uExt : u.external = mid.kernel.setTask pid1 {c.task with phase := .user} := by rw [uEq]; rfl
      rw [uExt]
      exact ⟨hopen, hft⟩

/-! ## `f_400220` (`close`, nr 3) -/

local macro "dl_close_site " pc:num "," bytes:term "," len:num "," idx:num "," depth:num "," step:term "," exactModel:term : term =>
  `(DeadlinesGateSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_400220.fn, Img.place_f_400220⟩, 0, $idx, Img.Fn.f_400220.b0 Img.place_f_400220⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact dl_lifted_pre g,$depth) (by intro s; rfl))

private noncomputable def clRow400220 : DeadlinesGateSite :=
  dl_close_site 0x400220, [0x31, 0xf6], 2, 0, 1,
    (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_effect_step 0x400220 0xf6 (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (xor_r32_r32_effect_exact 0x400220 0xf6 (by decide +kernel)) tsc pf)

private noncomputable def clRow400222 : DeadlinesGateSite :=
  dl_close_site 0x400222, [0x31, 0xd2], 2, 1, 3,
    (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_effect_step 0x400222 0xd2 (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (xor_r32_r32_effect_exact 0x400222 0xd2 (by decide +kernel)) tsc pf)

private noncomputable def clRow400224 : DeadlinesGateSite :=
  dl_close_site 0x400224, [0x45, 0x31, 0xd2], 3, 2, 5,
    (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400224 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x400224 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def clRow400227 : DeadlinesGateSite :=
  dl_close_site 0x400227, [0x45, 0x31, 0xc0], 3, 3, 7,
    (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400227 0x45 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x400227 0x45 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def clRow40022a : DeadlinesGateSite :=
  dl_close_site 0x40022a, [0x45, 0x31, 0xc9], 3, 4, 9,
    (fun tsc pf => StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x40022a 0x45 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x40022a 0x45 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def clRow40022d : DeadlinesGateSite :=
  dl_close_site 0x40022d, [0xb8, 0x03, 0x00, 0x00, 0x00], 5, 5, 11,
    (fun tsc pf => StepEffectAt.of_model (mov_r32_imm32_effect_step 0x40022d 0xb8 (by decide +kernel) 0x3) tsc pf),
    (fun tsc pf => StepExactAt.of_model (mov_r32_imm32_effect_exact 0x40022d 0xb8 (by decide +kernel) 0x3) tsc pf)

/-- Preserved registers across `close(fd0)` (`f_400220`). -/
structure ClosePreState (fd0 : Nat) (s : KernelState) : Prop where
  pc : s.RIP ∈ ([0x400220, 0x400222, 0x400224, 0x400227, 0x40022a, 0x40022d, 0x400232] : List (BitVec 64))
  rdi : s.regValue .rdi = BitVec.ofNat 64 fd0
  rax : s.RIP = 0x400232 → s.regValue .rax = 3
  rbx : s.regValue .rbx = 0x44e040
  rsp : s.regValue .rsp = 0x4479c8

theorem ClosePreState.of_quietView {fd0 s u} (qv : PrepQuietView s u) (h : ClosePreState fd0 s) :
    ClosePreState fd0 u := by
  have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
  have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
  exact ⟨hrip ▸ h.pc, (hreg .rdi).trans h.rdi, fun heq => (hreg .rax).trans (h.rax (hrip ▸ heq)),
    (hreg .rbx).trans h.rbx, (hreg .rsp).trans h.rsp⟩

theorem close_prelude_step {h s w i u es fd0} (inv : Invariant installed h s w) (solo : Solo pid1 s)
    (st : ClosePreState fd0 s) (notSys : s.RIP ≠ 0x400232)
    (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ ClosePreState fd0 u ∧ u.external = s.external ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] := by
  have active := selected_of_solo_prep solo
  have m := inv.endpoint.refined.machine
  have hpc := st.pc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · obtain ⟨holds, ext, _, rfl⟩ := clRow400220.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x400222 := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [clRow400220, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [clRow400220, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [clRow400220, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := clRow400222.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x400224 := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [clRow400222, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [clRow400222, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [clRow400222, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := clRow400224.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x400227 := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [clRow400224, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [clRow400224, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [clRow400224, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := clRow400227.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x40022a := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [clRow400227, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [clRow400227, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [clRow400227, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := clRow40022a.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x40022d := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [clRow40022a, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       (fun h => by rw [hrip] at h; cases h),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [clRow40022a, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [clRow40022a, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · obtain ⟨holds, ext, _, rfl⟩ := clRow40022d.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have hrip : u.RIP = 0x400232 := holds.rip
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [hrip]; decide,
       Eq.trans (holds.agrees.agree (.reg 7) (by simp [clRow40022d, DeadlinesGateSite.ofModels]; decide) rfl) st.rdi,
       (fun _ => holds.writes),
       Eq.trans (holds.agrees.agree (.reg 3) (by simp [clRow40022d, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
       Eq.trans (holds.agrees.agree (.reg 4) (by simp [clRow40022d, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp⟩,
      ext, sc, rfl⟩
  · exact (notSys hpc).elim

/-- Pending `close(fd0)` syscall state. -/
structure PendingPipeClose (id0 : PipeId) (fd0 : Nat) (s : KernelState) : Prop where
  call : ∃ c : KernelData.PendingSyscall s.external pid1,
    s.external.pendingSyscall? pid1 = some c ∧
    Engine.syscallNumber c.entry.context = 3 ∧
    (Engine.syscallArguments c.entry.context).arg1 = BitVec.ofNat 64 fd0 ∧
    c.entry.returnPoint.rip = 0x400234 ∧
    c.entry.context.get .rbx = 0x44e040 ∧
    c.entry.context.get .rsp = 0x4479c8
  fd0Lt : fd0 < 8
  wrExist : ∃ wrFile : OpenFile,
    descriptorFile? s pid1 fd0 = some wrFile ∧ wrFile.target = .pipe id0 ∧ wrFile.Writable
  slot : SlotWord s 0x40340e
  only : VM.OnlyTask s pid1
  zombies : VM.NoExternalZombie s.external

theorem PendingPipeClose.of_quietView {id0 fd0 s u} (qv : PrepQuietView s u)
    (h : PendingPipeClose id0 fd0 s) : PendingPipeClose id0 fd0 u := by
  obtain ⟨c, pend, nr, a1, rip, rbx, rsp⟩ := h.call
  obtain ⟨wrFile, wrAt, wrTarget, wrWritable⟩ := h.wrExist
  have uCur : u.external.current = some pid1 := qv.view.current.trans c.selected
  have uTask : u.external.task? pid1 = some c.task := by
    simpa only [KernelData.task?, qv.view.tasks, KernelData.PendingSyscall.task, KernelData.TaskAt.task] using
      (Option.some_get c.present).symm
  obtain ⟨c2, pendU, _, hE⟩ := pendingSyscall_transfer c uCur uTask
  exact ⟨⟨c2, pendU, hE ▸ nr, hE ▸ a1, hE ▸ rip, hE ▸ rbx, hE ▸ rsp⟩,
    h.fd0Lt, ⟨wrFile, qv.descriptorFile_pipe wrAt wrTarget, wrTarget, wrWritable⟩,
    h.slot.of_quietView qv,
    fun tid t ht => h.only tid t (by simpa only [KernelData.task?, qv.view.tasks] using ht),
    h.zombies.of_processes qv.view.processes⟩

theorem close_syscall_step {h s w i u es id0 fd0} (inv : Invariant installed h s w)
    (solo : Solo pid1 s) (st : ClosePreState fd0 s) (atSys : s.RIP = 0x400232)
    (hfdLt : fd0 < 8)
    (hwr : ∃ wrFile : OpenFile, descriptorFile? s pid1 fd0 = some wrFile ∧ wrFile.target = .pipe id0 ∧ wrFile.Writable)
    (sw : SlotWord s 0x40340e)
    (run : Engine.step P s (.run i) = .next u es) :
    PendingPipeClose id0 fd0 u ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] := by
  have text : ∀ x ∈ codeRange 0x400232 [0x0f, 0x05], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x232 2 <;> decide +kernel
  obtain ⟨c, pend, nr, rip, gpr, only, zomb, ft, of, pp, nsm, gb, hfd, sc, rfl⟩ :=
    syscall_enter_prep inv solo atSys (by decide) (by decide) (by decide +kernel) text
      (by decide +kernel) run
  have hnr : Engine.syscallNumber c.entry.context = 3 := by rw [nr, st.rax atSys]; decide
  have ha1 : (Engine.syscallArguments c.entry.context).arg1 = BitVec.ofNat 64 fd0 := by
    change c.entry.context.GPR[7] = _; rw [gpr 7 (by decide) (by decide) (by decide)]; exact st.rdi
  obtain ⟨wrF, wrAt, wrT, wrW⟩ := hwr
  refine ⟨⟨⟨c, pend, hnr, ha1, rip,
      by change c.entry.context.GPR[3] = _; rw [gpr 3 (by decide) (by decide) (by decide)]; exact st.rbx,
      by change c.entry.context.GPR[4] = _; rw [gpr 4 (by decide) (by decide) (by decide)]; exact st.rsp⟩,
    hfdLt, ⟨wrF, hfd fd0 wrF wrAt, wrT, wrW⟩, fun j hj => (gb _).trans (sw j hj), only, zomb⟩, nsm, sc, rfl⟩

/-- Reply step for `close(fd0)` on the input pipe `id0`: returns `0` and sets `inputClosed = true`. -/
theorem pipe_close_reply_step {h s w u w' es answers id0 fd0 keys i q}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (inv' : Invariant installed (h ++ [⟨s, .reply answers, u, es⟩]) u w')
    (hph : (monAt installed h).session.phase = .starting keys i)
    (hq : (monAt installed h).attempts[i]? = some q) (hq0 : q.pipes[0]? = some id0)
    (pend : PendingPipeClose id0 fd0 s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Solo pid1 u ∧ u.RIP = 0x400234 ∧
      u.regValue .rbx = 0x44e040 ∧ u.regValue .rsp = 0x4479c8 ∧ SlotWord u 0x40340e ∧
      stackChange ⟨s, .reply answers, u, es⟩ = .keep ∧ es = [] ∧
      (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session.phase = .starting keys i ∧
      ∃ q', (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).attempts[i]? = some q' ∧
        q'.pipes = q.pipes ∧ q'.setupFailed = q.setupFailed ∧ q'.inputClosed = true := by
  obtain ⟨c, hpend, hnr, ha1, hrip, hrbx, hrsp⟩ := pend.call
  obtain ⟨wrFile, wrAt, wrTarget, wrWritable⟩ := pend.wrExist
  have oldTask : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have curTask : s.external.currentTask? = some c.task := by
    simp [KernelData.currentTask?, c.selected, oldTask]
  have hfdParts : ∃ table entry, s.external.currentFileTable? = some table ∧
      table.descriptors.get? fd0 = some entry ∧
      s.external.openFiles.openFiles.get? entry.openFileId = some wrFile := by
    unfold descriptorFile? at wrAt
    simp only [oldTask, Option.bind_eq_bind, Option.bind_some] at wrAt
    cases htbl : s.external.fileTable? c.task.fileTable with
    | none => rw [htbl] at wrAt; cases wrAt
    | some tbl =>
      rw [htbl] at wrAt; simp only [Option.bind_some] at wrAt
      cases hent : tbl.descriptors.get? fd0 with
      | none => rw [hent] at wrAt; cases wrAt
      | some ent =>
        rw [hent] at wrAt
        exact ⟨tbl, ent, by simp [KernelData.currentFileTable?, curTask, htbl], hent, wrAt⟩
  obtain ⟨table, entry, curTbl, entAt, ofAt⟩ := hfdParts
  have allow := inv.endpoint.pid1Process.seccomp c
  have step' := step
  simp only [Engine.step, c.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, hpend, Engine.replySyscall, allow, hnr] at step'
  cases hexec : Syscalls.execute s.external 3 (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) with
  | error err => rw [hexec] at step'; cases err <;> contradiction
  | ok r =>
    rw [hexec] at step'
    have hcat : Syscalls.catalog.lookup 3 =
        some (Syscalls.Handler.returning fun raw => Files.Close.execute (Files.Close.Arguments.decode raw)) := rfl
    unfold Syscalls.execute at hexec
    rw [hcat] at hexec
    dsimp only [Syscalls.Handler.returning] at hexec
    have hfdNat : ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = fd0 := by
      rw [ha1]; have := pend.fd0Lt; simp [BitVec.toNat_ofNat]; omega
    let ctx0 : Context := { kernel := s.external, answers := answers, events := [], failedGrowths := none, cpu := Engine.cpuInfo P }
    have hcloseRun : ∀ v mid,
        (Files.Close.execute (Files.Close.Arguments.decode (Engine.syscallArguments c.entry.context))).run ctx0 = .ok (v, mid) →
        v = 0 ∧ mid.events = [] ∧
        mid.kernel.current = s.external.current ∧ mid.kernel.tasks = s.external.tasks ∧
        mid.kernel.processes = s.external.processes ∧ mid.kernel.spaces = s.external.spaces ∧
        mid.kernel.backing = s.external.backing ∧ mid.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
        VM.NoKvm mid.kernel := by
      intro v mid hrun
      rw [Files.Close.execute_eq] at hrun
      unfold Files.Close.executeE Files.Close.Arguments.decode at hrun
      have hdc : (descriptorContext? ctx0.kernel table fd0).run ctx0 =
          .ok (some ⟨fd0, entry, wrFile, entAt, ofAt⟩, ctx0) := by
        simpa [Pure.pure, Except.pure] using VM.descriptorContext_run s.external table fd0 entry wrFile ctx0 entAt ofAt
      have curTbl0 : ctx0.kernel.currentFileTable? = some table := curTbl
      have curTask0 : ctx0.kernel.currentTask? = some c.task := curTask
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, getFileTable, getCurrentTask,
        pure_bind, except_bind_ok, curTbl0, curTask0, hfdNat, hdc] at hrun
      split at hrun
      · cases hrun
      · obtain ⟨ch, c1, hch, hrun⟩ := sysM_bind_ok_prep hrun
        have hc1 : c1.kernel = s.external ∧ c1.events = [] := by
          unfold Files.Close.Choice.read at hch
          obtain ⟨a, ca, ha, hch⟩ := sysM_bind_ok_prep hch
          cases a <;> try (cases hch)
          rename_i n
          cases n with
          | zero => cases hch; exact ⟨(readAnswer_ok_prep ha).1, (readAnswer_ok_prep ha).2.1⟩
          | succ _ => cases hch
        cases ch
        unfold Files.Close.effectE at hrun
        simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift] at hrun
        let closed := s.external.modifyFileTable c.task.fileTable (·.erase fd0)
        have hrel : ∀ k' ev', closed.releaseOpenFileCheckedE entry.openFileId = .ok (k', ev') →
            ev' = [] ∧ k'.current = s.external.current ∧ k'.tasks = s.external.tasks ∧
            k'.processes = s.external.processes ∧ k'.spaces = s.external.spaces ∧
            k'.backing = s.external.backing ∧ k'.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
            VM.NoKvm k' := by
          intro k' ev' hr
          have hnoCl : VM.NoKvm closed := ⟨inv.endpoint.noKvm.files, inv.endpoint.noKvm.vms⟩
          have hofCl : closed.openFiles.openFiles.get? entry.openFileId = some wrFile := ofAt
          obtain ⟨-, rfl, rfl⟩ := KernelData.releaseOpenFileCheckedE_ok hr
          rw [KernelData.releaseOpenFile_eq]
          split
          · exact ⟨KernelData.releaseOutputs_self _, rfl, rfl, rfl, rfl, rfl, rfl, hnoCl⟩
          · simp only [hofCl, Option.map_some, wrTarget, OpenTarget.testSocket]
            have rk := VM.releasedFileResources_kept hnoCl entry.openFileId
            have hnsmRel : (VM.releasedFileResources closed entry.openFileId).drivers.nsmRequests = s.external.drivers.nsmRequests := by
              unfold VM.releasedFileResources
              rw [VM.releaseDriver_noKvm hnoCl]
              dsimp only
              repeat' split
              all_goals rfl
            exact ⟨KernelData.releaseOutputs_of_sockets (KernelData.releasedFileResources_sockets _ _),
              rk.current, rk.tasks, rk.processes, rk.spaces, rk.backing, hnsmRel, rk.noKvm⟩
        cases hrc : closed.releaseOpenFileCheckedE entry.openFileId with
        | error e => rw [hrc] at hrun; cases hrun
        | ok pair =>
          obtain ⟨k', ev'⟩ := pair
          rw [hrc] at hrun
          obtain ⟨hev', hc1', ht1', hp1', hs1', hb1', hn1', hno'⟩ := hrel k' ev' hrc
          subst hev'
          simp only [applyEffect, StateT.run_bind, StateT.run_modify, setKernel, StateT.run_pure,
            pure_bind] at hrun
          cases hrun
          exact ⟨rfl, by simp [hc1.2], hc1', ht1', hp1', hs1', hb1', hn1', hno'⟩
    cases hrun : (Files.Close.execute (Files.Close.Arguments.decode (Engine.syscallArguments c.entry.context))).run ctx0 with
    | error e =>
      exact (runOutcome_err (withDriverRelease_err (map_outcome_err hrun)) hexec).elim
    | ok pair =>
      obtain ⟨v, mid⟩ := pair
      obtain ⟨rfl, hev, hcur, htasks, hprocs, hspaces, hback, hnsm, hno⟩ := hcloseRun v mid hrun
      have hcurMid : mid.kernel.current = some pid1 := hcur.trans c.selected
      have htaskMid : mid.kernel.task? pid1 = some c.task := by simpa only [KernelData.task?, htasks] using oldTask
      have hrun2 : (Syscalls.withDriverReleaseOnReturn (Outcome.returns <$>
          Files.Close.execute (Files.Close.Arguments.decode (Engine.syscallArguments c.entry.context)))).run ctx0 =
          .ok (.returns 0, mid) :=
        withDriverRelease_noop_returns (map_outcome_returns hrun) hno.allKvmReferenced
          ⟨c.task, by simp [KernelData.currentTask?, hcurMid, htaskMid]⟩
      have hrEq : r = ⟨.returns 0, mid.kernel, mid.events⟩ := runOutcome_returns hrun2 hexec
      subst r
      dsimp only at step'
      rw [hev] at step'
      obtain ⟨uEq, rfl⟩ := completeSyscall_return_prep inv mi hcurMid htaskMid step'
      have su := returned_solo uEq hcurMid htasks hprocs pend.only pend.zombies
      have urip : u.RIP = 0x400234 := by rw [uEq]; exact (returned_rip ..).trans hrip
      have urbx : u.regValue .rbx = 0x44e040 := by rw [uEq]; exact (returned_reg_eq _ _ _ _ .rbx (by decide)).trans hrbx
      have ursp : u.regValue .rsp = 0x4479c8 := by rw [uEq]; exact (returned_reg_eq _ _ _ _ .rsp (by decide)).trans hrsp
      have uExt : u.external = mid.kernel.setTask pid1 {c.task with phase := .user} := by rw [uEq]; rfl
      have hslotU : SlotWord u 0x40340e := by
        intro j hj
        have oldB := pend.slot j hj
        have uT : u.external.task? pid1 = some {c.task with phase := .user} := by rw [uExt, task?_setTask]; simp
        unfold Control.gateByte at oldB ⊢
        simp only [oldTask, uT, Option.bind_eq_bind, Option.bind_some] at oldB ⊢
        rw [uExt]; simp only [KernelData.setTask, KernelData.space?, hspaces, hback]
        exact oldB
      -- Monitor update for `close(fd0) = 0`
      let e : Edge := ⟨s, .reply answers, u, []⟩
      have hcall : e.call = some ⟨pid1, 3, Engine.syscallArguments c.entry.context, some 0⟩ :=
        edge_call_returned hpend hnr uEq
      have ⟨_, hact, _, hq', _, _, hqt, _⟩ := monAt_starting_invariants inv.endpoint.monitor hph
      cases Option.some.inj (hq'.symm.trans hq)
      have hcf : e.callFile ⟨pid1, 3, Engine.syscallArguments c.entry.context, some 0⟩ = some wrFile := by
        unfold Edge.callFile
        simp only [e, hfdNat]
        exact wrAt
      have hpeer : installed.vsock.peer s wrFile = none := by
        simp [installed, vsockAPI, KernelData.socketForTarget?, wrTarget]
      have hnsmEq : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [uExt]; exact hnsm
      have hnsmObs : installed.nsm.observe e = ([], []) := by
        simp [installed, nsmAPI, e, hnsmEq, guard, bind, Option.bind, failure, Alternative.failure]
      let a := monAt installed h
      have hactA : a.active = some i := hact
      have hqA : a.attempts[i]? = some q := hq
      have hphA : a.session.phase = .starting keys i := hph
      have hstep : observe installed a e = (obsFn% requestStep) a q e
          ⟨pid1, 3, Engine.syscallArguments c.entry.context, some 0⟩ 0 := by
        unfold observe
        simp only [Id.run, pure, bind, e, List.filterMap_nil, List.forIn_nil, hnsmObs, List.isEmpty_nil,
          Bool.not_true, Bool.false_eq_true, ite_false, hcall, bne_self_eq_false,
          hactA, hqA, Option.bind_some, Option.isNone_some, Bool.and_false, hcf, wrTarget, hpeer, hphA,
          show ((none : Option (Nat × Nat)) == some (3, 5000)) = false by decide,
          show (3 == 62) = false by decide, show (3 == 1) = false by decide,
          show (3 == 34) = false by decide, show (3 == 2) = false by decide,
          show (3 == 318) = false by decide, Bool.false_and]
      have hvalid' : (monAt installed (h ++ [e])).valid = true := inv'.endpoint.monitor
      have hvReq : ((obsFn% requestStep) a q e ⟨pid1, 3, Engine.syscallArguments c.entry.context, some 0⟩ 0).valid = true := by
        unfold monAt monitor at hvalid'; rw [List.foldl_append] at hvalid'
        change ({observe installed a e with pos := a.pos + 1}).valid = true at hvalid'
        rw [hstep] at hvalid'; exact hvalid'
      have hmNext : monAt installed (h ++ [e]) = {(obsFn% requestStep) a q e
          ⟨pid1, 3, Engine.syscallArguments c.entry.context, some 0⟩ 0 with pos := a.pos + 1} := by
        unfold monAt monitor; rw [List.foldl_append]
        change {observe installed a e with pos := a.pos + 1} = _
        rw [hstep]
      revert hvReq hmNext
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.requestStep))))
      intro hvReq hmNext
      simp only [Id.run, pure, show ((0 : Int) < 0) = false by decide,
        show (3 == 3) = true by decide, show (3 == 1) = false by decide,
        Bool.false_and, Bool.or_false, Bool.false_eq_true,
        hqt, Option.isNone_none, ↓reduceIte, hcf, wrTarget, hq0, beq_self_eq_true,
        decide_eq_true wrWritable, Bool.and_self] at hvReq hmNext
      by_cases hbad : (q.inputClosed || !s.external.pipeHasWriter id0 || u.external.pipeHasWriter id0) = true
      · rw [ite_eq_left hbad] at hvReq; cases hvReq
      · rw [ite_eq_right hbad] at hmNext
        refine ⟨su, urip, urbx, ursp, hslotU,
          stackChange_of_nonrun (fun _ h => by cases h), rfl,
          by rw [hmNext]; exact (modifyAttempt_phase a _).trans hph,
          {q with inputClosed := true},
          by rw [hmNext]; exact modifyAttempt_attempts_active a hact hq _,
          rfl, rfl, rfl⟩

end ProvableZdr.Gate.Proof.Launch
