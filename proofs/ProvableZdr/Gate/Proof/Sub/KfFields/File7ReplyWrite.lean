import ProvableZdr.Gate.Proof.Sub.KfFields.File7ReplyAssembly

/-! # `InodeAt` after a `write`/`writev` reply on an inode-7 description

`inodeAt_write_file7`: a write (1) or writev (20) reply on a description of inode 7, by any task,
keeps inode 7's contents row, page layout and zero bytes past EOF. The walk carries the file
property `InodeP` (`holdsAt InodeP k` is `InodeAt k`) through the handler: privilege removal keeps
it, the transfer's `writeFile 7` re-establishes it (`write_page_contents`, the layout/EOF part of
`model_write_page_contents`), stack growth only adds zeroed pages above `nextPage`, and the driver
sweep and completion keep the file system and backing. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.File7Reply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof LinuxUser.Syscalls LinuxUser.Syscalls.Files
open ProvableZdr.Gate.Proof.Files.WriteActions (FileProperty holdsAt Keeps KernelKeeps Returns KernelReturns)

/-- `InodeAt` as a file property. -/
abbrev InodeP : FileProperty := fun fs b =>
  Cleanup.InodeContents fs ∧
    ∀ size pages, fs.contents.get? 7 = some (.known size pages) →
      VM.FilePageLayout b pages ∧ ∀ q, size ≤ q → FileContents.byte pages b q = 0

/-! ## Kernel edits -/

theorem inodeAt_strip {k : KernelData} (old : InodeAt k) (file cred) :
    InodeAt (k.removeFilePrivileges file cred) := by
  refine ⟨?_, old.2⟩
  intro md found
  change ((k.fileSystem.metadata.modify file _).get? 7) = some md at found
  change (k.fileSystem.contents.get? 7).isSome = true
  rw [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify] at found
  split at found
  · cases eq : k.fileSystem.metadata[7]? with
    | none => simp_all
    | some m => exact old.1 m eq
  · exact old.1 md found

/-- Layout and EOF zeros after a nonempty write to inode 7, from the layout and EOF zeros before. -/
theorem write_page_contents {k : KernelData} {size ps} (layout : VM.FilePageLayout k.backing ps)
    (canonical : ∀ q, size ≤ q → FileContents.byte ps k.backing q = 0)
    (present : k.fileSystem.contents.get? 7 = some (.known size ps)) (pos : Nat)
    (bytes : List UInt8) (nonempty : bytes ≠ []) :
    PageContents (k.writeFile 7 pos bytes) (max size (pos + bytes.length)) := by
  have stored := (privconst% LinuxUserProofs.VM.FileWritePages LinuxUserProofs.VM.storeFileBytes_spec)
    pos bytes 0 k.backing ps layout
  unfold KernelData.writeFile
  simp only [List.isEmpty_iff, nonempty, ↓reduceIte, present]
  apply (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.File7ReplyCases
    ProvableZdr.Gate.Proof.Sub.KfFields.File7Reply.sync_page_contents)
  generalize eq : List.foldl _ _ bytes.zipIdx = pair
  obtain ⟨b, next⟩ := pair
  change bytes.zipIdx.foldl (fun st bv => (privconst% LinuxUserProofs.VM.FileWritePages
    LinuxUserProofs.VM.storeFileByte) st.1 st.2 (pos + bv.2) bv.1) (k.backing,ps) = (b,next) at eq
  rw [eq] at stored
  obtain ⟨ext, writes⟩ := stored
  refine ⟨next,by simp [FileSystem.setContents],ext.layout,?_⟩
  intro q past
  rw [writes, VM.fileWriteByteAt_outside _ _ _ _ (.inr (by omega))]
  exact canonical q (by omega)

theorem inodeAt_writeFile {k : KernelData} (old : InodeAt k) {file} (model : file = 7) (pos bytes) :
    InodeAt (k.writeFile file pos bytes) := by
  subst model
  by_cases empty : bytes = []
  · subst empty
    have same : k.writeFile 7 pos [] = k := by unfold KernelData.writeFile; simp
    rw [same]; exact old
  cases hc : k.fileSystem.contents.get? 7 with
  | none =>
    have same : k.writeFile 7 pos bytes = k := by
      rw [Std.TreeMap.get?_eq_getElem?] at hc
      unfold KernelData.writeFile; simp [hc]
    rw [same]; exact old
  | some c =>
    cases c with
    | known size ps =>
      obtain ⟨layout, canonical⟩ := old.2 size ps hc
      obtain ⟨ps', present, layout', zero⟩ := write_page_contents layout canonical hc pos bytes empty
      refine ⟨fun _ _ => by rw [present]; rfl, fun size' pages' found => ?_⟩
      rw [present] at found
      cases found
      exact ⟨layout', zero⟩
    | unknown sz =>
      have row : (k.writeFile 7 pos bytes).fileSystem.contents.get? 7 =
          some (.unknown (sz.map (max · (pos + bytes.length)))) := by
        rw [Std.TreeMap.get?_eq_getElem?] at hc
        unfold KernelData.writeFile
        simp [hc, empty, FileSystem.setContents, Std.TreeMap.get?_eq_getElem?]
      refine ⟨fun _ _ => by rw [row]; rfl, fun size' pages' found => ?_⟩
      rw [row] at found
      cases found

/-- Fresh zeroed pages at `nextPage` keep the inode part. -/
theorem inodeAt_fresh {k u : KernelData} (old : InodeAt k) (n : Nat) (fs : u.fileSystem = k.fileSystem)
    (backing : u.backing = ({k.backing with nextPage := k.backing.nextPage + n} : BackingStore).clearPages
      k.backing.nextPage n) : InodeAt u := by
  refine ⟨fs ▸ old.1, ?_⟩
  intro size pages found
  rw [fs] at found
  obtain ⟨layout, zero⟩ := old.2 size pages found
  have keep : ∀ {i p : Nat}, pages[i]? = some p → ∀ off, off < BackingStore.pageSize →
      u.backing.read p off = k.backing.read p off := by
    intro i p cell off lt
    rw [backing, VM.read_clearPages_outside _ _ _ _ _ lt (fun h => Nat.not_le_of_gt (layout.allocated cell) h.1)]
    rfl
  refine ⟨⟨fun cell => ?_, layout.unique⟩, ?_⟩
  · rw [backing]
    exact Nat.lt_of_lt_of_le (layout.allocated cell) (Nat.le_add_right _ _)
  · intro q past
    cases cell : pages[q / BackingStore.pageSize]? with
    | none => exact VM.fileByte_of_hole _ cell
    | some p =>
      rw [VM.fileByte_of_page _ cell, keep cell _ (Nat.mod_lt _ (by decide)), ← VM.fileByte_of_page _ cell]
      exact zero q past

theorem inodeAt_grow {k : KernelData} (old : InodeAt k) (id start count perm kind) :
    InodeAt (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow
  split
  · exact old
  · exact inodeAt_fresh old count rfl rfl

/-! ## The target descriptor -/

/-- Every description at `fd` of the current task names inode 7. -/
def Aim (k : KernelData) (fd : Nat) : Prop :=
  ∀ table, k.currentFileTable? = some table → ∀ entry, table.descriptors.get? fd = some entry →
    ∀ f, k.openFiles.openFiles.get? entry.openFileId = some f → f.target = .file 7

theorem aim_grow {k : KernelData} {fd} (aim : Aim k fd) (id start count perm kind) :
    Aim (StackGrowth.grow k id start count perm kind) fd := by
  unfold StackGrowth.grow
  split <;> exact aim

theorem aim_descriptor {k : KernelData} {fd table} (aim : Aim k fd)
    (found : k.currentFileTable? = some table) (d : DescriptorContext k table) (at_ : d.descriptor = fd) :
    d.openFile.target = .file 7 :=
  aim table found d.entry (at_ ▸ d.descriptorPresent) d.openFile d.openFilePresent

theorem model_of {k : KernelData} {table} {d : DescriptorContext k table} {file : FileContext k table}
    (target : d.openFile.target = .file 7) (found : fileContext? k d = some file) : file.file = 7 :=
  OpenTarget.file.inj (file.targetIsFile.symm.trans
    ((congrArg DescriptorContext.openFile (Files.context_description found)) ▸ target))

/-! ## `write` -/

theorem write_effect {k : KernelData} {table} (old : InodeAt k) (ctx : Write.FileTarget.Context k table)
    (model : ctx.toFileContext.file = 7) (choice : Write.FileTarget.Choice k ctx) :
    InodeAt (Write.effect k (.file ctx) choice).kernel := by
  unfold Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact old
    | exact inodeAt_strip old _ _
    | exact inodeAt_strip (inodeAt_writeFile old model _ _) _ _
    | split

private theorem write_body {args : Write.Arguments} {ctx next : Context} {out}
    (aim : Aim ctx.kernel args.descriptor.toNat)
    (old : InodeAt ctx.kernel) (ran : (Write.execute args).run ctx = .ok (out,next)) :
    InodeAt next.kernel := by
  obtain ⟨_, _, post⟩ := Files.WriteActions.descriptor_result (pre := InodeP) (post := fun _ => InodeP)
    args (fun _ _ kept => kept) (fun table found d fd => by
      have target := aim_descriptor aim found d fd
      refine ⟨⟨7, target⟩, fun space => ?_⟩
      exact Files.WriteActions.file_result d space _ _ (fun _ _ kept => kept)
        (fun _ _ cred => inodeAt_strip old _ cred)
        (fun file found _ choice => write_effect old file (model_of target found) choice)) old ran
  exact post

/-! ## `writev` -/

private theorem unchanged {α} {op : SysM α} (frame : Walk.Reads op) : Keeps InodeP op :=
  fun h exec => frame exec ▸ h

private theorem mapped {α β} (f : α → β) {op : SysM α} (body : Keeps InodeP op) : Keeps InodeP (f <$> op) := by
  intro c l v h ran
  rw [StateT.run_map] at ran
  cases act : op.run c with
  | error err => rw [act] at ran; contradiction
  | ok pair => obtain ⟨x,mid⟩ := pair; rw [act] at ran; cases ran; exact body h act

local macro "inode_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem iovec_access (a : AddressSpace.Access) (buf : List Iovec) (n : Nat) :
    Keeps InodeP (checkIovecsAccess a buf n) := by
  induction buf generalizing n with
  | nil => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
  | cons b bs ih =>
    cases n with
    | zero => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply KernelKeeps.access | with_reducible apply ih | inode_walk

private abbrev signal : Keeps InodeP SendSignal.sendFileSizeSignal :=
  Files.WriteActions.KernelKeeps.file_size_signal

local macro "inode_regular" : tactic => `(tactic| first
  | with_reducible apply KernelKeeps.access
  | with_reducible apply KernelKeeps.holds
  | with_reducible apply KernelKeeps.before_seal
  | with_reducible apply KernelKeeps.size_refusal_with signal
  | with_reducible apply KernelKeeps.limit
  | with_reducible apply Files.WriteActions.device
  | with_reducible apply Files.WriteActions.unsealed
  | with_reducible apply iovec_access
  | with_reducible apply unchanged (Walk.Reads.importIovecs ..)
  | with_reducible apply mapped
  | inode_walk)

private theorem refusal {k : KernelData} (old : InodeAt k) (call md cred file opened lim seals size pos n follows)
    (check : Nat → SysM Unit) (reads : ∀ i, Keeps InodeP (check i)) :
    Keeps InodeP (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact inodeAt_strip old _ _)
    | with_reducible apply reads
    | inode_regular

private theorem writevChoice {k : KernelData} {table : FileTable} (c : Writev.FileTarget.Context k table) :
    Keeps InodeP (Writev.Choice.read k (.file c)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show KernelKeeps (holdsAt InodeP) (α := Writev.FileTarget.Choice k c) _
  unfold WriteError.read
  repeat' inode_regular

theorem writev_effect {k : KernelData} {table} (old : InodeAt k) (ctx : Writev.FileTarget.Context k table)
    (model : ctx.toFileContext.file = 7) (choice : Writev.FileTarget.Choice k ctx) :
    InodeAt (Writev.effect k (.file ctx) choice).kernel := by
  unfold Writev.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact old
    | exact inodeAt_strip old _ _
    | exact inodeAt_strip (inodeAt_writeFile old model _ _) _ _
    | split

private theorem writev_file {k : KernelData} {table : FileTable} (old : InodeAt k) (d : DescriptorContext k table)
    (target : d.openFile.target = .file 7)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) : Keeps InodeP (Writev.executeFile d space addr n) := by
  unfold Writev.executeFile requireUnsealedWrite WriteIovecKnownContext.refusal?
  repeat' first
    | (apply KernelKeeps.effect; apply writev_effect old; exact model_of target ‹_›)
    | (with_reducible apply refusal old; intro n; exact iovec_access ..)
    | with_reducible apply writevChoice
    -- lean-x86: the `O_DIRECT` gap and the immutable-file refusal come first.
    | (unfold gapOnDirectTransfer)
    | (unfold immutableRefusal?)
    | (unfold WriteError.read)
    | with_reducible exact KernelKeeps.peek
    | inode_regular

private theorem support {k table base} (d : DescriptorContext k table) (field) :
    KernelKeeps base (transferSupport "writev" d field) := by
  unfold transferSupport
  repeat' first | with_reducible apply KernelKeeps.stop | with_reducible apply KernelKeeps.ret | split

private theorem checkedVector {k table base} (d : DescriptorContext k table) :
    KernelKeeps base (checkWriteVector "writev" d) := by
  unfold checkWriteVector
  repeat' first
    | with_reducible apply support
    | with_reducible apply KernelKeeps.ret
    | with_reducible apply KernelKeeps.branch
    | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
    | split

private theorem writev_dispatch {k : KernelData} {table : FileTable} (old : InodeAt k)
    (d : DescriptorContext k table) (target : d.openFile.target = .file 7)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) (access : WriteAccess d) :
    Keeps InodeP (FileOperations.writev d space vector count access) := by
  unfold FileOperations.writev
  split
  · exact mapped _ (writev_file old d target space vector count)
  all_goals simp_all

private theorem writev_body {args : Writev.Arguments} {ctx next : Context} {out}
    (aim : Aim ctx.kernel args.descriptor.toNat)
    (old : InodeAt ctx.kernel) (ran : (Writev.execute args).run ctx = .ok (out,next)) :
    InodeAt next.kernel := by
  unfold Writev.execute getFileTable getAddressSpace at ran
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
      · simp only [StateT.run_pure,pure_bind] at ran; cases ran; exact old
      · rename_i entry desc
        split at ran
        · simp only [StateT.run_pure,pure_bind] at ran; cases ran; exact old
        · rename_i f opened
          let d : DescriptorContext ctx.kernel table := ⟨_,entry,f,desc,opened⟩
          have target := aim_descriptor aim tab d rfl
          simp only [StateT.run_pure,pure_bind] at ran
          refine (KernelKeeps.seq (checkedVector d) (fun result => ?_)) old ran
          cases result with
          | error => exact KernelKeeps.ret _
          | ok valid =>
            dsimp only
            exact KernelKeeps.seq (KernelKeeps.ret _) fun access =>
              writev_dispatch old d target space _ _ access

/-! ## Stack growth and dispatch -/

private theorem retry {body : SysM Outcome} {fd : Nat}
    (one : ∀ {ctx next : Context} {out}, Aim ctx.kernel fd → InodeAt ctx.kernel →
      body.run ctx = .ok (out,next) → InodeAt next.kernel)
    {ctx last : Context} {out} (aim : Aim ctx.kernel fd) (old : InodeAt ctx.kernel)
    (ran : (growingStacks body).run ctx = .ok (out,last)) : InodeAt last.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran
  generalize answersEq : ctx.answers = answers at ran
  rw [stateEq] at aim old
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ (inodeAt_grow old _ _ _ _ _) (aim_grow aim _ _ _ _ _) _ ran
      · contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact one (next := mid) aim old ok
    · contradiction

private theorem cleanup_driver (space) : Keeps InodeP (Driver.releaseUnheld space) := by
  intro ctx last v prior ran
  cases v
  obtain ⟨_, fs, backing⟩ := Files.driver_frame ran
  show InodeP last.kernel.fileSystem last.kernel.backing
  rw [fs, backing]
  exact prior

open ProvableZdr.Gate.Proof.Files.WriteActions in
private theorem returned (out : Outcome) :
    Keeps InodeP (do
      if out matches .returns _ then Driver.releaseUnheld (← getCurrentTask).space
      return out) := by
  cases out <;> dsimp only <;> repeat' first
      | with_reducible apply branch
      | with_reducible exact task
      | with_reducible apply cleanup_driver
      | with_reducible apply ret
      | with_reducible refine seq ?_ (fun _ => ?_)

private theorem dispatch {k : KernelData} {nr : BitVec 64} {raw answers cpu result} {fd : Nat}
    {body : RawArguments → SysM Outcome}
    (which : catalog.lookup nr = some (fun raw => growingStacks (body raw)))
    (one : ∀ {ctx next : Context} {out}, Aim ctx.kernel fd → InodeAt ctx.kernel →
      (body raw).run ctx = .ok (out,next) → InodeAt next.kernel)
    (aim : Aim k fd) (old : InodeAt k) (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    InodeAt result.kernel := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair done_
  obtain ⟨out,last⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at done_
  obtain ⟨out,mid,actual,finished⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Files.OpenExecution ProvableZdr.Gate.Proof.Files.bind_ok) done_
  exact returned out (retry one aim old actual) finished

theorem handler_inodeAt {k : KernelData} {nr : BitVec 64} {raw answers cpu result}
    (rows : nr.toNat ∈ [1, 20]) (aim : Aim k (raw.arg1.setWidth 32).toNat) (old : InodeAt k)
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) : InodeAt result.kernel := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at rows
  rcases rows with one | twenty
  · rw [show nr = 1 from BitVec.eq_of_toNat_eq one] at ran
    exact dispatch (body := fun raw => Write.execute (Write.Arguments.decode raw)) rfl
      (fun aim old ok => write_body aim old ok) aim old ran
  · rw [show nr = 20 from BitVec.eq_of_toNat_eq twenty] at ran
    exact dispatch (body := fun raw => Writev.execute (Writev.Arguments.decode raw)) rfl
      (fun aim old ok => writev_body aim old ok) aim old ran

/-! ## The reply -/

theorem aim_of_descriptor {s : KernelState} {tid fd} (current : s.external.current = some tid)
    (target : ∃ f, descriptorFile? s tid fd = some f ∧ f.target = .file 7) : Aim s.external fd := by
  obtain ⟨f, found, file⟩ := target
  intro table tab entry desc g opened
  unfold descriptorFile? at found
  simp only [KernelData.currentFileTable?, KernelData.currentTask?, current, Option.bind_some] at tab
  cases task : s.external.task? tid with
  | none => rw [task] at tab; cases tab
  | some t =>
    rw [task] at tab
    simp only [Option.bind_some] at tab
    simp only [task, tab, desc, opened, bind, Option.bind] at found
    cases found
    exact file

theorem inodeAt_write_file7 {h s u es answers tid}
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (nr : (Engine.syscallNumber call.entry.context).toNat ∈ [1, 20])
    (target : ∃ f, descriptorFile? s tid ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some f ∧
      f.target = .file 7)
    (step : Engine.step P s (.reply answers) = .next u es) : InodeAt u.external := by
  have mi := src.machine
  have old : InodeAt s.external := by
    refine ⟨mi.file7.metadataContents, fun size pages found => ?_⟩
    have vm := mi.file7.vm size pages found
    exact ⟨vm.layout, vm.canonical⟩
  obtain ⟨current, row, phase⟩ := pendingSyscall_lookup call
  rcases reply_cases mi.seccomp step with ⟨none_, _⟩ | ⟨t, cur, cases⟩
  · rw [current] at none_; cases none_
  rw [current] at cur
  cases Option.some.inj cur
  rcases cases with ⟨call', r, pending', ran, done_⟩ | ⟨task, work, r, found, phase', _, _⟩ |
      ⟨task, r, found, phase', _, _⟩ | ⟨task, ctx, addr, r, found, phase', _, _⟩
  · rw [pending] at pending'
    cases Option.some.inj pending'
    have handler := handler_inodeAt nr (aim_of_descriptor current target) old ran
    have store := KernelFrame.handler_storage_all mi call pending ran done_
    have fs : u.external.fileSystem = r.kernel.fileSystem := by
      have eq := congrArg KernelData.fileSystem store.fields
      exact eq
    show InodeP u.external.fileSystem u.external.backing
    rw [fs, store.backing]
    exact handler
  all_goals
    rw [row] at found
    cases Option.some.inj found
    rw [phase] at phase'
    cases phase'

end ProvableZdr.Gate.Proof.Sub.KfFields.File7Reply
