import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeSend

/-! # The targets of `write` and `writev` and the pipe bytes

Every target but a pipe's write end keeps the pipe bytes (`PipeKept`). On a pipe's write end,
`Pipe.write` and `Pipe.vector … true` add bytes only to that pipe, and a one-byte `write` that
adds a byte returns 1 (`WritePost`). -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-- A driver's write method: only the null device has one, and it only computes. -/
theorem pk_driverWrite (d : DriverFile) (m : TransferRequest → SysM (BitVec 64))
    (h : d.write? = some m) (req : TransferRequest) : Walk.Act PipeKept (m req) := by
  cases d <;> simp only [DriverFile.write?, reduceCtorEq, Option.some.injEq] at h
  subst h
  exact Walk.Act.of_from (R := PipeKept) fun _ => Walk.From.ret _

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head_fvar; exact Walk.From.of_act (pk_driverWrite _ _ ‹_› _)))

theorem pk_requireHolds (r : Recorded Bool) (f : MissingFact) : Walk.Act PipeKept (r.requireHolds f) :=
  Walk.Act.of_from fun _ => by unfold Recorded.requireHolds; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "requireHolds"; with_reducible exact Walk.From.of_act (pk_requireHolds _ _)))

theorem pk_writevChoiceRead {table : FileTable} (kernel : KernelData)
    (c : Files.Writev.FileTarget.Context kernel table) (r) :
    Walk.Act PipeKept (Files.Writev.FileTarget.Choice.read kernel c r) :=
  Walk.Act.of_from fun _ => by unfold Files.Writev.FileTarget.Choice.read; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Writev.FileTarget.Choice.read"; with_reducible exact Walk.From.of_act (pk_writevChoiceRead _ _ _)))

/-- The reply of a `writev` on a file or a tty. Its type `Choice kernel context` is not reducibly
the file or tty choice, so the walk's reducible steps do not apply to it. -/
theorem pk_writevChoiceReadAll {table : FileTable} (kernel : KernelData)
    (c : Files.Writev.Context kernel table) : Walk.Act PipeKept (Files.Writev.Choice.read kernel c) := by
  cases c with
  | file ctx => exact pk_writevChoiceRead kernel ctx _
  | tty ctx =>
    show Walk.Act PipeKept (Files.TtyWriteChoice.read (ctx.openFile.hasFlag Files.OpenFlags.O_NONBLOCK)
        ctx.iovecs.request ctx.bound)
    exact Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Writev.Choice.read"; exact Walk.From.of_act (pk_writevChoiceReadAll _ _)))

theorem pk_eventfdWrite (a b c d e) : Walk.Act PipeKept (Eventfd.write a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Eventfd.write; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Eventfd.write"; with_reducible exact Walk.From.of_act (pk_eventfdWrite _ _ _ _ _)))

/-! ### File writes keep the pipes -/

theorem writeFile_pipes (k : KernelData) (file : FileId) (position : Nat) (bytes : List UInt8) :
    (k.writeFile file position bytes).pipes = k.pipes := by
  unfold KernelData.writeFile
  split
  · rfl
  · split
    · split
      exact syncFile_pipes _ _
    · rfl
    · rfl

/-- Every `write` effect (a file's or a tty's) keeps the pipes. -/
theorem writeEffect_pipes {table : FileTable} (kernel : KernelData) (ctx : Files.Write.Context kernel table)
    (choice : Files.Write.Choice kernel ctx) :
    (Files.Write.effect kernel ctx choice).kernel.pipes = kernel.pipes := by
  cases ctx with
  | file c =>
    unfold Files.Write.effect
    try dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| delta $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
    split
    · (try dsimp only); split <;> rfl
    · try dsimp only
      split
      · rfl
      · exact writeFile_pipes _ _ _ _
    · try dsimp only
      split
      · exact writeFile_pipes _ _ _ _
      · exact writeFile_pipes _ _ _ _
  | tty c =>
    unfold Files.Write.effect
    try dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| delta $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.TtyTarget.effect))))
    split <;> (try dsimp only) <;> (try split) <;> rfl

/-- Every `writev` effect (a file's or a tty's) keeps the pipes. -/
theorem writevEffect_pipes {table : FileTable} (kernel : KernelData) (ctx : Files.Writev.Context kernel table)
    (choice : Files.Writev.Choice kernel ctx) :
    (Files.Writev.effect kernel ctx choice).kernel.pipes = kernel.pipes := by
  cases ctx with
  | file c =>
    unfold Files.Writev.effect
    try dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
    split
    · (try dsimp only); split <;> rfl
    · try dsimp only
      split
      · rfl
      · exact writeFile_pipes _ _ _ _
    · try dsimp only
      split
      · exact writeFile_pipes _ _ _ _
      · exact writeFile_pipes _ _ _ _
  | tty c =>
    unfold Files.Writev.effect
    try dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.TtyTarget.effect))))
    split <;> (try dsimp only) <;> (try split) <;> rfl


/-! ### The write path's refusals, reply and effects (lean-x86)

Walked inline in `pk_writeFile` and `pk_writevFile` these time out at `whnf`, so each is its own
walk. An effect is applied to the descriptor's `kernel`, which the walk's origin keeps (`hk`). -/

theorem removeFilePrivileges_pipes (k : KernelData) (file cred) :
    (k.removeFilePrivileges file cred).pipes = k.pipes := rfl

theorem pk_writeErrorRead (e) : Walk.Act PipeKept (Files.WriteError.read e) :=
  Walk.Act.of_from fun _ => by unfold Files.WriteError.read; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "WriteError.read"; with_reducible exact Walk.From.of_act (pk_writeErrorRead _)))

theorem pk_immutableRefusal (call md) :
    Walk.Act PipeKept (Files.immutableRefusal? call md) :=
  Walk.Act.of_from fun _ => by unfold Files.immutableRefusal?; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "immutableRefusal?"; with_reducible exact Walk.From.of_act (pk_immutableRefusal _ _)))

theorem pk_limitRefusal (md o l p r) :
    Walk.Act PipeKept (Files.limitRefusal? md o l p r) :=
  Walk.Act.of_from fun _ => by unfold Files.limitRefusal?; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "limitRefusal?"; with_reducible exact Walk.From.of_act (pk_limitRefusal _ _ _ _ _)))

theorem pk_requireUnsealedWrite (call seals) :
    Walk.Act PipeKept (Files.requireUnsealedWrite call seals) :=
  Walk.Act.of_from fun _ => by unfold Files.requireUnsealedWrite; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "requireUnsealedWrite"; with_reducible exact Walk.From.of_act (pk_requireUnsealedWrite _ _)))

set_option maxHeartbeats 20000000 in
theorem pk_writeTransferChoice (call pos kernel ctx md reg) :
    Walk.Act PipeKept (Files.writeTransferChoice call pos kernel ctx md reg) :=
  Walk.Act.of_from fun _ => by unfold Files.writeTransferChoice; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "writeTransferChoice"; with_reducible exact Walk.From.of_act (pk_writeTransferChoice _ _ _ _ _ _)))

theorem pk_applyReturning {k kernel : KernelData} (v file cred)
    (hk : PipeKept k kernel) :
    Walk.From PipeKept k (applyEffect (Syscalls.Effect.returning v (kernel.removeFilePrivileges file cred))) := by
  unfold applyEffect
  refine Walk.From.seq (Walk.From.setKernel ?_) (fun _ => Walk.From.ret _)
  exact hk.trans (PipeKept.same (removeFilePrivileges_pipes kernel file cred))

theorem pk_applyWrite {table : FileTable} {k kernel : KernelData} (ctx : Files.Write.Context kernel table)
    (choice : Files.Write.Choice kernel ctx) (hk : PipeKept k kernel) :
    Walk.From PipeKept k (applyEffect (Files.Write.effect kernel ctx choice)) := by
  unfold applyEffect
  exact Walk.From.seq (Walk.From.setKernel (hk.trans (PipeKept.same (writeEffect_pipes _ _ _))))
    (fun _ => Walk.From.ret _)

theorem pk_applyWritev {table : FileTable} {k kernel : KernelData} (ctx : Files.Writev.Context kernel table)
    (choice : Files.Writev.Choice kernel ctx) (hk : PipeKept k kernel) :
    Walk.From PipeKept k (applyEffect (Files.Writev.effect kernel ctx choice)) := by
  unfold applyEffect
  exact Walk.From.seq (Walk.From.setKernel (hk.trans (PipeKept.same (writevEffect_pipes _ _ _))))
    (fun _ => Walk.From.ret _)

open Lean Elab Tactic Meta in
/-- Fails unless the walk goal is `applyEffect e` with `e` headed by a constant whose name ends in
the given suffix. The choice a write reads (`writeTransferChoice`) has the effect's `Choice` type
only up to unfolding, so the effect leaves below are applied at default transparency, and only
after this check. -/
elab "effect_head" p:str : tactic => do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.getAppFn.isConstOf ``Walk.From do throwError "effect_head: not a walk goal"
  let op := ty.appArg!.consumeMData
  unless op.getAppFn.isConstOf ``LinuxUser.Syscalls.applyEffect do throwError "effect_head: not applyEffect"
  let e := op.appArg!.consumeMData
  let some n := e.getAppFn.constName? | throwError "effect_head: no constant head"
  unless n.toString.endsWith ("." ++ p.getString) do throwError "effect_head: {n}"

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (effect_head "Write.effect"; exact pk_applyWrite _ _ (by assumption)))
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (effect_head "Writev.effect"; exact pk_applyWritev _ _ (by assumption)))
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (effect_head "Effect.returning"; exact pk_applyReturning _ _ _ (by assumption)))

set_option maxHeartbeats 20000000 in
theorem pk_writeRefusal {kernel : KernelData} {ctx : Files.WriteTransferContext}
    (known : Files.WriteKnownContext kernel ctx) (call md cred)
    (k : KernelData) (hk : PipeKept k kernel) : Walk.From PipeKept k (known.refusal? call md cred) := by
  unfold Files.WriteKnownContext.refusal? Files.writeRefusal?; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "WriteKnownContext.refusal?"; exact pk_writeRefusal _ _ _ _ _ (by assumption)))

set_option maxHeartbeats 20000000 in
theorem pk_writevRefusal {kernel : KernelData} {ctx : Files.WriteIovecTransferContext}
    (known : Files.WriteIovecKnownContext kernel ctx) (md cred)
    (k : KernelData) (hk : PipeKept k kernel) : Walk.From PipeKept k (known.refusal? md cred) := by
  unfold Files.WriteIovecKnownContext.refusal? Files.writeRefusal?; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "WriteIovecKnownContext.refusal?"; exact pk_writevRefusal _ _ _ _ (by assumption)))

set_option maxHeartbeats 20000000 in
theorem pk_writeFile {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space b c) (k : KernelData) (hk : PipeKept k kernel) :
    Walk.From PipeKept k (Files.Write.executeFile d space b c) := by
  unfold Files.Write.executeFile; repeat' hwalk
  all_goals (refine Walk.From.setKernel ?_; exact PipeKept.trans hk (PipeKept.same (writeEffect_pipes _ _ _)))

theorem pk_writeTty {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (id target access space b c) (k : KernelData) (hk : PipeKept k kernel) :
    Walk.From PipeKept k (Files.Write.executeTty d id target access space b c) := by
  unfold Files.Write.executeTty; repeat' hwalk

theorem pk_writevFile {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space v c) (k : KernelData) (hk : PipeKept k kernel) :
    Walk.From PipeKept k (Files.Writev.executeFile d space v c) := by
  unfold Files.Writev.executeFile; repeat' hwalk
  all_goals (refine Walk.From.setKernel ?_; exact PipeKept.trans hk (PipeKept.same (writevEffect_pipes _ _ _)))

theorem pk_writevTty {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (id target access space v c) (k : KernelData) (hk : PipeKept k kernel) :
    Walk.From PipeKept k (Files.Writev.executeTty d id target access space v c) := by
  unfold Files.Writev.executeTty; repeat' hwalk

/-! ## The pipe's write end -/

/-- The pipe a description writes to, if it is a pipe's end. -/
def writePipe? (f : OpenFile) : Option PipeId :=
  match f.target with
  | .pipe id => some id
  | _ => none

theorem writePipe?_eq {f : OpenFile} {id : PipeId} (h : writePipe? f = some id) : f.target = .pipe id := by
  unfold writePipe? at h
  split at h
  · cases h; assumption
  · cases h

/-- A byte new to pipe `id` after the run is in pipe `o`, and a one-byte request (`count`) that
adds it returns 1. -/
def WritePost (o : Option PipeId) (count : Option (BitVec 64)) (k u : KernelData) (out : Outcome) :
    Prop :=
  ∀ id b, b ∉ pbytes k id → b ∈ pbytes u id → o = some id ∧ (count = some 1 → out = .returns 1)

theorem WritePost.of_kept {o count} {k u : KernelData} {out : Outcome} (h : PipeKept k u) :
    WritePost o count k u out :=
  fun id b no yes => absurd (h id b yes) no

theorem WritePost.of_from {o count} {k : KernelData} {α : Type} {op : SysM α} (w : Walk.From PipeKept k op)
    {ctx last : Context} {v : α} (hk : ctx.kernel = k) (ran : op.run ctx = .ok (v, last)) (out : Outcome) :
    WritePost o count ctx.kernel last.kernel out :=
  WritePost.of_kept (hk ▸ w (hk ▸ PipeKept.refl _) ran)

theorem maxRw_one : min (1 : BitVec 64).toNat Files.maxRwCount = 1 := by decide

/-- `write` on a pipe's write end. -/
theorem pipeWrite_post (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64)
    {ctx last : Context} {out : Outcome}
    (ran : (Pipe.write file opened id buffer count).run ctx = .ok (out, last)) :
    WritePost (some id) (some count) ctx.kernel last.kernel out := by
  unfold Pipe.write at ran
  dsimp only at ran
  split at ran
  · cases ran
    exact WritePost.of_kept (PipeKept.refl _)
  · have post := writePass_post _ _ _ _ _ _ _ ran
    intro j b no yes
    by_cases e : j = id
    · subst e
      refine ⟨rfl, fun one => ?_⟩
      cases one
      exact (post.2 maxRw_one b no yes).1
    · exact absurd (post.1 j e b yes) no

/-- `writev` on a pipe's write end. -/
theorem pipeVector_post (file : OpenFileId) (opened : OpenFile) (id : PipeId) (address : BitVec 64)
    (count : BitVec 32) {ctx last : Context} {out : Outcome}
    (ran : (Pipe.vector file opened id address count true).run ctx = .ok (out, last)) :
    WritePost (some id) none ctx.kernel last.kernel out := by
  unfold Pipe.vector at ran
  obtain ⟨imp, mid, l, r⟩ := run_bind_ok ran
  have same : mid.kernel = ctx.kernel := ProvableZdr.Gate.Proof.Walk.Reads.importIovecs _ _ l
  intro j b no yes
  rw [← same] at no
  revert r
  cases imp with
  | failed err => intro r; cases r; exact absurd yes no
  | empty => intro r; cases r; exact absurd yes no
  | imported iter =>
    intro r
    simp only [↓reduceIte] at r
    have post := writePass_post _ _ _ _ _ _ _ r
    by_cases e : j = id
    · subst e
      exact ⟨rfl, fun h => by cases h⟩
    · exact absurd (post.1 j e b yes) no

/-! ## The dispatch on the description -/

theorem WritePost.ofPipe {f : OpenFile} {id : PipeId} (h : f.target = .pipe id) {count k u out}
    (p : WritePost (some id) count k u out) : WritePost (writePipe? f) count k u out := by
  unfold writePipe?
  rw [h]
  exact p

set_option maxHeartbeats 6000000 in
/-- `FileOperations.write`: every target but a pipe keeps the pipe bytes. -/
theorem fileOpsWrite_post {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space : AddressSpace) (buffer count : BitVec 64) (access) {ctx last : Context} {out : Outcome}
    (hk : ctx.kernel = kernel)
    (ran : (Files.FileOperations.write d space buffer count access).run ctx = .ok (out, last)) :
    WritePost (writePipe? d.openFile) (some count) ctx.kernel last.kernel out := by
  unfold Files.FileOperations.write at ran
  split at ran <;> first
    | exact WritePost.ofPipe ‹_› (pipeWrite_post _ _ _ _ _ ran)
    | exact WritePost.of_from (pk_writeFile d space buffer count kernel (PipeKept.refl _)) hk ran _
    | exact WritePost.of_from (pk_writeTty d _ _ _ space buffer count kernel (PipeKept.refl _)) hk ran _
    | exact WritePost.of_from (Walk.From.of_act (pk_eventfdWrite _ _ _ _ _)) hk ran _
    | exact WritePost.of_from (Walk.From.of_act (pk_transferSend _ _)) hk ran _
    | exact WritePost.of_from (k := kernel) (by repeat' hwalk) hk ran _
    | (cases ran; done)

set_option maxHeartbeats 6000000 in
/-- `FileOperations.writev`: every target but a pipe keeps the pipe bytes. -/
theorem fileOpsWritev_post {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) (access) {ctx last : Context}
    {out : Outcome} (hk : ctx.kernel = kernel)
    (ran : (Files.FileOperations.writev d space vector count access).run ctx = .ok (out, last)) :
    WritePost (writePipe? d.openFile) none ctx.kernel last.kernel out := by
  unfold Files.FileOperations.writev at ran
  split at ran <;> first
    | exact WritePost.ofPipe ‹_› (pipeVector_post _ _ _ _ _ ran)
    | exact WritePost.of_from (Walk.From.map _ (pk_writevFile d space vector count kernel (PipeKept.refl _))) hk ran _
    | exact WritePost.of_from (Walk.From.map _ (pk_writevTty d _ _ _ space vector count kernel (PipeKept.refl _))) hk ran _
    | exact WritePost.of_from (Walk.From.of_act (pk_socketVectorWrite _ _ _ _)) hk ran _
    | exact WritePost.of_from (k := kernel) (by repeat' hwalk) hk ran _
    | (cases ran; done)

end ProvableZdr.Gate.Proof.Quiet.Handlers
