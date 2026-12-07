import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Contracts.Socket.Keep
import ProvableZdr.Gate.Contracts.Socket.KeepsDefs
import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.Proof.Machine.ChildTransfers
import ProvableZdr.Gate.Proof.Machine.ChildExit

namespace ProvableZdr.Gate.Proof.SocketReply
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls Files

theorem actions_of_processes {k u : KernelData} (actions : defaultActions k)
    (same : u.processes = k.processes) : defaultActions u := by
  intro pid proc found
  exact actions pid proc (by simpa only [KernelData.process?, same] using found)

theorem protocols_of_sockets {k u : KernelData} (protocols : OnlyVsockSockets k)
    (same : u.sockets = k.sockets) : OnlyVsockSockets u := by
  intro id sock found
  exact protocols id sock (by simpa only [KernelData.socket?, same] using found)

theorem returns_no_restore {out : Outcome} {v} (returned : out = .returns v) :
    ∀ context fp, out ≠ .restores context fp := by
  subst out
  intro _ _ eq
  cases eq


namespace Low

/-- The two tables read by the postcondition of these calls. -/
def tables (k : KernelData) := (k.sockets, k.processes)

/-- Carry the tables of the kernel read earlier in the handler through its remaining actions. -/
def From (origin : KernelData) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last value}, tables ctx.kernel = tables origin →
    op.run ctx = .ok (value, last) → tables last.kernel = tables origin

theorem reads {k : KernelData} {α : Type} {op : SysM α} (unchanged : Walk.Reads op) :
    From k op := fun prior ran => (congrArg tables (unchanged ran)).trans prior

theorem bind {k : KernelData} {α β : Type} {a : SysM α} {f : α → SysM β}
    (first : From k a) (next : ∀ x, From k (f x)) : From k (a >>= f) := by
  intro ctx last value prior ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact next x (first prior left) right

theorem getContext {k : KernelData} {α : Type} (f : Context → SysM α)
    (next : ∀ ctx, tables ctx.kernel = tables k → From k (f ctx)) : From k (get >>= f) :=
  fun {ctx _ _} prior ran =>
    next ctx prior prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem branch {k : KernelData} {α : Type} (c : Prop) [Decidable c] (yes no : SysM α)
    (left : From k yes) (right : From k no) : From k (if c then yes else no) := by
  split <;> assumption

theorem effect {k : KernelData} (e : LinuxUser.Syscalls.Effect) (same : tables e.kernel = tables k) :
    From k (applyEffect e) := by
  rintro _ _ _ _ ⟨⟩
  exact same

theorem update {k : KernelData} (f : KernelData → KernelData) (same : ∀ u, tables (f u) = tables u) :
    From k (modifyKernel f) := by
  rintro ctx _ _ prior ⟨⟩
  exact (same ctx.kernel).trans prior

theorem returning {n : Nat} {body : RawArguments → SysM (BitVec 64)}
    (which : catalog.lookup (BitVec.ofNat 64 n) = some (Handler.returning body))
    (keep : ∀ raw k, From k (body raw)) : ExecuteKeeps n := by
  intro k raw answers cpu r protocols actions ran
  obtain ⟨v, last, _, _, bodyRan, returned, sweep, eq⟩ := dispatch_return which ran
  have saved := keep raw k rfl bodyRan
  exact ⟨protocols_of_sockets protocols (eq ▸ (driver_frame sweep).1.trans (congrArg Prod.fst saved)),
    actions_of_processes actions (eq ▸ (driver_processes sweep).trans (congrArg Prod.snd saved)),
    returns_no_restore returned⟩

theorem readProcess : Walk.Reads getProcess := by
  unfold getProcess
  repeat' reads_step

macro "low_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Low.reads Walk.Reads.task
  | with_reducible exact Low.reads Walk.Reads.space
  | with_reducible exact Low.reads Walk.Reads.table
  | with_reducible exact Low.reads Low.readProcess
  | with_reducible exact Low.reads Walk.Reads.answer
  | with_reducible exact Low.reads (Walk.Reads.ret _)
  | with_reducible exact Low.reads (Walk.Reads.stop _)
  | with_reducible refine Low.getContext _ (fun _ saved => ?_)
  | with_reducible refine Low.bind ?_ (fun _ => ?_)
  | with_reducible apply Low.branch
  | split)

end Low

/-! lean-x86 reads ahead without consuming (`peekAnswer?`, `peekAnswers`, `answerAhead`,
`noAnswerLeft`) and reads its replies through small `Choice.read` helpers; each only reads. -/
namespace Low.R
open LinuxUserPrelude

theorem rmap {α β : Type} {op : SysM α} (f : α → β) (r : Walk.Reads op) : Walk.Reads (f <$> op) := by
  intro ctx last value ran
  rw [StateT.run_map] at ran
  cases inner : op.run ctx with
  | error stop => rw [inner] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at ran
    cases ran
    exact r inner

theorem rdiscard {α : Type} {op : SysM α} (r : Walk.Reads op) : Walk.Reads (Functor.discard op) :=
  rmap (fun _ => PUnit.unit) r

theorem rDiscardAnswer : Walk.Reads (Functor.discard readAnswer) := rdiscard Walk.Reads.answer

theorem rPeekAnswers (n : Nat) : Walk.Reads (LinuxUser.Syscalls.peekAnswers n) := by
  unfold LinuxUser.Syscalls.peekAnswers; repeat' first | reads_step | (rintro _ _ _ ⟨⟩; rfl)

theorem rNoAnswerLeft : Walk.Reads LinuxUser.Syscalls.noAnswerLeft := by
  unfold LinuxUser.Syscalls.noAnswerLeft; repeat' first | reads_step | (rintro _ _ _ ⟨⟩; rfl)

theorem rAnswerAhead (a : Answer) : Walk.Reads (LinuxUser.Syscalls.answerAhead a) := by
  unfold LinuxUser.Syscalls.answerAhead; repeat' first | reads_step | (rintro _ _ _ ⟨⟩; rfl)

theorem rReadCount : Walk.Reads LinuxUser.Syscalls.readCount := by
  unfold LinuxUser.Syscalls.readCount; repeat' first | reads_step | (rintro _ _ _ ⟨⟩; rfl)

theorem rReadIfNext (a : Answer) : Walk.Reads (LinuxUser.Syscalls.readIfNext a) := by
  unfold LinuxUser.Syscalls.readIfNext
  repeat' first
    | with_reducible exact Walk.Reads.peekAnswer
    | with_reducible exact rDiscardAnswer
    | reads_step
    | (rintro _ _ _ ⟨⟩; rfl)

theorem rLeadingError (takes : Errno → Prop) [DecidablePred takes] (strict : Bool) :
    Walk.Reads (LinuxUser.Syscalls.readLeadingError? takes strict) := by
  unfold LinuxUser.Syscalls.readLeadingError?
  repeat' first
    | with_reducible exact Walk.Reads.peekError
    | with_reducible exact rDiscardAnswer
    | reads_step
    | (rintro _ _ _ ⟨⟩; rfl)

theorem rGetBind {α : Type} {f : Context → SysM α}
    (rest : ∀ c {last value}, (f c).run c = .ok (value, last) → last.kernel = c.kernel) :
    Walk.Reads (get >>= f) := by
  intro ctx last value ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  cases left
  exact rest _ right

theorem rReadAnswers (count : Nat) : Walk.Reads (LinuxUser.Syscalls.readAnswers count) := by
  unfold LinuxUser.Syscalls.readAnswers
  refine rGetBind (fun c last value ran => ?_)
  dsimp only at ran
  split at ran
  · first
      | cases ran
      | (obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad)
  · first
      | (cases ran; rfl)
      | (obtain ⟨_, _, setRun, ran⟩ := run_bind_ok ran
         obtain ⟨_, _, setRun', ran⟩ := run_bind_ok ran
         cases setRun; cases setRun'; cases ran; rfl)

theorem rOrGap (es us : List Errno) (gap : String) : Walk.Reads (readErrorAnswerOrGap? es us gap) := by
  unfold readErrorAnswerOrGap?
  repeat' first | with_reducible exact rNoAnswerLeft | reads_step | (rintro _ _ _ ⟨⟩; rfl)

theorem rPipeOfCount (available count : Nat) :
    Walk.Reads (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available count) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' first | reads_step | (rintro _ _ _ ⟨⟩; rfl)

theorem rTimerOfCount (count : Nat) :
    Walk.Reads (LinuxUser.Syscalls.Timerfd.ReadChoice.ofCount count) := by
  unfold LinuxUser.Syscalls.Timerfd.ReadChoice.ofCount; repeat' first | reads_step | (rintro _ _ _ ⟨⟩; rfl)

theorem rSubreaper : Walk.Reads LinuxUser.Syscalls.Exit.SubreaperChoice.read := by
  unfold LinuxUser.Syscalls.Exit.SubreaperChoice.read; repeat' first | reads_step | (rintro _ _ _ ⟨⟩; rfl)

theorem rReaper (departing : Tid) : Walk.Reads (LinuxUser.Syscalls.Exit.ReaperChoice.read departing) := by
  unfold LinuxUser.Syscalls.Exit.ReaperChoice.read; repeat' first | reads_step | (rintro _ _ _ ⟨⟩; rfl)

theorem rQueueAlloc : Walk.Reads LinuxUser.Syscalls.SendSignal.QueueAllocation.read := by
  unfold LinuxUser.Syscalls.SendSignal.QueueAllocation.read
  repeat' first | with_reducible apply Walk.Reads.succeeds | reads_step | (rintro _ _ _ ⟨⟩; rfl)

theorem rPipeWriteChoice (chunks : Nat) : Walk.Reads (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first
    | with_reducible apply rPeekAnswers
    | with_reducible exact rDiscardAnswer
    | reads_step
    | (rintro _ _ _ ⟨⟩; rfl)

theorem rGapDirect {k : KernelData} {t : FileTable} (call : String)
    (file : LinuxUser.Syscalls.Files.FileContext k t) :
    Walk.Reads (LinuxUser.Syscalls.Files.gapOnDirectTransfer call file) := by
  unfold LinuxUser.Syscalls.Files.gapOnDirectTransfer; repeat' first | reads_step | (rintro _ _ _ ⟨⟩; rfl)

end Low.R

namespace Low
open LinuxUserPrelude

private theorem seekOffset {origin k : KernelData} {table : FileTable}
    (desc : LinuxUser.Syscalls.Files.DescriptorContext k table) (n : Nat)
    (saved : tables k = tables origin) : From origin (applyEffect
      ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekResult)
        k desc n)) :=
  effect _ saved

private theorem seekBasic {origin k : KernelData} {table : FileTable}
    (desc : LinuxUser.Syscalls.Files.DescriptorContext k table) (bounds base displacement)
    (saved : tables k = tables origin) : From origin
      ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekBasic)
        k desc bounds base displacement) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekBasic))))
  repeat' first | exact seekOffset desc _ saved | exact effect _ saved | low_step

private theorem seekRoute {k : KernelData} {table : FileTable}
    (desc : LinuxUser.Syscalls.Files.DescriptorContext k table) {op}
    (method : LinuxUser.Syscalls.Files.FileOperations.llseekRoute desc = .method op) :
    Walk.Reads op := by
  unfold LinuxUser.Syscalls.Files.FileOperations.llseekRoute at method
  split at method <;> try contradiction
  · cases method
    unfold DriverFile.llseek
    repeat' reads_step
  · split at method <;> contradiction

private theorem seekMetadata (file : FileMetadata) :
    Walk.Reads (LinuxUser.Syscalls.Files.gapOnDeviceNodeOrDevtmpfsFile "lseek" file) := by
  unfold LinuxUser.Syscalls.Files.gapOnDeviceNodeOrDevtmpfsFile LinuxUser.Syscalls.Files.deviceNodeGap
  repeat' reads_step

private theorem seekChoice {table} (k : KernelData)
    (ctx : LinuxUser.Syscalls.Files.Lseek.SearchContext k table) (w) :
    Walk.Reads (LinuxUser.Syscalls.Files.Lseek.Choice.read k ctx w) := by
  cases w <;> unfold LinuxUser.Syscalls.Files.Lseek.Choice.read
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readData))))
    repeat' reads_step
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readHole))))
    repeat' reads_step

private theorem searchEffect {origin k : KernelData} {table}
    (ctx : LinuxUser.Syscalls.Files.Lseek.SearchContext k table) {w}
    (c : LinuxUser.Syscalls.Files.Lseek.Choice k ctx w) (saved : tables k = tables origin) :
    From origin (applyEffect (LinuxUser.Syscalls.Files.Lseek.effect k ctx c)) := by
  cases c <;> first
    | exact effect _ saved
    | exact seekOffset ctx.toFileContext.toDescriptorContext _ saved

private theorem seekSearch {origin k : KernelData} {table}
    (file : LinuxUser.Syscalls.Files.FileContext k table) (args w) (saved : tables k = tables origin) :
    From origin
      ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.executeSearch)
        k file args w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.executeSearch))))
  unfold LinuxUser.Syscalls.Files.deviceNodeGap
  repeat' first
    | with_reducible apply reads (seekChoice _ _ _)
    | exact searchEffect _ _ saved
    | low_step

set_option maxHeartbeats 2000000 in
theorem seekBody (origin : KernelData) (args : LinuxUser.Syscalls.Files.Lseek.Arguments) :
    From origin (LinuxUser.Syscalls.Files.Lseek.execute args) := by
  have required {α : Type} (r : Recorded α) (fact : MissingFact) : Walk.Reads (r.require fact) := by
    unfold Recorded.require liftRequire
    repeat' reads_step
  unfold LinuxUser.Syscalls.Files.Lseek.execute LinuxUser.Syscalls.Files.deviceNodeGap
  repeat' first
    | with_reducible apply reads (required ..)
    | (rename_i method; exact reads (seekRoute _ method))
    | with_reducible exact reads Walk.Reads.table
    | with_reducible apply reads (Walk.Reads.descriptor _ _ _)
    | with_reducible apply reads (seekMetadata _)
    | with_reducible apply seekSearch _ _ _ (by assumption)
    | with_reducible apply seekBasic _ _ _ _ (by assumption)
    | with_reducible apply seekOffset _ _ (by assumption)
    | exact effect _ (by assumption)
    | low_step

end Low

namespace Low
open LinuxUserPrelude Memory.Mmap

private theorem fileInstall (k sid args file addr writable populated) :
    tables (installFile k sid args file addr writable populated).kernel = tables k := by
  unfold installFile mapFilePages
  dsimp only [LinuxUser.Syscalls.Effect.returning]
  have copyTables (u : KernelData) (sid addr count) : tables (u.copyFilePages sid addr count) = tables u :=
    Prod.ext (Files.cow_pages u sid addr count).sockets (Quiet.cow_pages u sid addr count).processes
  rw [copyTables]
  have sync (u : KernelData) (file) : tables (u.syncFile file) = tables u := by
    exact congrArg (fun t => (t.2.1, t.2.2.2))
      ((privconst% ProvableZdr.Gate.Proof.Files.OpenTables ProvableZdr.Gate.Proof.Files.sync) u file)
  rw [sync]
  rfl

private theorem anonymousEffect (k sid space args)
    (ch : Choice space k.placementFloor args (Form.ofAnonymous args)) :
    tables ((Memory.Mmap.effect k sid space args ch).kernel) = tables k := by
  unfold Memory.Mmap.effect
  split
  · rfl
  · cases ch <;> simp only [Choice.resolve, install, LinuxUser.Syscalls.Effect.returning] <;>
      repeat' first
        | rfl
        | split

private theorem mmapChoice (sp minAddr args form) : Walk.Reads (Choice.read sp minAddr args form) := by
  unfold Choice.read
  repeat' reads_step

private theorem failedSelection (k : KernelData) (sid : AddressSpaceId) (sp : AddressSpace)
    (args : Arguments) (src : Source)
    (ch : Choice sp k.placementFloor args (Form.ofFile args src.waits (src.preUnmapRefused sp k.capMmapFloor args))) {failure}
    (bad : selectFile k sid sp args src ch = .error failure) : tables (failure.kernel) = tables k := by
  cases src <;> cases ch <;> simp only [selectFile, Choice.resolve] at bad
  all_goals repeat' first
    | contradiction
    | (cases bad
       dsimp only [LinuxUser.Syscalls.Effect.returning]
       repeat' first
         | rfl
         | split)
    | split at bad

private theorem mmapSource (k tab args) : Walk.Reads (Source.resolve k tab args) := by
  unfold Source.resolve
  repeat' first
    | with_reducible apply Walk.Reads.descriptor
    | (rintro _ _ _ ⟨⟩ <;> rfl)
    | reads_step

private theorem population (args limit) : Walk.Reads (PopulatedCount.read args limit) := by
  intro ctx last v ran
  unfold PopulatedCount.read at ran
  cases pop : populatesCopies args <;>
    simp only [pop, Bool.not_true, Bool.not_false, Bool.false_eq_true] at ran
  · cases ran; rfl
  · obtain ⟨a, mid, got, tail⟩ := run_bind_ok ran
    have kept := Walk.Reads.answer got
    cases a <;> try (cases tail; done)
    rename_i pages
    simp only [PopulatedCount] at tail
    try dsimp only at tail
    by_cases ok : pages ≤ limit
    · with_unfolding_all rw [dite_eq_left ok] at tail
      cases tail; exact kept
    · with_unfolding_all rw [dite_eq_right ok] at tail; cases tail

private theorem fileBody (origin : KernelData) (args) :
    From origin (executeFile args) := by
  unfold executeFile
  repeat' first
    | (apply Low.effect; assumption)
    | (apply Low.effect; exact (fileInstall ..).trans (by assumption))
    | (apply Low.effect
       exact (failedSelection _ _ _ _ _ _ (by assumption)).trans (by assumption))
    | with_reducible apply reads (mmapSource ..)
    | with_reducible apply reads (population ..)
    | with_reducible apply reads (mmapChoice ..)
    | with_reducible exact reads Walk.Reads.table
    | low_step

private theorem failedDriver (k sid sp args) {minimum} (ch : Choice sp minimum args .driver)
    (test : Nat → Option Errno) {e} (bad : ch.resolve k sid test Except.error Except.ok = .error e) :
    tables (e.kernel) = tables k := by
  cases ch <;> simp only [Choice.resolve] at bad
  all_goals repeat' first
    | contradiction
    | (cases bad
       dsimp only [LinuxUser.Syscalls.Effect.returning]
       repeat' first
         | rfl
         | split)
    | split at bad

private theorem withoutDriver {origin k : KernelData} {tab} (args)
    (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) (saved : tables k = tables origin) :
    From origin (executeDriverWithoutMmap args d) := by
  have result (sid sp) {minimum} (ch : Choice sp minimum args .driver) (test : Nat → Option Errno) :
      tables ((ch.resolve k sid test id (fun _ => .returning Errno.ENODEV.result k)).kernel) = tables k := by
    cases ch <;> simp only [Choice.resolve, id_eq, LinuxUser.Syscalls.Effect.returning] <;>
      repeat' first
        | rfl
        | split
  unfold executeDriverWithoutMmap
  repeat' first
    | (apply Low.effect; exact saved)
    | (apply Low.effect; exact (result ..).trans saved)
    | with_reducible apply reads (mmapChoice ..)
    | low_step

private theorem driverMap (origin : KernelData) (args opened noExec mapping) :
    From origin (executeDriverMapping args opened noExec mapping) := by
  have install (k : KernelData) (sid : AddressSpaceId) (addr : Nat) :
      tables ((installDriverMapping k sid mapping args addr).kernel) = tables k := by
    unfold installDriverMapping
    rfl
  unfold executeDriverMapping
  repeat' first
    | (apply Low.effect; assumption)
    | (apply Low.effect; exact (install _ _ _).trans (by assumption))
    | (apply Low.effect
       exact (failedDriver _ _ _ _ _ _ (by assumption)).trans (by assumption))
    | with_reducible apply reads (mmapChoice ..)
    | low_step

private theorem mmapRoute {k tab} (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) {method}
    (routed : LinuxUser.Syscalls.Files.FileOperations.mmapRoute d = .method method) (req) :
    Walk.Reads (method req) := by
  unfold LinuxUser.Syscalls.Files.FileOperations.mmapRoute at routed
  generalize eq : d.openFile.target = target at routed
  cases target <;> try contradiction
  case driver file =>
    injection routed with same
    subst method
    cases file with
    | null _ | nsm _ => apply Walk.Reads.ret
    | kvm object =>
      cases object <;> try apply Walk.Reads.ret
      simp only [DriverFile.mapping]
      rename_i vcpu
      have read : Walk.Reads (Kvm.vcpuMapping vcpu req) := by
        unfold Kvm.vcpuMapping; repeat' reads_step
      intro ctx last val ran
      rw [StateT.run_map] at ran
      cases seen : (Kvm.vcpuMapping vcpu req).run ctx with
      | error err => rw [seen] at ran; contradiction
      | ok pair => obtain ⟨v, m⟩ := pair; rw [seen] at ran; cases ran; exact read seen

set_option maxHeartbeats 2500000 in
theorem mmapBody (origin : KernelData) (args) :
    From origin (Memory.Mmap.execute args) := by
  unfold Memory.Mmap.execute
  repeat' first
    | (apply Low.effect; exact (anonymousEffect ..).trans (by assumption))
    | with_reducible apply withoutDriver _ _ (by assumption)
    | with_reducible apply driverMap
    | with_reducible apply fileBody
    | with_reducible apply reads (mmapRoute _ (by assumption) _)
    | with_reducible apply reads (Walk.Reads.descriptor ..)
    | with_reducible exact reads Walk.Reads.table
    | with_reducible apply reads (mmapChoice ..)
    | low_step

end Low

namespace Low.Connect
open LinuxUser.Syscalls.Socket

private def KeepsProcesses {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx next v}, op.run ctx = .ok (v, next) → next.kernel.processes = ctx.kernel.processes

private theorem readOnly {α : Type} {op : SysM α} (r : Walk.Reads op) : KeepsProcesses op :=
  fun ran => congrArg KernelData.processes (r ran)

private theorem seq {α β : Type} {op : SysM α} {f : α → SysM β}
    (before : KeepsProcesses op) (after : ∀ x, KeepsProcesses (f x)) : KeepsProcesses (op >>= f) := by
  intro ctx last v ran
  obtain ⟨x, mid, one, two⟩ := run_bind_ok ran
  exact (after x two).trans (before one)

private theorem branch {α : Type} (p : Prop) [Decidable p] {l r : SysM α}
    (left : KeepsProcesses l) (right : KeepsProcesses r) : KeepsProcesses (if p then l else r) := by
  split <;> assumption

private theorem blockKept (w : Wait) : KeepsProcesses (block w) := by
  intro ctx last out ran
  obtain ⟨_, _, _, _, _, _, _, kernel⟩ := Contracts.Attempt.block_run_frame ran
  rw [kernel]
  rfl

private theorem stateKept (id st) : KeepsProcesses ((privconst% LinuxUser.Syscalls.Socket.Vsock
    LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by rintro _ _ _ ⟨⟩; rfl

private theorem emitKept (id output) : KeepsProcesses (LinuxUser.Syscalls.Socket.Network.emit id output) := by
  rintro _ _ _ ⟨⟩; rfl

private theorem orGap (es us gap) : Walk.Reads (readErrorAnswerOrGap? es us gap) := by
  unfold readErrorAnswerOrGap? noAnswerLeft
  repeat' reads_step

private theorem vsock (fd id sock st bytes nonblocking) :
    KeepsProcesses (Vsock.connect fd id sock st bytes nonblocking) := by
  unfold Vsock.connect
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' (try dsimp only) <;> (try simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind]) <;> first
    | with_reducible apply stateKept
    | with_reducible apply emitKept
    | with_reducible apply blockKept
    | with_reducible exact readOnly Walk.Reads.task
    | with_reducible exact readOnly Walk.Reads.getState
    | with_reducible apply readOnly (Walk.Reads.errors _)
    | with_reducible apply readOnly (orGap _ _ _)
    | with_reducible apply readOnly (Walk.Reads.ret _)
    | with_reducible apply readOnly (Walk.Reads.stop _)
    | with_reducible refine seq ?_ (fun _ => ?_)
    | with_reducible apply branch
    | split

private def OnVsock {α : Type} (body : SysM α) : Prop := ∀ {ctx last v}, OnlyVsockSockets ctx.kernel →
  body.run ctx = .ok (v,last) → last.kernel.processes = ctx.kernel.processes

private theorem always {α} {op : SysM α} (frame : KeepsProcesses op) : OnVsock op := fun _ ran => frame ran

private theorem before {α β} {op : SysM α} {f : α → SysM β} (read : Walk.Reads op)
    (rest : ∀ x, OnVsock (f x)) : OnVsock (op >>= f) := by
  intro ctx last v old ran
  obtain ⟨x, mid, one, two⟩ := run_bind_ok ran
  exact (rest x (read.protocols old one) two).trans (readOnly read one)

private theorem socket_case {α} (file : OpenFile) {f : Except Errno (SocketId × LinuxUser.Socket) → SysM α}
    (bad : ∀ err, OnVsock (f (.error err)))
    (good : ∀ id sock st, sock.protocolState = .vsock st → OnVsock (f (.ok (id,sock)))) :
    OnVsock (socketFromFile file >>= f) := by
  intro ctx last value prior ran
  rw [StateT.run_bind] at ran
  unfold socketFromFile at ran
  cases target : file.target <;>
    simp only [target,OpenTarget.testSocket,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at ran <;>
    first | contradiction | exact bad _ prior ran | skip
  split at ran
  · rename_i sock lookup
    obtain ⟨st,kind⟩ := prior _ sock lookup
    exact good _ sock st kind prior ran
  · contradiction


private theorem description (fd) : Walk.Reads (LinuxUser.Syscalls.Files.openDescription? fd) := by
  unfold LinuxUser.Syscalls.Files.openDescription?
  repeat' first | with_reducible exact Walk.Reads.table | with_reducible apply Walk.Reads.descriptor | reads_step

private theorem optionalBytes (c : Prop) [Decidable c] (addr n) :
    Walk.Reads (if c then pure (some []) else readUserBytes addr n) := by
  split <;> first | exact Walk.Reads.ret _ | exact Walk.Reads.readBytes _ _

set_option maxHeartbeats 1900000 in
private theorem body (args : Connect.Arguments) : OnVsock (Connect.execute args) := by
  unfold Connect.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact always (vsock ..)
    | with_reducible apply always (readOnly (Walk.Reads.ret _))
    | with_reducible apply always (readOnly (Walk.Reads.stop _))
    | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
    | with_reducible refine socket_case _ (fun _ => ?_) (fun _ _ _ kind => ?_)
    | with_reducible refine before (description _) (fun _ => ?_)
    | with_reducible refine before (Walk.Reads.readBytes _ _) (fun _ => ?_)
    | with_reducible refine before (optionalBytes _ _ _) (fun _ => ?_)
    | with_reducible refine before (Walk.Reads.errors _) (fun _ => ?_)
    | split

private theorem retry {α} {act : SysM α} (keep : OnVsock act) : OnVsock (growingStacks act) := by
  intro ctx next v old ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran old ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · apply Eq.trans (ih _ _ _ ran)
        · unfold StackGrowth.grow
          split <;> rfl
        · unfold StackGrowth.grow
          split <;> exact old
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keep old accepted
    · contradiction

theorem processes {k raw answers cpu r} (prior : OnlyVsockSockets k)
    (ran : Syscalls.execute k 42 raw answers cpu = .ok r) : r.kernel.processes = k.processes := by
  have which : catalog.lookup 42 = some (fun raw => growingStacks (Connect.execute (Connect.Arguments.decode raw))) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [Bind.bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair tested
  obtain ⟨out,ctx⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at tested
  obtain ⟨outcome,mid,rawRan,rest⟩ := run_bind_ok tested
  have framed := retry (body _) prior rawRan
  apply Eq.trans _ framed
  have finish (o : Outcome) : KeepsProcesses (do
      if o matches .returns _ then Driver.releaseUnheld (← getCurrentTask).space
      return o) := by
    have driver (sid) : KeepsProcesses (Driver.releaseUnheld sid) := by
      intro ctx next v ran
      cases v
      exact driver_processes ran
    cases o <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> repeat' first
      | with_reducible apply driver
      | with_reducible exact readOnly Walk.Reads.task
      | with_reducible apply readOnly (Walk.Reads.ret _)
      | with_reducible refine seq ?_ (fun _ => ?_)
  exact finish outcome rest

end Low.Connect

namespace Low.IO
open SocketKeep
open LinuxUserPrelude

def Post {α} (P : α → Prop) (op : SysM α) : Prop :=
  ∀ {ctx last val}, Kept ctx.kernel → op.run ctx = .ok (val, last) → Kept last.kernel ∧ P val

def Final (op : SysM Outcome) : Prop :=
  ∀ {ctx last value}, Kept ctx.kernel → op.run ctx = .ok (value, last) →
    Kept last.kernel ∧ Walk.NoRestore value

theorem read {α} {op : SysM α} (reads : Walk.Reads op) : KeepsAct op :=
  fun kept ran => reads ran ▸ kept

theorem discardK {α} {op : SysM α} (ok : KeepsAct op) : KeepsAct (discard op) := by
  intro ctx val last old ran
  have ran' : ((fun _ => PUnit.unit) <$> op).run ctx = .ok (val, last) := ran
  rw [StateT.run_map] at ran'
  cases h : op.run ctx with
  | error e => rw [h] at ran'; contradiction
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [h] at ran'
    cases ran'
    exact ok old h

theorem actGet {α} (f : Context → SysM α) (next : ∀ ctx, Kept ctx.kernel → KeepsAct (f ctx)) :
    KeepsAct (get >>= f) := fun {ctx _ _} kept ran =>
  next ctx kept kept (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem finalGet (f : Context → SysM Outcome) (next : ∀ ctx, Kept ctx.kernel → Final (f ctx)) :
    Final (get >>= f) := fun {ctx _ _} kept ran =>
  next ctx kept kept (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem finalBind {α} {op : SysM α} {f : α → SysM Outcome} (first : KeepsAct op)
    (rest : ∀ x, Final (f x)) : Final (op >>= f) := by
  intro ctx last v kept ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x (first kept left) right

theorem finalPure (out : Outcome) (safe : Walk.NoRestore out) : Final (pure out) := by
  rintro _ _ _ old ⟨⟩; exact ⟨old, safe⟩

theorem finalMap {op : SysM (BitVec 64)} (keep : KeepsAct op) : Final (Outcome.returns <$> op) := by
  intro ctx last v old ran
  rw [StateT.run_map] at ran
  cases eq : op.run ctx with
  | error err => rw [eq] at ran; contradiction
  | ok p =>
    obtain ⟨val, last'⟩ := p
    rw [eq] at ran
    cases ran
    exact ⟨keep old eq, fun _ _ => nofun, fun _ _ => nofun⟩

theorem finalThrow (stop : Stop) : Final (throw stop) := by rintro _ _ _ _ ⟨⟩

theorem block (w : Wait) : Final (Syscalls.block w) := by
  intro ctx _ _ old ran
  obtain ⟨rfl, _, _, _, _, _, _, eq⟩ := Contracts.Attempt.block_run_frame ran
  exact ⟨old.same (eq ▸ rfl) (eq ▸ rfl), fun _ _ => nofun, fun _ _ => nofun⟩

theorem actBranch {α} (c : Prop) [Decidable c] {l r : SysM α} (one : KeepsAct l) (two : KeepsAct r) :
    KeepsAct (if c then l else r) := by split <;> assumption

theorem finalBranch (c : Prop) [Decidable c] {l r : SysM Outcome} (one : Final l) (two : Final r) :
    Final (if c then l else r) := by split <;> assumption

macro "io_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Low.IO.read Walk.Reads.space
  | with_reducible exact Low.IO.read Walk.Reads.task
  | with_reducible exact Low.IO.read Walk.Reads.table
  | with_reducible exact SocketKeep.KeepsAct.current
  | with_reducible exact SocketKeep.KeepsAct.readAnswer
  | with_reducible apply Low.IO.read (Walk.Reads.importIovecs ..)
  | with_reducible apply Low.IO.read (Walk.Reads.descriptor ..)
  | with_reducible apply Low.IO.read (Walk.Reads.succeeds ..)
  | with_reducible apply Low.IO.read (Walk.Reads.errors ..)
  | with_reducible apply Low.IO.read (Walk.Reads.access ..)
  | with_reducible exact Low.IO.read Walk.Reads.peekAnswer
  | with_reducible exact Low.IO.read Walk.Reads.peekError
  | with_reducible apply Low.IO.read (Low.R.rPeekAnswers ..)
  | with_reducible exact Low.IO.read Low.R.rNoAnswerLeft
  | with_reducible apply Low.IO.read (Low.R.rAnswerAhead ..)
  | with_reducible exact Low.IO.read Low.R.rReadCount
  | with_reducible apply Low.IO.read (Low.R.rReadIfNext ..)
  | with_reducible apply Low.IO.read (Low.R.rLeadingError ..)
  | with_reducible apply Low.IO.read (Low.R.rReadAnswers ..)
  | with_reducible apply Low.IO.read (Low.R.rOrGap ..)
  | with_reducible apply Low.IO.read (Low.R.rPipeOfCount ..)
  | with_reducible apply Low.IO.read (Low.R.rTimerOfCount ..)
  | with_reducible exact Low.IO.read Low.R.rSubreaper
  | with_reducible apply Low.IO.read (Low.R.rReaper ..)
  | with_reducible exact Low.IO.read Low.R.rQueueAlloc
  | with_reducible apply Low.IO.read (Low.R.rPipeWriteChoice ..)
  | with_reducible apply Low.IO.read (Low.R.rGapDirect ..)
  | with_reducible apply Low.IO.discardK
  | with_reducible apply Low.IO.block
  | with_reducible exact Low.IO.finalPure _ ⟨fun _ _ => nofun, fun _ _ => nofun⟩
  | with_reducible apply Low.IO.finalThrow
  | with_reducible apply SocketKeep.KeepsAct.pure
  | exact SocketKeep.KeepsAct.throw _
  | with_reducible apply Low.IO.actBranch
  | with_reducible apply Low.IO.finalBranch
  | with_reducible refine Low.IO.finalGet _ (fun _ saved => ?_)
  | with_reducible refine Low.IO.actGet _ (fun _ saved => ?_)
  | with_reducible refine Low.IO.finalBind ?_ (fun _ => ?_)
  | with_reducible refine SocketKeep.KeepsAct.bind ?_ (fun _ => ?_)
  | split)

theorem retry {body : SysM Outcome} (keep : Final body) : Final (growingStacks body) := by
  intro ctx last value prior ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran prior
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · apply ih _ _ _ ran
        unfold StackGrowth.grow
        split <;> exact prior.same rfl rfl
      · contradiction
    · rename_i v mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keep (ctx := _) (last := mid) prior ok
    · contradiction

theorem dispatchNonrestore {n : Nat} {handler} (which : catalog.lookup (BitVec.ofNat 64 n) = some handler)
    (keep : ∀ raw, Post (fun out => ∀ context fp, out ≠ .restores context fp) (handler raw)) : ExecuteKeeps n := by
  intro k raw answers cpu r protocols actions ran
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [Bind.bind, Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair tested
  obtain ⟨out, last⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at tested
  obtain ⟨v, mid, bodyRan, tail⟩ := run_bind_ok tested
  obtain ⟨prior, safe⟩ := keep raw ⟨protocols, actions⟩ bodyRan
  have driver (sid) : KeepsAct (Driver.releaseUnheld sid) := by
    intro ctx val next old accepted
    cases val
    exact old.same (driver_frame accepted).1 (driver_processes accepted)
  cases v <;> simp only [Bool.false_eq_true, ite_true, ite_false] at tail
  case returns =>
    obtain ⟨task, m, one, two⟩ := run_bind_ok tail
    obtain ⟨val, after, sweep, done_⟩ := run_bind_ok two
    cases done_
    have kept := driver _ (KeepsAct.task prior one) sweep
    exact ⟨kept.1, kept.2, safe⟩
  all_goals cases tail; exact ⟨prior.1, prior.2, safe⟩

theorem dispatch {n : Nat} {handler} (which : catalog.lookup (BitVec.ofNat 64 n) = some handler)
    (keep : ∀ raw, Final (handler raw)) : ExecuteKeeps n := by
  apply dispatchNonrestore which
  intro raw ctx last val old ran
  obtain ⟨kept, safe⟩ := keep raw old ran
  exact ⟨kept, safe.1⟩

theorem copy {k u : KernelData} {addr bytes} (old : Kept k) (ran : k.copyToUser addr bytes = some u) :
    Kept u := old.same (Files.copy_frame ran).sockets (Quiet.copy ran).processes

theorem copiedEnd (addr bytes n full) : KeepsAct (writeUserBytesEnd addr bytes n full) := by
  have fault n reachable : Walk.Reads (checkShortCopyFault n reachable) := by
    unfold checkShortCopyFault; repeat' reads_step
  unfold writeUserBytesEnd
  repeat' first
    | (apply KeepsAct.setKernel; apply copy <;> assumption)
    | with_reducible apply read (fault ..)
    | io_step

theorem copiedCount (addr bytes n full) : KeepsAct (writeUserBytesWithCount addr bytes n full) := by
  unfold writeUserBytesWithCount
  repeat' first | with_reducible apply copiedEnd | io_step

theorem scatterCount (buffers bytes count) :
    KeepsAct (Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold Syscalls.Files.scatterWithCount
  repeat' first
    | with_reducible apply copiedEnd
    | with_reducible refine KeepsAct.forIn_list _ _ _ (fun _ _ => ?_)
    | io_step

end Low.IO

namespace Low.IO
open SocketKeep LinuxUser.Syscalls.Files

theorem effect (e : Syscalls.Effect) (kept : Kept e.kernel) : KeepsAct (applyEffect e) := by
  rintro _ _ _ _ ⟨⟩
  exact kept

theorem iovecs {k u : KernelData} {buffers bytes} (old : Kept k)
    (ok : writeIovecBytes k buffers bytes = some u) : Kept u := by
  induction buffers generalizing k bytes with
  | nil => simp only [writeIovecBytes] at ok; cases ok; exact old
  | cons buffer rest ih =>
    cases bytes with
    | nil => simp only [writeIovecBytes] at ok; cases ok; exact old
    | cons b bs =>
      simp only [writeIovecBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨mid, copied, tail⟩ := ok
      exact ih (copy old copied) tail

theorem deviceGap (call metadata) : KeepsAct (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' io_step

theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    KeepsAct (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact KeepsAct.pure _
  | cons buf rest ih =>
    cases count with
    | zero => exact KeepsAct.pure _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply ih | io_step

theorem offset {k : KernelData} (old : Kept k) (id file n) : Kept (k.setOpenFileOffset id file n) := old.same rfl rfl

theorem readFile {k table} (old : Kept k) (d : DescriptorContext k table) (space buffer count) :
    Final (Read.executeFile d space buffer count) := by
  have choice (call pos ctx reg) : KeepsAct (readTransferChoice call pos k ctx reg) := by
    unfold readTransferChoice
    repeat' io_step
  have fileEffect (ctx : Read.FileTarget.Context k table) (ch : Read.FileTarget.Choice k ctx) :
      KeepsAct (Read.effect k (.file ctx) ch) := by
    unfold Read.effect
    dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
    repeat' first
      | (apply effect; apply offset; apply copy old; assumption; done)
      | (apply effect; apply copy old; assumption)
      | io_step
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | exact finalPure (.returns _) ⟨fun _ _ => nofun, fun _ _ => nofun⟩
    | with_reducible apply finalMap
    | with_reducible apply fileEffect
    | with_reducible apply deviceGap
    | with_reducible apply choice
    | io_step

theorem readvFile {k table} (old : Kept k) (d : DescriptorContext k table) (space vector count) :
    KeepsAct (Readv.executeFile d space vector count) := by
  have choice (ctx : Readv.Context k table) (reg) : KeepsAct (Readv.Choice.read k ctx reg) := by
    unfold Readv.Choice.read
    repeat' io_step
  have vecEffect (ctx : Readv.Context k table) (ch : Readv.Choice k ctx) :
      KeepsAct (Readv.effect k ctx ch) := by
    unfold Readv.effect
    repeat' first
      | (apply effect; apply offset; apply iovecs old; assumption; done)
      | (apply effect; apply iovecs old; assumption)
      | io_step
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply vecEffect
    | with_reducible apply deviceGap
    | with_reducible apply iovecsAccess
    | with_reducible apply choice
    | io_step
end Low.IO
namespace Low.IO
open SocketKeep LinuxUser.Syscalls.Pipe

theorem returns (v : BitVec 64) : Final (pure (.returns v)) :=
  finalPure (.returns v) ⟨fun _ _ => nofun, fun _ _ => nofun⟩

theorem pipeOf (id : PipeId) : KeepsAct
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' io_step

theorem setPipe (id : PipeId) (pipe : LinuxUser.Pipe) : KeepsAct
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id pipe) :=
  KeepsAct.modifyKernel (fun kernel => { kernel with pipes := kernel.pipes.insert id pipe })
    (fun _ old => old.same rfl rfl)

theorem notifyReaders (id : PipeId) : KeepsAct
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) :=
  KeepsAct.modifyKernel (·.notifyPipeReaders id (Poll.readableMask.setWidth 32))
    (fun _ old => old.same rfl rfl)

theorem notifyWriters (id : PipeId) : KeepsAct
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) :=
  KeepsAct.modifyKernel (·.notifyPipeWriters id (Poll.writableMask.setWidth 32))
    (fun _ old => old.same rfl rfl)

theorem readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) (first : Bool) : Final
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id buffers count first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible apply scatterCount
    | with_reducible apply setPipe
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWriters
    | with_reducible apply returns
    | io_step

private theorem readIterator (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) : Final
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
      file opened id buffers count) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first
    | with_reducible apply readPass
    | with_reducible apply pipeOf
    | with_reducible apply returns
    | io_step

/-- A read from a pipe end. -/
theorem pipeRead (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    Final (Pipe.read file opened id buffer count) :=
  readIterator _ _ _ _ _


theorem pipeReadv (file opened id addr count) :
    Final (Pipe.vector file opened id addr count false) := by
  unfold Pipe.vector
  repeat' first
    | simp only [Bool.false_eq_true, ite_false]
    | with_reducible apply readIterator
    | with_reducible apply returns
    | io_step
end Low.IO
namespace Low.IO
open SocketKeep LinuxUser.Syscalls.Socket

theorem vsockHeld (file : OpenFileId) : KeepsAct
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' io_step

theorem vsockState (id st) : KeepsAct ((privconst% LinuxUser.Syscalls.Socket.Vsock
    LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  intro ctx val next old accepted
  refine ⟨PreservesProtocols.setState id st old.1 accepted, ?_⟩
  cases accepted
  exact old.2

theorem vsockWait (iter reason) : KeepsAct ((privconst% LinuxUser.Syscalls.Socket.Vsock
    LinuxUser.Syscalls.Socket.Vsock.waitFor) iter reason) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  have wait (w) : KeepsAct (Syscalls.block w) := fun old ran => (block w old ran).1
  repeat' first | with_reducible apply wait | io_step

theorem vsockReceive (iter resuming) : KeepsAct (Vsock.receive iter resuming) := by
  have count : KeepsAct readCount := by unfold readCount; repeat' io_step
  unfold Vsock.receive
  repeat' first
    | with_reducible apply vsockHeld
    | with_reducible apply vsockState
    | with_reducible apply scatterCount
    | with_reducible exact count
    | with_reducible apply vsockWait
    | with_reducible refine KeepsAct.forIn_list _ _ _ (fun _ _ => ?_)
    | io_step

theorem socketReceive (iter : SocketTransfer) (addressed) : Final (Transfer.receive iter addressed) := by
  intro ctx last out old ran
  refine ⟨?_, (Transfers.socketReceive iter addressed old.1 (.refl _) ran).2⟩
  unfold Transfer.receive at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol old.1 held
  dsimp only at tail
  try simp only [kind] at tail
  refine (show KeepsAct _ from ?_) old tail
  repeat' first | with_reducible apply vsockReceive | io_step

theorem socketReadv (file flags addr count) : Final (Transfer.vector file flags addr count false) := by
  unfold Transfer.vector
  repeat' first
    | simp only [Bool.false_eq_true, ite_false]
    | with_reducible apply socketReceive
    | exact finalPure (.returns _) ⟨fun _ _ => nofun, fun _ _ => nofun⟩
    | io_step

end Low.IO
namespace Low.IO
open SocketKeep LinuxUser.Syscalls.Files

theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : KeepsAct (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact KeepsAct.pure _

theorem readvTarget {k table} (old : Kept k) (d : DescriptorContext k table) (space vector count) :
    Final (FileOperations.readv d space vector count) := by
  unfold FileOperations.readv DriverFile.transferGap
  repeat' first
    | with_reducible apply finalMap
    | with_reducible apply readvFile old
    | with_reducible apply pipeReadv
    | with_reducible apply socketReadv
    | with_reducible apply driverRead (by assumption)
    | with_reducible apply returns
    | io_step

theorem readvBody (args : Readv.Arguments) : Final (Readv.execute args) := by
  unfold Readv.execute
  apply finalGet
  intro ctx old
  repeat' first
    | with_reducible apply readvTarget old
    | with_reducible apply read (Transfers.checkedReadVector ..)
    | with_reducible apply returns
    | io_step

end Low.IO

namespace Low.IO
open SocketKeep LinuxUser.Syscalls.Files

theorem copyBytes (addr bytes full) : KeepsAct (writeUserBytes addr bytes full) := by
  unfold writeUserBytes
  repeat' first | with_reducible apply copiedCount | io_step

theorem sameUpdate (f : KernelData → KernelData) (s : ∀ k, (f k).sockets = k.sockets)
    (p : ∀ k, (f k).processes = k.processes) : KeepsAct (modifyKernel f) :=
  KeepsAct.modifyKernel f (fun k old => old.same (s k) (p k))

theorem readTime (clock) : KeepsAct (Time.readTime clock) := by
  unfold Time.readTime setTime
  repeat' first
    | (apply sameUpdate <;> intro k <;> rfl)
    | io_step

theorem readEventfd (file opened st addr n) : Final (Eventfd.read file opened st addr n) := by
  unfold Eventfd.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.readCounter))))
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.setCounter))))
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.copyResult))))
  repeat' first
    | with_reducible apply returns
    | (apply sameUpdate <;> intro k <;> rfl)
    | with_reducible apply copyBytes
    | io_step

theorem map {α β} {op : SysM α} (f : α → β) (ok : KeepsAct op) : KeepsAct (f <$> op) := by
  intro ctx val last old ran
  rw [StateT.run_map] at ran
  cases h : op.run ctx with
  | error e => rw [h] at ran; contradiction
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [h] at ran
    cases ran
    exact ok old h

theorem readTimerfd (file opened st addr n) : Final (Timerfd.read file opened st addr n) := by
  unfold Timerfd.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Timerfd `LinuxUser.Syscalls.Timerfd.readExpirations))))
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Timerfd `LinuxUser.Syscalls.Timerfd.setState))))
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Timerfd `LinuxUser.Syscalls.Timerfd.forward))))
  unfold Time.readAtOrAfter discard
  have discarded (a b n full) : KeepsAct (Functor.mapConst PUnit.unit (writeUserBytesWithCount a b n full)) :=
    map (fun _ => PUnit.unit) (copiedCount a b n full)
  repeat' first
    | with_reducible apply returns
    | (apply KeepsAct.modify; intro k old; exact old.same rfl rfl)
    | with_reducible apply discarded
    | with_reducible apply readTime
    | with_reducible apply copiedCount
    | io_step

theorem readTty {k table} (old : Kept k) (d : DescriptorContext k table) (id target a sp buf count) :
    Final (Read.executeTty d id target a sp buf count) := by
  have frame (ctx : Read.TtyTarget.Context k table) :
      KeepsAct (Read.effect k (.tty ctx) ()) := by
    unfold Read.effect
    dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.TtyTarget.effect))))
    have tty (u : KernelData) (id f) (ok : Kept u) : Kept (u.modifyTty id f) := ok.same rfl rfl
    repeat' first | (apply effect; apply tty; apply copy old; assumption) | io_step
    all_goals rintro _ _ _ _ ⟨⟩
  unfold Read.executeTty
  repeat' first
    | with_reducible apply returns
    | with_reducible apply finalMap
    | with_reducible apply frame
    | io_step

theorem readTarget {k table} (old : Kept k) (d : DescriptorContext k table) (sp buf count access) :
    Final (FileOperations.read d sp buf count access) := by
  unfold FileOperations.read DriverFile.transferGap
  repeat' first
    | with_reducible apply readFile old
    | with_reducible apply readTty old
    | with_reducible apply readEventfd
    | with_reducible apply discarded
    | with_reducible apply readTimerfd
    | with_reducible apply pipeRead
    | with_reducible apply socketReceive
    | with_reducible apply driverRead (by assumption)
    | with_reducible apply returns
    | io_step

theorem readBody (args : Read.Arguments) : Final (Read.execute args) := by
  unfold Read.execute
  apply finalGet
  intro ctx old
  repeat' first
    | with_reducible apply readTarget old
    | with_reducible apply read (Transfers.checkedRead ..)
    | with_reducible apply returns
    | io_step
end Low.IO

namespace Low.IO
open SocketKeep Released LinuxUserPrelude

theorem actionsAfterDeparture {k u} (dep : Departs k u) (old : defaultActions k) : defaultActions u := by
  intro pid p found sig
  obtain ⟨before, was, same, _⟩ := dep.groups pid p found
  simpa only [Process.action, same] using old pid before was sig

theorem cleanup (tid task shared) : KeepsAct (Exit.cleanup tid task shared) := by
  intro ctx val last old ran
  exact ⟨Files.exit_cleanup_protocols tid task shared old.1 ran,
    actionsAfterDeparture (Walk.Leaves.cleanup tid task shared ran) old.2⟩

theorem beginThread (k : KernelData) (tid task status pf) (old : Kept k) :
    Kept (Exit.beginThread k tid task status pf) :=
  ⟨protocols_of_sockets old.1 (Files.begin_thread_frame k tid task status pf).sockets,
    actionsAfterDeparture (Departs.beginThread k tid task status pf) old.2⟩

local instance : Released.HasKernel (List Event × KernelData) := ⟨Prod.snd⟩

private theorem consume_processes (k : KernelData) (id : OpenFileId) :
    (k.consumeEventfdCounter id).2.processes = k.processes := by
  unfold KernelData.consumeEventfdCounter
  repeat first | rfl | split

/-- A description's release keeps the process table (lean-x86: the driver, eventfd and
pipe parts of the release change only open files, drivers and pipes). -/
theorem releaseOpenFile_processes (s : KernelData) (file : OpenFileId) :
    (s.releaseOpenFile file).processes = s.processes := by
  have irqfds (k : KernelData) (vm : KvmVmId) : (k.releaseKvmVmIrqfds vm).processes = k.processes := by
    unfold KernelData.releaseKvmVmIrqfds
    split
    · rfl
    · apply List.foldlRecOn (motive := fun u : KernelData => u.processes = k.processes) _ _ rfl
      intro u before reg _
      dsimp only
      split <;> exact (consume_processes u reg.openFileId).trans before
  have driver : (s.releaseDriverFile file).processes = s.processes := by
    unfold KernelData.releaseDriverFile
    repeat' first | rfl | exact irqfds s _ | split
  have refs (k : KernelData) : (k.releaseDriverReferences file).processes = k.processes := by
    have irq (s : KernelData) : (s.releaseEventfdIrqfd file).processes = s.processes := by
      unfold KernelData.releaseEventfdIrqfd
      apply List.foldlRecOn (motive := fun u : KernelData => u.processes = s.processes) _ _ rfl
      rintro _ prior ⟨_,_⟩ _; exact prior
    have io (s : KernelData) : (s.releaseEventfdIoeventfds file).processes = s.processes := by
      unfold KernelData.releaseEventfdIoeventfds
      apply List.foldlRecOn (motive := fun u : KernelData => u.processes = s.processes) _ _ rfl
      rintro _ prior ⟨_,_⟩ _; exact prior
    unfold KernelData.releaseDriverReferences
    repeat' first | rfl | exact (io _).trans (irq _) | split
  have resources : (LinuxUserProofs.VM.releasedFileResources s file).processes = s.processes := by
    have base : ((s.releaseDriverFile file).releaseDriverReferences file).processes = s.processes :=
      (refs _).trans driver
    unfold LinuxUserProofs.VM.releasedFileResources
    dsimp only
    repeat' split
    all_goals
      dsimp only [KernelData.dropUnopenedPipes, KernelData.notifyPipeReaders,
        KernelData.notifyPipeWriters]
      exact base
  rw [KernelData.releaseOpenFile_eq]
  split
  · rfl
  · split <;> exact resources

/-- The release of departing tasks' resources keeps the vsock-only sockets and the default
signal actions (lean-x86: `releaseDeparted` is pure; its outputs come from
`setReleased`). -/
theorem released {k u : KernelData} {tasks} (old : Kept k)
    (ok : k.releaseDeparted tasks = .ok u) : Kept u := by
  refine KernelData.releaseDeparted_rec Kept old ?_ ?_ ?_ ?_ ok
  · intro k _ _ _ prior _ _ _
    exact prior
  · intro k file prior
    exact ⟨(Files.release_file_survivors k file).protocols prior.1,
      actions_of_processes prior.2 (releaseOpenFile_processes k file)⟩
  · intro k _ prior
    exact prior
  · intro k _ prior
    exact prior
end Low.IO

namespace Low.IO
open SocketKeep LinuxUserPrelude

theorem postPure {α} {P : α → Prop} (x) (h : P x) : Post P (pure x) := by
  rintro _ _ _ old ⟨⟩
  exact ⟨old,h⟩

theorem postThrow {α} {P : α → Prop} (e : Stop) : Post P (throw e) := by rintro _ _ _ _ ⟨⟩

theorem postBind {α β} {P : α → Prop} {Q : β → Prop} {x : SysM α} {f : α → SysM β}
    (one : Post P x) (next : ∀ a, P a → Post Q (f a)) : Post Q (x >>= f) := by
  intro ctx last v prior ran
  obtain ⟨a, mid, ok, tail⟩ := run_bind_ok ran
  obtain ⟨keep, pa⟩ := one prior ok
  exact next a pa keep tail

theorem postAct {α β} {P : β → Prop} {x : SysM α} {f : α → SysM β}
    (one : KeepsAct x) (next : ∀ a, Post P (f a)) : Post P (x >>= f) := by
  intro ctx last v prior ran
  obtain ⟨a, mid, ok, tail⟩ := run_bind_ok ran
  exact next a (one prior ok) tail

theorem postLoop {α β} (P : β → Prop) (xs : List α) (start : β) (f : α → β → SysM (ForInStep β))
    (good : P start) (each : ∀ a s, P s → Post (fun r => P r.value) (f a s)) :
    Post P (forIn xs start f) := by
  induction xs generalizing start with
  | nil => exact postPure start good
  | cons x rest ih =>
    rw [List.forIn_cons]
    apply postBind (each x start good)
    rintro (v | v) h
    · exact postPure v h
    · exact ih v h

theorem postLift {α} {P : α → Prop} (x : Except Stop α) (h : ∀ v, x = .ok v → P v) :
    Post P (liftM x) := by
  intro ctx last v old ran
  cases eq : x with
  | error e => subst x; contradiction
  | ok a => subst x; cases ran; exact ⟨old,h _ rfl⟩

theorem postBranch {α} {P : α → Prop} (c : Prop) [Decidable c] {x y : SysM α}
    (l : Post P x) (r : Post P y) : Post P (if c then x else y) := by split <;> assumption

end Low.IO

namespace Low.IO
open SocketKeep LinuxUserPrelude

local syntax "exitOp%" ident : term
local macro_rules
  | `(exitOp% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit (`LinuxUser.Syscalls.Exit ++ n.getId)))

local macro "kernel_kept" : tactic => `(tactic| solve
  | assumption
  | (apply SocketKeep.Kept.reparentChildren; assumption)
  | (apply SocketKeep.Kept.reapProcess; assumption)
  | (apply SocketKeep.Kept.modifyProcess <;> first | assumption | (intro p; rfl))
  | (apply SocketKeep.Kept.queueParentNotification <;> assumption))

local macro "ancestor_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply Low.IO.postThrow
  | (apply Low.IO.postPure <;> (try dsimp only [ForInStep.value]) <;> kernel_kept)
  | with_reducible apply Low.IO.postBranch
  | with_reducible refine Low.IO.postAct ?_ (fun _ => ?_)
  | with_reducible apply SocketKeep.KeepsAct.liftRequire
  | (apply SocketKeep.KeepsAct.modify; intro ctx old; exact old)
  | exact SocketKeep.KeepsAct.get
  | io_step)

theorem passAncestors (k : KernelData) (ids) (prior : Kept k) :
    Post Kept ((exitOp% passOverAncestors) k ids) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.passOverAncestors))))
  repeat' first
    | (refine postBind (postLoop Kept _ _ _ prior (fun _ _ saved => ?_)) (fun _ saved => ?_))
    | ancestor_step

theorem initAdopter (k : KernelData) (prior : Kept k) :
    Post (fun r => Kept r.1) ((exitOp% initAdopter) k) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.initAdopter))))
  repeat' ancestor_step

theorem prepared (k : KernelData) (pid) (prior : Kept k) :
    Post (fun r => Kept r.1) (liftM ((k.prepareParentNotification pid).mapError Stop.gap)) := by
  apply postLift
  rintro ⟨u, flag⟩ h
  cases eq : k.prepareParentNotification pid with
  | error e => rw [eq] at h; cases h
  | ok v => rw [eq] at h; cases h; exact prior.prepareParentNotification eq

theorem selectChildKept {α} (f : α → ProcessId) (first rest) : KeepsAct (selectChild f first rest) := by
  unfold selectChild
  repeat' io_step

/-- lean-x86: `adoptChildren` reads the notification's answers with `readWith`. -/
theorem queued (k : KernelData) (pid allocated) (old : Kept k) :
    Post Kept (readWith (k.queueParentNotification pid allocated)) := by
  intro ctx last val prior ran
  unfold readWith at ran
  obtain ⟨c, mid, getRun, ran⟩ := run_bind_ok ran
  cases getRun
  try dsimp only at ran
  split at ran
  · obtain ⟨_, _, modRun, ran⟩ := run_bind_ok ran
    cases modRun; cases ran
    exact ⟨prior, old.queueParentNotification (by assumption)⟩
  · first | cases ran | contradiction

set_option maxHeartbeats 1400000 in
theorem adoptChildren (k : KernelData) (children adopter) (old : Kept k) :
    Post Kept ((exitOp% adoptChildren) k children adopter) := by
  have own := old.reparentChildren children (some adopter) .unknown
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.adoptChildren))))
  repeat' first
    | (with_reducible refine postBind (prepared _ _ ?_) (fun val h => ?_) <;> try kernel_kept)
    | (with_reducible refine postBind (queued _ _ _ ?_) (fun val h => ?_) <;> try kernel_kept)
    | with_reducible apply selectChildKept
    | (with_reducible refine postBind (postLoop Kept _ _ _ ?_ (fun _ _ h => ?_)) (fun _ h => ?_) <;> try kernel_kept)
    | ancestor_step

theorem checkInit (k pid) : KeepsAct ((exitOp% checkInitExit) k pid) := KeepsAct.liftRequire _

set_option maxHeartbeats 1400000 in
theorem reparent (k : KernelData) (tid task) (old : Kept k) :
    Post Kept ((exitOp% reparent) k tid task) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.reparent))))
  repeat' first
    | (with_reducible refine postBind (passAncestors _ _ ?_) (fun _ h => ?_) <;> try kernel_kept)
    | (with_reducible refine postBind (initAdopter _ ?_) (fun val h => ?_) <;> try kernel_kept)
    | with_reducible apply checkInit
    | (apply adoptChildren; kernel_kept)
    | (with_reducible refine postBind (postLoop Kept _ _ _ ?_ (fun _ _ h => ?_)) (fun _ h => ?_) <;> try kernel_kept)
    | ancestor_step
end Low.IO
namespace Low.IO
open SocketKeep LinuxUserPrelude

theorem afterPost {α β} {P : α → Prop} {op : SysM α} {f : α → SysM β} (first : Post P op)
    (rest : ∀ a, P a → KeepsAct (f a)) : KeepsAct (op >>= f) := by
  intro ctx v last old ran
  obtain ⟨a, mid, head, tail⟩ := run_bind_ok ran
  obtain ⟨keep, good⟩ := first old head
  exact rest a good keep tail

theorem finish (k : KernelData) (pid status notify) (old : Kept k) :
    Post (fun r => Kept r.1) (liftM ((k.finishProcess pid status notify).mapError Stop.gap)) := by
  apply postLift
  rintro ⟨u, es⟩ h
  cases eq : k.finishProcess pid status notify with
  | error e => rw [eq] at h; cases h
  | ok v => rw [eq] at h; cases h; exact old.finishProcess eq

theorem releaseEmit (k : KernelData) (departed) (old : Kept k) :
    KeepsAct (do setReleased (← liftM ((k.releaseDeparted departed).mapError Stop.gap)) : SysM Unit) := by
  intro ctx val last prior ran
  cases h : k.releaseDeparted departed with
  | error err =>
    rw [h] at ran
    first | contradiction | cases ran
  | ok u =>
    rw [h] at ran
    cases ran
    exact released old h

/-- lean-x86: the release stage reads its kernel from a record update; release then
install it. -/
theorem releasedPost (k : KernelData) (departed) (old : Kept k) :
    Post Kept (liftM ((k.releaseDeparted departed).mapError Stop.gap)) := by
  apply postLift
  intro u h
  cases eq : k.releaseDeparted departed with
  | error e => rw [eq] at h; cases h
  | ok v => rw [eq] at h; cases h; exact released old eq

theorem setReleasedK (u : KernelData) (kept : Kept u) : KeepsAct (setReleased u) := by
  rintro _ _ _ _ ⟨⟩
  exact kept

theorem retired (k : KernelData) (tid : Tid) (pid : ProcessId) (old : Kept k) :
    Kept (if tid == pid.leaderTid then (k.retireSignalTarget pid tid).rememberLeader pid
      else k.retireSignalTarget pid tid) := by
  split
  · exact (old.retireSignalTarget pid tid).rememberLeader pid
  · exact old.retireSignalTarget pid tid

theorem store32 (a v) : KeepsAct (writeUser32 a v) := by
  intro ctx val last old ran
  exact old.same (Files.write_user32_frame a v ran).sockets (Walk.Quiets.write32 a v ran).processes

set_option maxHeartbeats 1000000 in
theorem advance (work clear) : KeepsAct (Exit.advance work clear) := by
  unfold Exit.advance
  refine KeepsAct.bind KeepsAct.current (fun tid => ?_)
  refine KeepsAct.bind (read Walk.Reads.task) (fun task => ?_)
  refine actGet _ (fun ctx saved => ?_)
  repeat' first
    | (with_reducible refine afterPost (reparent _ _ _ ?_) (fun _ h => ?_) <;>
        try (first
          | (apply retired; assumption)
          | exact Kept.same (retired ctx.kernel tid task.process saved) rfl rfl
          | exact Kept.same ((saved.retireSignalTarget task.process tid).rememberLeader task.process) rfl rfl
          | exact Kept.same (saved.retireSignalTarget task.process tid) rfl rfl))
    | (with_reducible refine afterPost (finish _ _ _ _ ?_) (fun _ h => ?_) <;> try assumption)
    | (apply releaseEmit; first | assumption | exact Kept.same saved rfl rfl)
    | (with_reducible refine afterPost (releasedPost _ _ ?_) (fun _ h => ?_) <;>
        try (first | assumption | exact Kept.same saved rfl rfl))
    | (apply setReleasedK; assumption)
    | (apply KeepsAct.setKernel; assumption)
    | (apply KeepsAct.modify; intro ctx old; assumption)
    | (apply sameUpdate <;> intro k <;> rfl)
    | with_reducible apply checkInit
    | with_reducible apply store32
    | with_reducible apply cleanup
    | io_step

theorem runStages (tid stages clear) : KeepsAct (Exit.runStages tid stages clear) := by
  unfold Exit.runStages
  repeat' first
    | (apply KeepsAct.setKernel; assumption)
    | with_reducible apply advance
    | with_reducible refine KeepsAct.forIn_list _ _ _ (fun _ _ => ?_)
    | io_step

theorem commitGroup (pid st) :
    KeepsAct ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid st) := by
  have members (xs : List (Tid × Task)) (k : KernelData) (status) (old : Kept k) :
      Kept (xs.foldl (fun u p => Exit.beginThread u p.1 p.2 status false) k) := by
    induction xs generalizing k with
    | nil => exact old
    | cons p rest ih => exact ih _ (beginThread _ _ _ _ _ old)
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.commitGroup))))
  repeat' first
    | (apply KeepsAct.setKernel; apply members; apply Kept.modifyProcess <;> first | assumption | (intro p; rfl))
    | io_step

theorem fatal (pid status) : Final (Exit.fatal pid status) := by
  unfold Exit.fatal
  repeat' first
    | with_reducible apply checkInit
    | with_reducible apply commitGroup
    | with_reducible apply runStages
    | with_reducible refine KeepsAct.forIn_list _ _ _ (fun _ _ => ?_)
    | (apply sameUpdate <;> intro k <;> rfl)
    | exact finalPure .exits ⟨fun _ _ => nofun, fun _ _ => nofun⟩
    | io_step
end Low.IO

namespace Low.IO
open SocketKeep LinuxUserPrelude

theorem required {α} (r : Recorded α) (fact) : KeepsAct (r.require fact) := KeepsAct.liftRequire _
theorem holds (r : Recorded Bool) (fact) : KeepsAct (r.requireHolds fact) := KeepsAct.liftRequire _

theorem prepare (target task signal code) : KeepsAct (SendSignal.prepare target task signal code) := by
  have discardStop (pid sig) : KeepsAct (SendSignal.discardInitStop pid sig) := by
    unfold SendSignal.discardInitStop
    repeat' first
      | (apply KeepsAct.setKernel; apply Kept.modifyProcess <;> first | assumption | (intro p; rfl))
      | io_step
    all_goals
      rename_i ctx saved
      apply KeepsAct.setKernel
      exact saved.modifyProcess pid (fun p => {p with sharedPending := p.sharedPending.filter (fun i => i.number != Signal.SIGCONT)}) (fun _ => rfl)
  unfold SendSignal.prepare SendSignal.action SendSignal.ignored SendSignal.queueEntry
  repeat' first
    | with_reducible exact read Low.readProcess
    | with_reducible apply discardStop
    | with_reducible apply required
    | io_step

theorem queue (tid info) : KeepsAct (SendSignal.queue tid info) := by
  unfold SendSignal.queue
  apply sameUpdate <;> intro k <;> rfl

theorem fileSizeSignal : KeepsAct SendSignal.sendFileSizeSignal := by
  unfold SendSignal.sendFileSizeSignal
  repeat' first | with_reducible apply queue | with_reducible apply prepare | io_step
end Low.IO
namespace Low.IO
open SocketKeep LinuxUserPrelude LinuxUser.Syscalls.Files
theorem limit (resource : Nat) : KeepsAct (resourceLimit resource) := by
  unfold resourceLimit
  repeat' first
    | with_reducible exact read Low.readProcess
    | with_reducible apply required
    | io_step

theorem writeError (error : Errno) : KeepsAct (WriteError.read error) := by
  unfold WriteError.read
  repeat' io_step

theorem immutable (call : String) (metadata : FileMetadata) : KeepsAct (immutableRefusal? call metadata) := by
  unfold immutableRefusal?
  repeat' first
    | with_reducible apply writeError
    | io_step

theorem beforeCeiling (metadata : FileMetadata) :
    KeepsAct (WriteError.readBeforeSizeCeiling metadata) := by
  unfold WriteError.readBeforeSizeCeiling
  repeat' first
    | with_reducible apply writeError
    | io_step

theorem beforeSeal (metadata : FileMetadata) (changes : Bool) :
    KeepsAct (WriteError.readBeforeSeal metadata changes) := by
  unfold WriteError.readBeforeSeal
  repeat' io_step

theorem atLimit (metadata : FileMetadata) : KeepsAct (WriteError.readAtFileSizeLimit metadata) := by
  unfold WriteError.readAtFileSizeLimit failAtFileSizeLimit
  repeat' first
    | with_reducible exact fileSizeSignal
    | with_reducible apply beforeCeiling
    | io_step

theorem limitRefusal (metadata : FileMetadata) (openFile : OpenFile) (limit : ResourceLimit)
    (position request : Nat) : KeepsAct (limitRefusal? metadata openFile limit position request) := by
  unfold limitRefusal?
  repeat' first
    | with_reducible apply atLimit
    | with_reducible apply beforeCeiling
    | io_step

theorem writeChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : WriteTransferContext) (metadata : FileMetadata)
    (regular : Option (WriteRegularContext k context)) :
    KeepsAct (writeTransferChoice call position k context metadata regular) := by
  unfold writeTransferChoice
  repeat' first
    | with_reducible apply holds
    | with_reducible apply writeError
    | io_step

/-- The refusals a regular-file write meets before its transfer. -/
theorem writeRefusal {k : KernelData} (saved : Kept k) (call : String)
    (metadata : FileMetadata) (credentials : Credentials) (file : FileId) (openFile : OpenFile)
    (limit : ResourceLimit) (seals : FileSeals) (size position request : Nat) (follows : Bool)
    (checkSource : Nat → SysM Unit) (source : ∀ n, KeepsAct (checkSource n)) :
    KeepsAct (writeRefusal? k call metadata credentials file openFile limit seals size position
      request follows checkSource) := by
  unfold writeRefusal?
  repeat' first
    | (apply effect; exact saved.same rfl rfl)
    | with_reducible apply (limitRefusal ..)
    | with_reducible apply (holds ..)
    | with_reducible apply (beforeSeal ..)
    | with_reducible apply (source _)
    | io_step


theorem written {k : KernelData} (prior : Kept k) (file pos bytes cred) :
    Kept ((k.writeFile file pos bytes).removeFilePrivileges file cred) := by
  have sync (u : KernelData) (f) (old : Kept u) : Kept (u.syncFile f) := by
    have eq := (privconst% ProvableZdr.Gate.Proof.Files.OpenTables ProvableZdr.Gate.Proof.Files.sync) u f
    exact old.same (congrArg (fun t => t.2.1) eq) (congrArg (fun t => t.2.2.2) eq)
  apply Kept.same (k := k.writeFile file pos bytes) _ rfl rfl
  unfold KernelData.writeFile
  repeat' first | exact prior | (apply sync; exact prior.same rfl rfl) | split
private theorem writeEffect {k : KernelData} (old : Kept k) {table : FileTable}
    (context : Write.FileTarget.Context k table) (choice : Write.FileTarget.Choice k context) :
    Kept (Write.effect k (.file context) choice).kernel := by
  unfold Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact old
    | exact old.same rfl rfl
    | exact written old _ _ _ context.credentials
    | split

set_option maxHeartbeats 2000000 in
/-- `write` on a regular file. -/
theorem writeFile {k : KernelData} {table : FileTable} (saved : Kept k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Final (Write.executeFile d space buffer count) := by
  unfold Write.executeFile WriteKnownContext.refusal? requireUnsealedWrite
  repeat' first
    | with_reducible apply finalMap
    | (apply effect; apply writeEffect saved)
    | (with_reducible apply writeRefusal saved; intro n; exact read (Walk.Reads.access ..))
    | with_reducible apply (deviceGap ..)
    | with_reducible apply (limit _)
    | with_reducible apply (limitRefusal ..)
    | with_reducible apply (writeChoice ..)
    | with_reducible apply (immutable ..)
    | with_reducible apply returns
    | io_step

private theorem writevChoice {k : KernelData} {table : FileTable}
    (context : Writev.FileTarget.Context k table) :
    KeepsAct (Writev.Choice.read k (.file context)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show KeepsAct (α := Writev.FileTarget.Choice k context) _
  repeat' first
    | with_reducible apply holds
    | with_reducible apply writeError
    | io_step

private theorem writevEffect {k : KernelData} (old : Kept k) {table : FileTable}
    (context : Writev.FileTarget.Context k table) (choice : Writev.FileTarget.Choice k context) :
    Kept (Writev.effect k (.file context) choice).kernel := by
  unfold Writev.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact old
    | exact old.same rfl rfl
    | exact written old _ _ _ context.credentials
    | split

set_option maxHeartbeats 2000000 in
/-- `writev` on a regular file. -/
theorem writevFile {k : KernelData} {table : FileTable} (saved : Kept k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    KeepsAct (Writev.executeFile d space vector count) := by
  unfold Writev.executeFile WriteIovecKnownContext.refusal? requireUnsealedWrite
  repeat' first
    | (apply effect; apply writevEffect saved)
    | (with_reducible apply writeRefusal saved; intro n; exact iovecsAccess ..)
    | with_reducible apply (deviceGap ..)
    | with_reducible apply (limit _)
    | with_reducible apply (limitRefusal ..)
    | with_reducible apply (writevChoice ..)
    | with_reducible apply (immutable ..)
    | io_step

end Low.IO

namespace Low.IO
open SocketKeep LinuxUserPrelude LinuxUser.Syscalls.Socket
theorem signal (target task sig code) : Final (Tkill.send target task sig code) := by
  unfold Tkill.send SendSignal.killCaller
  repeat' first | with_reducible apply fatal | with_reducible apply prepare
                | with_reducible apply queue | with_reducible apply returns | io_step

theorem carried {op} (safe : Final op) : KeepsAct op := fun old ran => (safe old ran).1

theorem readBuffers (buffers n fault) : KeepsAct (Syscalls.Files.readBuffers buffers n fault) := by
  unfold Syscalls.Files.readBuffers
  repeat' first | with_reducible refine KeepsAct.forIn_list _ _ _ (fun _ _ => ?_) | io_step

theorem notifyAfterWrite (id first) : KeepsAct ((privconst% LinuxUser.Syscalls.Pipe
    LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | io_step

set_option maxHeartbeats 1400000 in
theorem writePass (file opened id buffers count written first) : Final
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first) := by
  have disc : KeepsAct (discard readAnswer) := map (fun _ => PUnit.unit) KeepsAct.readAnswer
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible apply setPipe
    | with_reducible apply notifyAfterWrite
    | with_reducible apply notifyReaders
    | with_reducible apply readBuffers
    | with_reducible apply carried (signal _ _ _ _)
    | with_reducible exact disc
    | exact finalPure .exits ⟨fun _ _ => nofun, fun _ _ => nofun⟩
    | with_reducible apply returns
    | with_reducible refine KeepsAct.forIn_list _ _ _ (fun _ _ => ?_)
    | io_step

theorem pipeWrite (file opened id addr count) : Final (Pipe.write file opened id addr count) := by
  unfold Pipe.write
  repeat' first | with_reducible apply writePass | with_reducible apply returns | io_step

theorem pipeWritev (file opened id addr count) : Final (Pipe.vector file opened id addr count true) := by
  unfold Pipe.vector
  simp only [ite_true]
  repeat' first | with_reducible apply writePass | with_reducible apply returns | io_step

theorem postRange {β} (P : β → Prop) (r : Std.Legacy.Range) (s) (f : Nat → β → SysM (ForInStep β))
    (ok : P s) (body : ∀ i a, P a → Post (fun v => P v.value) (f i a)) : Post P (forIn r s f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact postLoop P _ s f ok body

theorem broken (n flags) : Final (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first
    | (refine postBind (P := Walk.NoRestore) (signal _ _ _ _) (fun x h => ?_))
    | (apply finalPure; assumption)
    | exact returns _
    | io_step

set_option maxHeartbeats 1400000 in
theorem vsockSend (iter) : Final (Vsock.send iter) := by
  have wait (i w) : Final ((privconst% LinuxUser.Syscalls.Socket.Vsock
      LinuxUser.Syscalls.Socket.Vsock.waitFor) i w) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
    unfold Stream.stopped
    repeat' first | with_reducible apply returns | io_step
  have gather (bs n) : KeepsAct (Message.gather bs n) := by
    have peek (n) : KeepsAct (peekAnswers n) := read (by unfold peekAnswers; repeat' reads_step)
    have disc : KeepsAct (discard readAnswer) := map (fun _ => PUnit.unit) KeepsAct.readAnswer
    have copied (bs n fault) : KeepsAct (discard (Syscalls.Files.readBuffers bs n fault)) :=
      map (fun _ => PUnit.unit) (readBuffers bs n fault)
    unfold Message.gather
    repeat' first
      | with_reducible apply readBuffers
      | with_reducible exact disc
      | with_reducible apply copied
      | with_reducible apply peek
      | io_step
  have emit (id out) : KeepsAct (LinuxUser.Syscalls.Socket.Network.emit id out) :=
    by rintro _ _ _ old ⟨⟩; exact old
  unfold Vsock.send
  unfold Stream.stopped
  repeat' first
    | with_reducible apply read (Walk.Reads.errors _)
    | with_reducible apply broken
    | with_reducible apply wait
    | (refine postBind (postRange Walk.EarlyOk _ _ _ (Walk.EarlyOk.none _) (fun _ _ h => ?_)) (fun _ h => ?_))
    | (apply postPure; exact Walk.EarlyOk.returns _ _)
    | (apply postPure; exact Walk.EarlyOk.none _)
    | (apply finalPure; exact (by assumption : Walk.EarlyOk _) _ (by assumption))
    | with_reducible apply vsockHeld
    | with_reducible apply vsockState
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply returns
    | with_reducible refine postAct ?_ (fun _ => ?_)
    | with_reducible apply postBranch
    | io_step

  all_goals first | exact returns _ | exact wait _ _

theorem socketSend (iter : SocketTransfer) (addressed) : Final (Transfer.send iter addressed) := by
  intro ctx last out old ran
  unfold Transfer.send at ran
  obtain ⟨⟨id,sock⟩, mid, found, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol old.1 found
  dsimp only at tail
  try simp only [kind] at tail
  refine (show Final _ from ?_) old tail
  repeat' first | with_reducible apply vsockSend | with_reducible apply returns | io_step

theorem socketWritev (file flags addr count) : Final (Transfer.vector file flags addr count true) := by
  unfold Transfer.vector
  simp only [ite_true]
  repeat' first | with_reducible apply socketSend | with_reducible apply returns | io_step

end Low.IO
namespace Low.IO
open SocketKeep LinuxUser.Syscalls.Files

theorem ttyChoice (nb req bound check) (run : ∀ n, KeepsAct (check n)) :
    KeepsAct (TtyWriteChoice.read nb req bound check) := by
  have attempt : KeepsAct TtyWriteAttemptChoice.read := by
    unfold TtyWriteAttemptChoice.read
    repeat' io_step
  have alloc (n) : KeepsAct (TtyWriteAllocationChoice.read n) := by
    unfold TtyWriteAllocationChoice.read
    repeat' io_step
  cases nb <;> unfold TtyWriteChoice.read <;>
    simp only [Bool.false_eq_true, dite_false, dite_true] <;>
    repeat' first | with_reducible exact attempt | with_reducible apply alloc | with_reducible apply run | io_step

theorem writeEventfd (file opened st buf n) : Final (Eventfd.write file opened st buf n) := by
  unfold Eventfd.write
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.writeCounter))))
  have raise (k : KernelData) (id file st) (old : Kept k) : Kept (k.raiseEventfdCounter id file st) := by
    unfold KernelData.raiseEventfdCounter KernelData.driverTakesEventfdWake KernelData.consumeEventfdCounter
    repeat' first | exact old | dsimp only | split
  unfold readUser64
  repeat' first
    | with_reducible apply read (Walk.Reads.readBytes ..)
    | (apply KeepsAct.modifyKernel; intro k old; apply raise; exact old)
    | with_reducible apply returns
    | io_step

theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : KeepsAct (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact KeepsAct.pure _

theorem writeTty {k table} (old : Kept k) (d : DescriptorContext k table) (id target a sp buf count) :
    Final (Write.executeTty d id target a sp buf count) := by
  have frame (ctx : Write.TtyTarget.Context k table) (ch : Write.TtyTarget.Choice k ctx) :
      Kept (Write.effect k (.tty ctx) ch).kernel := by
    unfold Write.effect
    dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.TtyTarget.effect))))
    repeat' first | exact old | split
  unfold Write.executeTty
  repeat' first
    | (with_reducible apply ttyChoice; intro n; exact read (Walk.Reads.access ..))
    | (apply effect; apply frame)
    | with_reducible apply finalMap
    | io_step

theorem writevTty {k table} (old : Kept k) (d : DescriptorContext k table) (id target a sp buf count) :
    KeepsAct (Writev.executeTty d id target a sp buf count) := by
  have frame (ctx : Writev.TtyTarget.Context k table) (ch : Writev.TtyTarget.Choice k ctx) :
      Kept (Writev.effect k (.tty ctx) ch).kernel := by
    unfold Writev.effect
    dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.TtyTarget.effect))))
    repeat' first | exact old | split
  unfold Writev.executeTty
  repeat' first
    | (with_reducible apply ttyChoice; intro n; exact iovecsAccess ..)
    | (apply effect; apply frame)
    | with_reducible apply finalMap
    | io_step

  all_goals rintro _ _ _ _ ⟨⟩

theorem writeTarget {k table} (old : Kept k) (d : DescriptorContext k table) (sp buf count access) :
    Final (FileOperations.write d sp buf count access) := by
  unfold FileOperations.write DriverFile.transferGap
  repeat' first
    | with_reducible apply writeFile old
    | with_reducible apply writeTty old
    | with_reducible apply pipeWrite
    | with_reducible apply socketSend
    | with_reducible apply writeEventfd
    | with_reducible apply driverWrite (by assumption)
    | with_reducible apply returns
    | with_reducible apply finalMap
    | io_step

theorem writeBody (args : Write.Arguments) : Final (Write.execute args) := by
  unfold Write.execute
  apply finalGet
  intro ctx old
  repeat' first
    | with_reducible apply writeTarget old
    | with_reducible apply read (Transfers.checkedWrite ..)
    | with_reducible apply returns
    | io_step

theorem writevTarget {k table} (old : Kept k) (d : DescriptorContext k table) (sp buf count access) :
    Final (FileOperations.writev d sp buf count access) := by
  unfold FileOperations.writev DriverFile.transferGap
  repeat' first
    | with_reducible apply writevFile old
    | with_reducible apply writevTty old
    | with_reducible apply pipeWritev
    | with_reducible apply socketWritev
    | with_reducible apply writeEventfd
    | with_reducible apply driverWrite (by assumption)
    | with_reducible apply returns
    | with_reducible apply finalMap
    | io_step

theorem writevBody (args : Writev.Arguments) : Final (Writev.execute args) := by
  unfold Writev.execute
  apply finalGet
  intro ctx old
  repeat' first
    | with_reducible apply writevTarget old
    | with_reducible apply read (Transfers.checkedWriteVector ..)
    | with_reducible apply returns
    | io_step
end Low.IO

namespace Low.IO.KvmIoctl
open SocketKeep LinuxUserPrelude

theorem description (fd) : KeepsAct (Syscalls.Files.openDescription? fd) := by
  unfold Syscalls.Files.openDescription?
  repeat' io_step

theorem scalar (n) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.scalarChoice) n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.scalarChoice))))
  repeat' io_step

theorem descriptor (target flags) {create} (ok : KeepsAct create) :
    KeepsAct (Syscalls.Files.createDescriptor target flags create) := by
  have reserved (t n c m) : KeepsAct (Syscalls.Files.DescriptorReservationChoice.read t n c m) := by
    unfold Syscalls.Files.DescriptorReservationChoice.read
    repeat' io_step
  unfold Syscalls.Files.createDescriptor
  repeat' first
    | exact ok
    | with_reducible apply reserved
    | with_reducible apply limit
    | (apply KeepsAct.setKernel; assumption)
    | io_step

theorem guestPage {k u : KernelData} {sid addr bytes}
    (ok : (privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.writeSpace) k sid addr bytes = some u)
    (old : Kept k) : Kept u := by
  revert ok
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.writeSpace))))
  intro ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨sp, _, backing, _, rfl⟩ := ok
  exact old.same (Files.cow_pages k sid addr bytes.length).sockets (Quiet.cow_pages k sid addr bytes.length).processes

theorem eventSignal (id n) : KeepsAct (modifyKernel fun k => k.signalEventfd id n) := by
  apply KeepsAct.modifyKernel
  intro k old
  unfold KernelData.signalEventfd KernelData.raiseEventfdCounter KernelData.driverTakesEventfdWake
    KernelData.consumeEventfdCounter
  repeat' first | exact old | dsimp only | split

theorem loopRange {β} (r : Std.Legacy.Range) (s) (f : Nat → β → SysM (ForInStep β))
    (body : ∀ i a, KeepsAct (f i a)) : KeepsAct (forIn r s f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact KeepsAct.forIn_list _ _ _ body

macro "kvm_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply Low.IO.KvmIoctl.descriptor
  | with_reducible apply Low.IO.KvmIoctl.description
  | with_reducible apply Low.IO.KvmIoctl.scalar
  | with_reducible apply Low.IO.KvmIoctl.eventSignal
  | with_reducible apply Low.IO.read (Walk.Reads.readBytes ..)
  | with_reducible apply Low.IO.copiedCount
  | with_reducible apply Low.IO.copyBytes
  | exact SocketKeep.KeepsAct.throw _
  | with_reducible apply Low.IO.required
  | with_reducible apply Low.IO.returns
  | with_reducible apply SocketKeep.KeepsAct.get
  | (apply SocketKeep.KeepsAct.setKernel; apply Low.IO.KvmIoctl.guestPage <;> assumption)
  | (apply SocketKeep.KeepsAct.setKernel; assumption)
  | (apply SocketKeep.KeepsAct.modify; intro ctx prior; exact prior)
  | (apply SocketKeep.KeepsAct.modifyKernel; intro k prior; exact prior)
  | with_reducible refine Low.IO.KvmIoctl.loopRange _ _ _ (fun _ _ => ?_)
  | with_reducible refine SocketKeep.KeepsAct.forIn_list _ _ _ (fun _ _ => ?_)
  | io_step)

end Low.IO.KvmIoctl
namespace Low.IO.KvmIoctl
open SocketKeep LinuxUserPrelude
attribute [local irreducible] LinuxUser.Kvm.runImageSize

theorem keepHostConfig : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.hostConfig)) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.hostConfig))))
  repeat' kvm_step

theorem keepOpaqueBytes (length) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.opaqueBytes) length) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.opaqueBytes))))
  repeat' kvm_step

theorem keepRequestValidityRead : KeepsAct (LinuxUser.Kvm.RequestValidity.read) := by
  unfold LinuxUser.Kvm.RequestValidity.read
  repeat' kvm_step

theorem keepTransientAllocationRead : KeepsAct (LinuxUser.Kvm.TransientAllocation.read) := by
  unfold LinuxUser.Kvm.TransientAllocation.read
  repeat' kvm_step

theorem keepOpaqueSetter (argument length) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.opaqueSetter) argument length) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.opaqueSetter))))
  repeat' first
    | with_reducible apply keepRequestValidityRead
    | with_reducible apply keepTransientAllocationRead
    | kvm_step

theorem keepSetSregsRipRead : KeepsAct (LinuxUser.Kvm.SetSregs.Rip.read) := by
  unfold LinuxUser.Kvm.SetSregs.Rip.read
  repeat' kvm_step

theorem keepSetSregs (id vcpu argument) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.setSregs) id vcpu argument) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.setSregs))))
  repeat' first
    | with_reducible apply keepRequestValidityRead
    | with_reducible apply keepTransientAllocationRead
    | with_reducible apply keepSetSregsRipRead
    | kvm_step

theorem keepOpaqueGetterChoiceRead (length) : KeepsAct (LinuxUser.Kvm.OpaqueGetter.Choice.read length) := by
  unfold LinuxUser.Kvm.OpaqueGetter.Choice.read
  repeat' first
    | with_reducible apply keepOpaqueBytes
    | kvm_step

theorem keepOpaqueGetter (argument length) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.opaqueGetter) argument length) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.opaqueGetter))))
  repeat' first
    | with_reducible apply keepOpaqueGetterChoiceRead
    | kvm_step

theorem keepOpaqueVcpuGetter (argument length) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.opaqueVcpuGetter) argument length) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.opaqueVcpuGetter))))
  repeat' first
    | with_reducible apply keepRequestValidityRead
    | with_reducible apply keepTransientAllocationRead
    | with_reducible apply keepOpaqueGetter
    | kvm_step

theorem keepCreateVmFailureChoiceRead (signalled) : KeepsAct (LinuxUser.Kvm.CreateVm.FailureChoice.read signalled) := by
  unfold LinuxUser.Kvm.CreateVm.FailureChoice.read
  repeat' kvm_step

theorem keepCreateVm (vmType) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.createVm) vmType) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.createVm))))
  repeat' first
    | with_reducible apply keepHostConfig
    | with_reducible apply keepCreateVmFailureChoiceRead
    | kvm_step

theorem keepGetSupportedCpuidCheckLeafZero (entries) : KeepsAct (LinuxUser.Kvm.GetSupportedCpuid.checkLeafZero entries) := by
  unfold LinuxUser.Kvm.GetSupportedCpuid.checkLeafZero
  repeat' kvm_step

theorem keepGetSupportedCpuidChoiceRead (capacity) : KeepsAct (LinuxUser.Kvm.GetSupportedCpuid.Choice.read capacity) := by
  unfold LinuxUser.Kvm.GetSupportedCpuid.Choice.read
  repeat' first
    | with_reducible apply keepGetSupportedCpuidCheckLeafZero
    | kvm_step

theorem keepGetSupportedCpuid (argument) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.getSupportedCpuid) argument) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.getSupportedCpuid))))
  repeat' first
    | with_reducible apply keepGetSupportedCpuidChoiceRead
    | kvm_step

theorem keepGetMsrIndexListChoiceRead (capacity) : KeepsAct (LinuxUser.Kvm.GetMsrIndexList.Choice.read capacity) := by
  unfold LinuxUser.Kvm.GetMsrIndexList.Choice.read
  repeat' kvm_step

theorem keepGetMsrIndexList (argument) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.getMsrIndexList) argument) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.getMsrIndexList))))
  repeat' first
    | with_reducible apply keepGetMsrIndexListChoiceRead
    | kvm_step

theorem keepCheckExtension (vm capability) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.checkExtension) vm capability) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.checkExtension))))
  repeat' first
    | with_reducible apply keepHostConfig
    | kvm_step

theorem keepExecuteSystem (request argument) : KeepsAct (LinuxUser.Kvm.executeSystem request argument) := by
  unfold LinuxUser.Kvm.executeSystem
  repeat' first
    | with_reducible apply keepCreateVm
    | with_reducible apply keepGetSupportedCpuid
    | with_reducible apply keepGetMsrIndexList
    | with_reducible apply keepCheckExtension
    | kvm_step

theorem keepSetUserMemoryRegionChoiceRead (change guestEnd) : KeepsAct (LinuxUser.Kvm.SetUserMemoryRegion.Choice.read change guestEnd) := by
  unfold LinuxUser.Kvm.SetUserMemoryRegion.Choice.read
  repeat' kvm_step

theorem keepSetUserMemoryRegion (vmId vm argument) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.setUserMemoryRegion) vmId vm argument) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.setUserMemoryRegion))))
  repeat' first
    | with_reducible apply keepSetUserMemoryRegionChoiceRead
    | kvm_step

theorem keepCreateVcpuApicAccessChoiceRead : KeepsAct (LinuxUser.Kvm.CreateVcpu.ApicAccessChoice.read) := by
  unfold LinuxUser.Kvm.CreateVcpu.ApicAccessChoice.read
  repeat' kvm_step

theorem keepMapApicAccess (vm apicAccess) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.mapApicAccess) vm apicAccess) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.mapApicAccess))))
  repeat' kvm_step

theorem keepInstallApicSlots (vm) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.installApicSlots) vm) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.installApicSlots))))
  repeat' first
    | with_reducible apply keepTransientAllocationRead
    | kvm_step

theorem keepCreateVcpu (vmId vm vcpuId) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.createVcpu) vmId vm vcpuId) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.createVcpu))))
  repeat' first
    | with_reducible apply keepHostConfig
    | with_reducible apply keepTransientAllocationRead
    | with_reducible apply keepCreateVcpuApicAccessChoiceRead
    | with_reducible apply keepMapApicAccess
    | with_reducible apply keepInstallApicSlots
    | kvm_step

theorem keepIoapicSupportRead : KeepsAct (LinuxUser.Kvm.IoapicSupport.read) := by
  unfold LinuxUser.Kvm.IoapicSupport.read
  repeat' kvm_step

theorem keepCreateIrqchipChoiceRead : KeepsAct (LinuxUser.Kvm.CreateIrqchip.Choice.read) := by
  unfold LinuxUser.Kvm.CreateIrqchip.Choice.read
  repeat' kvm_step

theorem keepCreateIrqchip (vmId vm) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.createIrqchip) vmId vm) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.createIrqchip))))
  repeat' first
    | with_reducible apply keepIoapicSupportRead
    | with_reducible apply keepCreateIrqchipChoiceRead
    | kvm_step

theorem keepCreatePit (vmId vm argument) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.createPit) vmId vm argument) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.createPit))))
  repeat' first
    | with_reducible apply keepTransientAllocationRead
    | with_reducible apply keepIoapicSupportRead
    | kvm_step

theorem keepRegisterIrqfd (vmId vm argument) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.registerIrqfd) vmId vm argument) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.registerIrqfd))))
  repeat' first
    | with_reducible apply keepTransientAllocationRead
    | kvm_step

theorem keepIoeventfdChoiceRead : KeepsAct (LinuxUser.Kvm.Ioeventfd.Choice.read) := by
  unfold LinuxUser.Kvm.Ioeventfd.Choice.read
  repeat' kvm_step

theorem keepIoeventfd (vmId argument) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.ioeventfd) vmId argument) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.ioeventfd))))
  repeat' first
    | with_reducible apply keepIoeventfdChoiceRead
    | kvm_step

theorem keepSetTssAddr (argument) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.setTssAddr) argument) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.setTssAddr))))
  repeat' kvm_step

theorem keepExecuteVm (vmId request argument) : KeepsAct (LinuxUser.Kvm.executeVm vmId request argument) := by
  unfold LinuxUser.Kvm.executeVm
  repeat' first
    | with_reducible apply keepCheckExtension
    | with_reducible apply keepSetUserMemoryRegion
    | with_reducible apply keepCreateVcpu
    | with_reducible apply keepCreateIrqchip
    | with_reducible apply keepCreatePit
    | with_reducible apply keepRegisterIrqfd
    | with_reducible apply keepIoeventfd
    | with_reducible apply keepSetTssAddr
    | kvm_step

theorem keepSetCpuidChoiceRead (count) : KeepsAct (LinuxUser.Kvm.SetCpuid.Choice.read count) := by
  unfold LinuxUser.Kvm.SetCpuid.Choice.read
  repeat' kvm_step

theorem keepSetMsrsProcessedRead (entries count) :
    KeepsAct (LinuxUser.Kvm.SetMsrs.Processed.read entries count) := by
  unfold LinuxUser.Kvm.SetMsrs.Processed.read
  repeat' kvm_step

theorem keepSetCpuid (argument) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.setCpuid) argument) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.setCpuid))))
  repeat' first
    | with_reducible apply keepSetCpuidChoiceRead
    | with_reducible apply keepRequestValidityRead
    | with_reducible apply keepTransientAllocationRead
    | kvm_step

theorem keepSetMsrs (argument) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.setMsrs) argument) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.setMsrs))))
  repeat' first
    | with_reducible apply keepSetMsrsProcessedRead
    | with_reducible apply keepTransientAllocationRead
    | kvm_step

theorem keepApplyGuestStore (tid vm address bytes) : KeepsAct (LinuxUser.Kvm.applyGuestStore tid vm address bytes) := by
  unfold LinuxUser.Kvm.applyGuestStore
  repeat' kvm_step

theorem keepRunRecoveryTaskChoiceRead : KeepsAct (LinuxUser.Kvm.Run.RecoveryTaskChoice.read) := by
  unfold LinuxUser.Kvm.Run.RecoveryTaskChoice.read
  repeat' kvm_step

theorem keepRunGuestStoreRead : KeepsAct (LinuxUser.Kvm.Run.GuestStore.read) := by
  unfold LinuxUser.Kvm.Run.GuestStore.read
  repeat' kvm_step

theorem keepRunIoeventfdSignalRead (vm) : KeepsAct (LinuxUser.Kvm.Run.IoeventfdSignal.read vm) := by
  unfold LinuxUser.Kvm.Run.IoeventfdSignal.read
  repeat' kvm_step

theorem keepRunReadImage (allowedFlags checkExit) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.Run.readImage) allowedFlags checkExit) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.Run.readImage))))
  repeat' kvm_step

theorem keepRunCompletionRead : KeepsAct (LinuxUser.Kvm.Run.Completion.read) := by
  unfold LinuxUser.Kvm.Run.Completion.read
  repeat' first
    | with_reducible apply keepRunReadImage
    | kvm_step

theorem keepRunEntryChoiceReadStores (count) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.Run.EntryChoice.readStores) count) := by
  induction count with
  | zero => exact KeepsAct.pure _
  | succ count ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.Run.EntryChoice.readStores))))
    repeat' first
      | with_reducible apply keepRunGuestStoreRead
      | with_reducible apply ih
      | kvm_step

theorem keepRunEntryChoiceReadSignals (vm count) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.Run.EntryChoice.readSignals) vm count) := by
  induction count with
  | zero => exact KeepsAct.pure _
  | succ count ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.Run.EntryChoice.readSignals))))
    repeat' first
      | with_reducible apply keepRunIoeventfdSignalRead
      | with_reducible apply ih
      | kvm_step

theorem keepRunEntryChoiceRead (vm invalidSyncFields wantsToRun signalled sregsValid dirtyRegs) : KeepsAct (LinuxUser.Kvm.Run.EntryChoice.read vm invalidSyncFields wantsToRun signalled sregsValid dirtyRegs) := by
  unfold LinuxUser.Kvm.Run.EntryChoice.read
  repeat' first
    | with_reducible apply keepRunCompletionRead
    | with_reducible apply keepRunEntryChoiceReadStores
    | with_reducible apply keepRunEntryChoiceReadSignals
    | kvm_step

theorem keepRunInitWakeRead (signalled) : KeepsAct (LinuxUser.Kvm.Run.InitWake.read signalled) := by
  unfold LinuxUser.Kvm.Run.InitWake.read
  repeat' first
    | with_reducible apply keepRunReadImage
    | kvm_step

theorem keepApplyGuestStores (tid vm stores) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.applyGuestStores) tid vm stores) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.applyGuestStores))))
  repeat' first
    | with_reducible apply keepApplyGuestStore
    | kvm_step

theorem keepApplyIoeventfdSignal (signal) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.applyIoeventfdSignal) signal) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.applyIoeventfdSignal))))
  repeat' kvm_step

theorem keepReadRun (vcpu) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.readRun) vcpu) := by
  rintro _ _ _ old ⟨⟩
  exact old

theorem keepWriteRun (vcpu bytes) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.writeRun) vcpu bytes) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.writeRun))))
  repeat' kvm_step

theorem keepComplete (vcpu completion) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.complete) vcpu completion) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.complete))))
  repeat' first
    | with_reducible apply keepReadRun
    | with_reducible apply keepWriteRun
    | kvm_step

theorem keepWakeFromInitWait (id vcpu wake) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.wakeFromInitWait) id vcpu wake) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.wakeFromInitWait))))
  repeat' first
    | with_reducible apply keepReadRun
    | with_reducible apply keepWriteRun
    | kvm_step

theorem keepRunAwaitingInit (id vcpu signalled) : Final ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.runAwaitingInit) id vcpu signalled) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.runAwaitingInit))))
  repeat' first
    | with_reducible apply keepRunReadImage
    | with_reducible apply keepRunInitWakeRead
    | with_reducible apply keepReadRun
    | with_reducible apply keepWriteRun
    | with_reducible apply keepWakeFromInitWait
    | kvm_step

theorem keepRunVcpu (id vcpu vm) : Final ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.runVcpu) id vcpu vm) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.runVcpu))))
  repeat' first
    | with_reducible apply keepRunRecoveryTaskChoiceRead
    | with_reducible apply keepRunEntryChoiceRead
    | with_reducible apply keepApplyGuestStores
    | with_reducible apply keepApplyIoeventfdSignal
    | with_reducible apply keepReadRun
    | with_reducible apply keepWriteRun
    | with_reducible apply keepComplete
    | with_reducible apply keepRunAwaitingInit
    | kvm_step

theorem keepExecuteVcpuRequest (id vcpu vm request argument) : KeepsAct ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.executeVcpuRequest) id vcpu vm request argument) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.executeVcpuRequest))))
  repeat' first
    | with_reducible apply keepOpaqueSetter
    | with_reducible apply keepSetSregs
    | with_reducible apply keepOpaqueVcpuGetter
    | with_reducible apply keepSetCpuid
    | with_reducible apply keepSetMsrs
    | kvm_step

theorem keepExecuteVcpu (id request argument) : Final (LinuxUser.Kvm.executeVcpu id request argument) := by
  unfold LinuxUser.Kvm.executeVcpu
  repeat' first
    | with_reducible apply keepRunVcpu
    | with_reducible apply keepExecuteVcpuRequest
    | kvm_step
end Low.IO.KvmIoctl
namespace Low.IO
open SocketKeep LinuxUserPrelude

theorem nsmChoice (capacity) : KeepsAct (Nsm.Choice.read capacity) := by
  unfold Nsm.Choice.read
  repeat' io_step

theorem ioctlNsm (cmd addr) : KeepsAct (Nsm.ioctl cmd addr) := by
  unfold Nsm.ioctl
  repeat' first
    | with_reducible apply nsmChoice
    | with_reducible apply read (Walk.Reads.readBytes ..)
    | with_reducible apply copyBytes
    | (apply sameUpdate <;> intro k <;> rfl)
    | io_step

theorem ioctlWinsize (arg) : KeepsAct (Ioctl.Winsize.execute arg) := by
  unfold Ioctl.Winsize.execute Ioctl.Winsize.Choice.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Ioctl.Winsize `LinuxUser.Syscalls.Ioctl.Winsize.Choice.readField))))
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Ioctl.Winsize `LinuxUser.Syscalls.Ioctl.Winsize.Choice.fieldOf))))
  repeat' first | with_reducible apply copiedCount | io_step

theorem ioctlTcgets (id arg) : KeepsAct (Ioctl.Termios.tcgets id arg) := by
  have ignored {α} (r : Recorded α) (fact) : KeepsAct (discard (r.require fact)) :=
    map (fun _ => PUnit.unit) (required r fact)
  unfold Ioctl.Termios.tcgets
  repeat' first | with_reducible apply ignored | with_reducible apply required | with_reducible apply copyBytes | io_step

theorem ioctlTcsets (id arg) : KeepsAct (Ioctl.Termios.tcsets id arg) := by
  unfold Ioctl.Termios.tcsets
  repeat' first
    | with_reducible apply read (Walk.Reads.readBytes ..)
    | with_reducible apply required
    | (apply sameUpdate <;> intro k <;> rfl)
    | io_step

end Low.IO
namespace Low.IO
open SocketKeep LinuxUser.Syscalls.Files

theorem driverIoctl (file : DriverFile) (opened req arg) : Final (file.ioctl opened req arg) := by
  unfold DriverFile.ioctl
  repeat' first
    | with_reducible apply KvmIoctl.keepExecuteVcpu
    | with_reducible apply finalMap
    | with_reducible apply ioctlNsm
    | with_reducible apply KvmIoctl.keepExecuteSystem
    | with_reducible apply KvmIoctl.keepExecuteVm
    | with_reducible apply returns
    | io_step

theorem ioctlTarget {k table} (d : DescriptorContext k table) (req arg) :
    Final (FileOperations.ioctl d req arg) := by
  unfold FileOperations.ioctl
  repeat' first
    | with_reducible apply driverIoctl
    | with_reducible apply ioctlWinsize
    | with_reducible apply ioctlTcgets
    | with_reducible apply ioctlTcsets
    | with_reducible apply returns
    | io_step

theorem ioctlBody (args : Ioctl.Arguments) : Final (Ioctl.execute args) := by
  unfold Ioctl.execute
  repeat' first | with_reducible apply ioctlTarget | with_reducible apply returns | io_step
end Low.IO

end ProvableZdr.Gate.Proof.SocketReply
