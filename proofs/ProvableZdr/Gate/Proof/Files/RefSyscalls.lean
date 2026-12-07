import ProvableZdr.Gate.Proof.Files.RefResume
import ProvableZdr.Gate.LinuxLemmas.ExecvePeers

/-! # Syscall-level metadata and default-action preservation for `gateReplyNumbers`

Proves `RefKept` and `NoRestore` for all 29 non-`Open` syscalls in
`gateReplyNumbers` (the 30th, `Open` = 2, is handled separately in `MetadataEdge.lean` via
`MetadataOpen`, `ChildOpenMetadata`, and `OpenTables`). -/

namespace ProvableZdr.Gate.Proof.Files.Ref
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-! ## Section 1: Pure `RefKept` helpers and shared `SysM` action lemmas -/

theorem RefKept.writeIovecBytes (bs : List Files.Iovec) :
    ∀ {k u : KernelData} {bytes : List UInt8},
      Files.writeIovecBytes k bs bytes = some u → RefKept k u := by
  induction bs with
  | nil => intro k u bytes h; cases h; exact RefKept.refl _
  | cons b rest ih =>
    intro k u bytes h
    cases bytes with
    | nil => cases h; exact RefKept.refl _
    | cons x xs =>
      unfold Files.writeIovecBytes at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨mid, hcopy, hrest⟩ := h
      exact (RefKept.copyToUser hcopy).trans (ih hrest)

theorem RefKept.modifyTty (k : KernelData) (id : TtyId) (f : Tty → Tty) :
    RefKept k (k.modifyTty id f) := RefKept.of_fields

namespace RefWalk

private theorem Action.ite {α : Type} {c : Prop} [Decidable c] {y n : SysM α}
    (hy : Action y) (hn : Action n) : Action (if c then y else n) :=
  Action.branch c y n hy hn

private theorem Action.dbranch {α : Type} {c : Prop} [Decidable c] {y : c → SysM α} {n : ¬c → SysM α}
    (hy : ∀ h, Action (y h)) (hn : ∀ h, Action (n h)) : Action (if h : c then y h else n h) := by
  split
  · exact hy _
  · exact hn _

private theorem Action.discard {α : Type} {op : SysM α} (h : Action op) : Action (discard op) :=
  Action.mapConst () h

private theorem From.ite {k : KernelData} {α : Type} {c : Prop} [Decidable c] {y n : SysM α}
    (hy : From k y) (hn : From k n) : From k (if c then y else n) :=
  From.branch c y n hy hn

private theorem Ends.ite {k : KernelData} {c : Prop} [Decidable c] {y n : SysM Outcome}
    (hy : Ends k y) (hn : Ends k n) : Ends k (if c then y else n) :=
  Ends.branch c y n hy hn

/-! lean-x86 reads ahead without consuming (`peekAnswer?`, `peekError?`, `answerAhead`),
and `SendSignal.queueEntry` reads its allocation through `QueueAllocation.read`. -/

private theorem Action.peekAnswerM : Action peekAnswer? := by
  unfold peekAnswer?; repeat' ref_step

private theorem Action.peekErrorM : Action peekError? := by
  unfold peekError?
  repeat' first | with_reducible exact Action.peekAnswerM | ref_step

private theorem Action.answerAheadM (a : Answer) : Action (answerAhead a) := by
  unfold answerAhead; repeat' ref_step

private theorem Action.noAnswerLeftM : Action noAnswerLeft := by
  unfold noAnswerLeft; repeat' ref_step

private theorem Action.readLeadingErrorM (takes : Errno → Prop) [DecidablePred takes] (strict : Bool) :
    Action (readLeadingError? takes strict) := by
  unfold readLeadingError?
  repeat' first
    | with_reducible exact Action.peekErrorM
    | ((with_reducible apply Action.dbranch); all_goals intro _)
    | with_reducible apply Action.discard
    | ref_step

private theorem Action.queueAllocationM : Action SendSignal.QueueAllocation.read := by
  unfold SendSignal.QueueAllocation.read
  repeat' first | with_reducible apply Action.succeeds | ref_step

/-- Reading several answers changes no kernel state. -/
private theorem Action.readAnswersM (count : Nat) : Action (readAnswers count) := by
  intro ctx last value ran
  unfold readAnswers at ran
  obtain ⟨c, mid, left, right⟩ := run_bind_ok ran
  cases left
  dsimp only at right
  split at right
  · first
      | cases right
      | (obtain ⟨_, _, bad, _⟩ := run_bind_ok right; cases bad)
  · first
      | (cases right; exact RefKept.refl _)
      | (obtain ⟨_, _, setRun, right⟩ := run_bind_ok right
         obtain ⟨_, _, setRun', right⟩ := run_bind_ok right
         cases setRun; cases setRun'; cases right; exact RefKept.refl _)

/-- A `List.mapM` whose every step keeps the metadata keeps it. -/
private theorem Action.mapMM {α β : Type} {f : α → SysM β} (body : ∀ a, Action (f a)) :
    ∀ xs : List α, Action (xs.mapM f)
  | [] => by rw [List.mapM_nil]; exact Action.ret _
  | a :: xs => by
    rw [List.mapM_cons]
    exact Action.bind (body a) fun _ => Action.bind (Action.mapMM body xs) fun _ => Action.ret _

/-- One step of a reply-reading `Choice.read`. -/
local macro "choice_step" : tactic => `(tactic| first
  | ((with_reducible apply Action.dbranch); all_goals intro _)
  | with_reducible exact Action.peekErrorM
  | with_reducible exact Action.peekAnswerM
  | with_reducible apply Action.answerAheadM
  | with_reducible exact Action.noAnswerLeftM
  | with_reducible apply Action.readLeadingErrorM
  | with_reducible exact Action.queueAllocationM
  | with_reducible apply Action.errors
  | with_reducible apply Action.succeeds
  | with_reducible apply Action.discard
  | rref_step)

private theorem Ends.seq_pure {k : KernelData} {α : Type} {a : α} {f : α → SysM Outcome}
    (h : Ends k (f a)) : Ends k ((pure a : SysM α) >>= f) := by
  intro ctx last out prior ran
  obtain ⟨_, _, r1, r2⟩ := run_bind_ok ran
  cases r1; exact h prior r2

private theorem Ends.seq_stop {k : KernelData} {α : Type} (err : Stop) (f : α → SysM Outcome) :
    Ends k ((throw err : SysM α) >>= f) :=
  Ends.of_yields (Yields.bind_stop err f)

private theorem From.seq_lift_ok {k : KernelData} {α β : Type} {a : α} {f : α → SysM β}
    (h : From k (f a)) : From k ((liftM (Except.ok a : Except Stop α) : SysM α) >>= f) := by
  intro ctx last v prior ran
  obtain ⟨_, _, r1, r2⟩ := run_bind_ok ran
  cases r1; exact h prior r2

theorem Action.fsContext : Action getFsContext := by
  unfold getFsContext; repeat' ref_step

theorem Action.entryContext : Action getEntryContext := by
  unfold getEntryContext; exact Action.bind Action.entry fun _ => Action.ret _

theorem Action.modifyEntryContext (f : Machine.ThreadContext → Except Stop Machine.ThreadContext) :
    Action (Syscalls.modifyEntryContext f) := by
  unfold Syscalls.modifyEntryContext
  exact Action.bind Action.entryContext fun _ =>
    Action.bind (Action.liftM_except _) fun _ => Action.modifyCurrentTask _

theorem Action.requireThat {α : Type} (r : Recorded α) (p : α → Bool) (f : MissingFact) :
    Action (r.requireThat p f) := by
  unfold Recorded.requireThat; exact Action.liftRequire _

theorem Action.checkUserString (addr len : Nat) : Action (Syscalls.checkUserString addr len) := by
  have hsg (t : Task) (acc : AddressSpace.Access) (a l : Nat) :
      Action ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor) t acc a l) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
    repeat' first
      | with_reducible apply Action.succeeds
      | (rintro _ _ _ ⟨⟩; exact RefKept.refl _)
      | rref_step
  have haccFor (t : Task) (acc : AddressSpace.Access) (a l : Nat) :
      Action (checkUserAccessFor t acc a l) := by
    unfold checkUserAccessFor
    repeat' first | with_reducible apply hsg | rref_step
  unfold Syscalls.checkUserString
  repeat' first
    | with_reducible apply Action.access
    | with_reducible apply haccFor
    | with_reducible apply hsg
    | rref_step

theorem Action.putUser (addr val : BitVec 64) : Action (Syscalls.putUser addr val) := by
  unfold Syscalls.putUser
  refine Action.bind (Action.access .write _ _) fun _ => ?_
  refine From.action fun k => From.getContext _ fun ctx hk => ?_
  cases hc : ctx.kernel.copyToUser addr.toNat _ with
  | none =>
    dsimp only
    exact From.of_action (Action.bind (Action.failStore _ _) fun _ => Action.ret false)
  | some next =>
    dsimp only
    exact From.seq (From.set (hk.trans (RefKept.copyToUser hc))) fun _ => From.of_action (Action.ret true)

theorem Action.deviceNodeGap {α : Type} (call : String) : Action (Files.deviceNodeGap call : SysM α) :=
  Action.stop _

theorem Action.gapOnDirectTransfer {k : KernelData} {t : FileTable} (call : String)
    (file : Files.FileContext k t) : Action (Files.gapOnDirectTransfer call file) := by
  unfold Files.gapOnDirectTransfer; repeat' rref_step

theorem Action.gapOnDeviceNodeOrDevtmpfsFile (call : String) (md : FileMetadata) :
    Action (Files.gapOnDeviceNodeOrDevtmpfsFile call md) := by
  unfold Files.gapOnDeviceNodeOrDevtmpfsFile
  repeat' first | with_reducible apply Action.deviceNodeGap | rref_step

theorem Action.transferSupport {k : KernelData} {t : FileTable} (call : String)
    (d : Files.DescriptorContext k t) (field : OpenTarget.Properties → TransferSupport) :
    Action (Files.transferSupport call d field) := by
  unfold Files.transferSupport; repeat' ref_step

theorem Action.checkRead {k : KernelData} {t : FileTable} (call : String)
    (d : Files.DescriptorContext k t) (buf cnt : Nat) :
    Action (Files.checkRead call d buf cnt) := by
  unfold Files.checkRead
  repeat' first | with_reducible apply Action.transferSupport | ref_step

theorem Action.checkWrite {k : KernelData} {t : FileTable} (call : String)
    (d : Files.DescriptorContext k t) (buf cnt : Nat) :
    Action (Files.checkWrite call d buf cnt) := by
  unfold Files.checkWrite
  repeat' first | with_reducible apply Action.transferSupport | ref_step

theorem Action.checkReadVector {k : KernelData} {t : FileTable} (call : String)
    (d : Files.DescriptorContext k t) : Action (Files.checkReadVector call d) := by
  unfold Files.checkReadVector
  repeat' first | with_reducible apply Action.transferSupport | ref_step

theorem Action.checkWriteVector {k : KernelData} {t : FileTable} (call : String)
    (d : Files.DescriptorContext k t) : Action (Files.checkWriteVector call d) := by
  unfold Files.checkWriteVector
  repeat' first | with_reducible apply Action.transferSupport | ref_step

theorem Action.copyPathAllocation : Action Files.CopyPathAllocation.read := by
  unfold Files.CopyPathAllocation.read; repeat' first | with_reducible exact Action.peekErrorM | with_reducible exact Action.peekAnswerM | with_reducible apply Action.answerAheadM | ref_step

theorem Action.rangeChoice (lim : Nat) (p : Errno → Bool) :
    Action (Memory.RangeChoice.read lim p) := by
  unfold Memory.RangeChoice.read; repeat' ref_step

theorem Action.readTransferChoice (call : String) (pos : Files.TransferPosition)
    (k : KernelData) (ctx : Files.ReadTransferContext)
    (reg : Option (Files.ReadRegularContext k ctx)) :
    Action (Files.readTransferChoice call pos k ctx reg) := by
  unfold Files.readTransferChoice; repeat' ref_step

theorem Action.writeErrorRead (e : Errno) : Action (Files.WriteError.read e) := by
  unfold Files.WriteError.read; repeat' ref_step

theorem Action.writeErrorBeforeCeiling (md : FileMetadata) :
    Action (Files.WriteError.readBeforeSizeCeiling md) := by
  unfold Files.WriteError.readBeforeSizeCeiling
  repeat' first | with_reducible apply Action.writeErrorRead | with_reducible exact Action.peekErrorM | with_reducible exact Action.peekAnswerM | with_reducible apply Action.answerAheadM | ref_step

theorem Action.writeErrorBeforeSeal (md : FileMetadata) (ch : Bool) :
    Action (Files.WriteError.readBeforeSeal md ch) := by
  unfold Files.WriteError.readBeforeSeal; repeat' first | with_reducible exact Action.peekErrorM | with_reducible exact Action.peekAnswerM | with_reducible apply Action.answerAheadM | ref_step

theorem Action.failAtFileSizeLimit : Action Files.failAtFileSizeLimit := by
  unfold Files.failAtFileSizeLimit
  exact Action.bind Action.sendFileSizeSignal fun _ => Action.ret _

theorem Action.writeErrorAtLimit (md : FileMetadata) :
    Action (Files.WriteError.readAtFileSizeLimit md) := by
  unfold Files.WriteError.readAtFileSizeLimit
  repeat' first
    | with_reducible exact Action.failAtFileSizeLimit
    | with_reducible apply Action.writeErrorBeforeCeiling
    | with_reducible exact Action.peekErrorM | with_reducible exact Action.peekAnswerM | with_reducible apply Action.answerAheadM
    | ref_step

theorem Action.immutableRefusalM (call : String) (md : FileMetadata) :
    Action (Files.immutableRefusal? call md) := by
  unfold Files.immutableRefusal?
  repeat' first
    | with_reducible apply Action.writeErrorRead
    | with_reducible exact Action.peekAnswerM
    | rref_step

theorem Action.limitRefusal? (md : FileMetadata) (f : OpenFile) (lim : ResourceLimit) (pos req : Nat) :
    Action (Files.limitRefusal? md f lim pos req) := by
  unfold Files.limitRefusal?
  repeat' first
    | with_reducible apply Action.writeErrorAtLimit
    | with_reducible apply Action.writeErrorBeforeCeiling
    | ref_step

theorem Action.requireUnsealedWrite (call : String) (seals : FileSeals) :
    Action (Files.requireUnsealedWrite call seals) := by
  unfold Files.requireUnsealedWrite; repeat' ref_step

theorem Action.ttyWriteAttempt : Action Files.TtyWriteAttemptChoice.read := by
  unfold Files.TtyWriteAttemptChoice.read; repeat' first | with_reducible exact Action.peekErrorM | with_reducible exact Action.peekAnswerM | with_reducible apply Action.answerAheadM | ref_step

theorem Action.ttyWriteAlloc (cnt : Nat) : Action (Files.TtyWriteAllocationChoice.read cnt) := by
  unfold Files.TtyWriteAllocationChoice.read; repeat' first | with_reducible exact Action.peekErrorM | with_reducible exact Action.peekAnswerM | with_reducible apply Action.answerAheadM | ref_step

theorem Action.ttyWriteChoice (nb : Bool) (req bnd : Nat) (chk : Nat → SysM Unit)
    (hchk : ∀ n, Action (chk n)) :
    Action (Files.TtyWriteChoice.read nb req bnd chk) := by
  unfold Files.TtyWriteChoice.read
  repeat' first
    | with_reducible exact Action.ttyWriteAttempt
    | with_reducible apply Action.ttyWriteAlloc
    | with_reducible apply Action.answerAheadM
    | ((with_reducible apply Action.dbranch); all_goals intro _)
    | with_reducible apply hchk
    | rref_step

theorem Action.writeTransferChoice (call : String) (pos : Files.TransferPosition)
    (k : KernelData) (ctx : Files.WriteTransferContext) (md : FileMetadata)
    (reg : Option (Files.WriteRegularContext k ctx)) :
    Action (Files.writeTransferChoice call pos k ctx md reg) := by
  unfold Files.writeTransferChoice
  repeat' first
    | with_reducible apply Action.requireHolds
    | with_reducible apply Action.writeErrorRead
    | ((with_reducible apply Action.dbranch); all_goals intro _)
    | rref_step

theorem Action.writevChoiceRead {t : FileTable} (k : KernelData) (ctx : Files.Writev.Context k t) :
    Action (Files.Writev.Choice.read k ctx) := by
  cases ctx with
  | file fc =>
    unfold Files.Writev.Choice.read Files.Writev.FileTarget.Choice.read Files.Writev.Choice Files.Writev.FileTarget.Choice
    repeat' first
      | with_reducible apply Action.requireHolds
      | with_reducible apply Action.writeErrorRead
      | ((with_reducible apply Action.dbranch); all_goals intro _)
      | rref_step
  | tty tc =>
    unfold Files.Writev.Choice.read
    exact Action.ttyWriteChoice _ _ _ _ (fun _ => Action.ret ())


theorem From.applyEffect {k : KernelData} (eff : Syscalls.Effect) (hm : RefKept k eff.kernel) :
    From k (Syscalls.applyEffect eff) := by
  unfold Syscalls.applyEffect
  exact From.seq (From.set hm) fun _ => From.of_action (Action.ret _)

theorem Action.sendSignalDiscardInitStop (pid : ProcessId) (sig : Nat) :
    Action (SendSignal.discardInitStop pid sig) := by
  apply From.action; intro k
  unfold SendSignal.discardInitStop
  apply From.ite
  · exact From.of_action (Action.ret false)
  · apply From.getContext; intro ctx hk
    peel_jp
    apply From.ite
    · exact From.of_action (Action.ret false)
    · repeat' peel_jp
      have hmp := RefKept.modifyProcess ctx.kernel pid
        (fun p => { p with sharedPending := p.sharedPending.filter fun i => i.number != Signal.SIGCONT })
        (fun _ => rfl)
      with_reducible apply From.seq
      · exact From.set ((hk.trans hmp).trans (by ref_frame))
      · intro _; exact From.of_action (Action.ret true)

theorem Action.sendSignalAction (g : Process) (sig : Nat) : Action (SendSignal.action g sig) := by
  unfold SendSignal.action; repeat' ref_step

theorem Action.sendSignalIgnored (k : KernelData) (pid : ProcessId) (blk : Bool)
    (act : Signal.Action) (sig : Nat) : Action (SendSignal.ignored k pid blk act sig) := by
  unfold SendSignal.ignored
  repeat' first | with_reducible apply Action.require | ref_step

theorem Action.sendSignalQueueEntry (sender : Task) (tgid : ProcessId) (target : Process)
    (recv : UserId) (sig : Nat) (code : BitVec 32) :
    Action (SendSignal.queueEntry sender tgid target recv sig code) := by
  unfold SendSignal.queueEntry
  repeat' first | with_reducible apply Action.succeeds | with_reducible exact Action.queueAllocationM | ref_step

/-! ## Section 2: The 17 `Handler.returning` syscalls -/

theorem Action.close (args : Files.Close.Arguments) : Action (Files.Close.execute args) := by
  rw [Files.Close.execute_eq]
  unfold Files.Close.executeE
  refine From.action fun k => From.getContext _ fun ctx hk => ?_
  refine From.seq (From.of_action Action.table) fun table => ?_
  refine From.seq (From.of_action (Action.descriptorContext? ctx.kernel table _)) fun md => ?_
  cases md with
  | none => exact From.of_action (Action.ret _)
  | some d =>
    dsimp only
    refine From.seq (From.of_action Action.task) fun caller => ?_
    split
    · exact From.seq_stop _ _
    · have hread : Action Files.Close.Choice.read := by
        unfold Files.Close.Choice.read; repeat' rref_step
      with_reducible apply From.seq (From.of_action hread)
      intro ch
      cases heff : Files.Close.effectE ctx.kernel caller d ch with
      | error e =>
        try dsimp only
        intro c0 last v _ ran
        obtain ⟨_, _, r1, _⟩ := run_bind_ok ran
        cases r1
      | ok pair =>
        obtain ⟨res, evs⟩ := pair
        have hres : RefKept ctx.kernel res.kernel := by
          unfold Files.Close.effectE at heff
          obtain ⟨⟨u, es⟩, hrel, htail⟩ := except_bind_ok heff
          cases ch; cases htail
          exact RefKept.trans (by ref_frame) (RefKept.releaseOpenFileChecked hrel)
        try dsimp only
        with_reducible apply From.seq_lift_ok
        try dsimp only
        with_reducible apply From.seq (From.of_action (Action.modifyEvents (· ++ evs)))
        intro _
        (with_reducible apply From.applyEffect)
        exact hk.trans hres

private theorem Action.lseekChoiceRead {t : FileTable} (k : KernelData)
    (sc : Files.Lseek.SearchContext k t) (w : Files.Lseek.SearchWhence) :
    Action (Files.Lseek.Choice.read k sc w) := by
  cases w with
  | data =>
    unfold Files.Lseek.Choice.read
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readData))))
    repeat' ref_step
  | hole =>
    unfold Files.Lseek.Choice.read
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readHole))))
    repeat' ref_step

private theorem RefKept.lseekEffect {t : FileTable} (k : KernelData)
    (sc : Files.Lseek.SearchContext k t) {w} (ch : Files.Lseek.Choice k sc w) :
    RefKept k (Files.Lseek.effect k sc ch).kernel := by
  cases ch <;> unfold Files.Lseek.effect <;>
    (try run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekResult))))) <;>
    (try dsimp only) <;> ref_frame

theorem Action.lseek (args : Files.Lseek.Arguments) : Action (Files.Lseek.execute args) := by
  unfold Files.Lseek.execute
  refine From.action fun k => From.getContext _ fun ctx hk => ?_
  refine From.seq (From.of_action Action.table) fun table => ?_
  refine From.seq (From.of_action (Action.descriptorContext? ctx.kernel table _)) fun md => ?_
  cases md with
  | none => exact From.of_action (Action.ret _)
  | some d =>
    refine From.ite (From.of_action (Action.ret _)) ?_
    refine From.ite (From.of_action (Action.ret _)) ?_
    cases hroute : Files.FileOperations.llseekRoute d with
    | error _ => dsimp only; exact From.of_action (Action.ret _)
    | gap _ => dsimp only; exact From.of_action (Action.stop _)
    | method m =>
      dsimp only
      have hm : Action m := by
        unfold Files.FileOperations.llseekRoute at hroute
        cases ht : d.openFile.target <;> simp only [ht] at hroute <;> try cases hroute
        all_goals first
          | (split at hroute <;> cases hroute)
          | (rename_i df; cases df <;> unfold DriverFile.llseek <;>
               first | exact Action.ret _ | exact Action.stop _)
      with_reducible apply From.seq (From.of_action hm)
      intro _
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekResult))))
      (with_reducible apply From.applyEffect)
      exact hk.trans (by ref_frame)
    | file =>
      dsimp only
      cases hfc : Files.fileContext? ctx.kernel d with
      | none => dsimp only; exact From.of_action (Action.stop _)
      | some fc =>
        dsimp only
        refine From.seq (From.of_action (Action.gapOnDeviceNodeOrDevtmpfsFile _ _)) fun _ => ?_
        have hbasic (b : MaxBytesBounds) (base : Nat) (disp : Int) :
            From k ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekBasic)
              ctx.kernel d b base disp) := by
          run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
            `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekBasic))))
          split
          · exact From.applyEffect _ hk
          · split
            · exact From.of_action (Action.stop _)
            · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
                `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekResult))))
              exact From.applyEffect _ (hk.trans (by ref_frame))
        have hsearch (w : Files.Lseek.SearchWhence) :
            From k ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.executeSearch)
              ctx.kernel fc args w) := by
          run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
            `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.executeSearch))))
          refine From.ite (From.of_action (Action.ret _)) ?_
          peel_jp
          split <;> try ((with_reducible apply From.of_action); first | exact Action.stop _ | exact Action.deviceNodeGap _)
          split <;> try ((with_reducible apply From.of_action); exact Action.stop _)
          · refine From.ite (From.of_action (Action.ret _)) ?_
            refine From.seq (From.of_action (Action.lseekChoiceRead ctx.kernel _ w)) fun ch => ?_
            (with_reducible apply From.applyEffect)
            exact hk.trans (RefKept.lseekEffect ctx.kernel _ ch)
          · exact From.ite (From.of_action (Action.ret _)) (From.of_action (Action.stop _))
        cases fc.metadata.kind with
        | device _ => dsimp only; (with_reducible apply From.of_action); exact Action.deviceNodeGap _
        | directory | symbolicLink _ => dsimp only; (with_reducible apply From.of_action); exact Action.stop _
        | regular =>
          dsimp only
          repeat' first
            | exact hsearch .data
            | exact hsearch .hole
            | ((with_reducible apply From.applyEffect); exact hk)
            | refine From.seq (From.of_action (Action.require _ _)) fun _ => ?_
            | exact hbasic _ _ _
            | with_reducible apply From.ite
            | split
            | ((with_reducible apply From.of_action); exact Action.stop _)

private theorem Action.mmapChoiceRead (sp : AddressSpace) (m : Nat) (a : Memory.Mmap.Arguments)
    (f : Memory.Mmap.Form) : Action (Memory.Mmap.Choice.read sp m a f) := by
  unfold Memory.Mmap.Choice.read; repeat' ref_step

private theorem Action.mmapSourceResolve (k : KernelData) (t : FileTable) (a : Memory.Mmap.Arguments) :
    Action (Memory.Mmap.Source.resolve k t a) := by
  unfold Memory.Mmap.Source.resolve
  repeat' first
    | with_reducible apply Action.descriptorContext?
    | with_reducible apply Action.deviceNodeGap
    | ref_step

private theorem Action.mmapPopulatedRead (a : Memory.Mmap.Arguments) (lim : Nat) :
    Action (Memory.Mmap.PopulatedCount.read a lim) := by
  unfold Memory.Mmap.PopulatedCount.read Memory.Mmap.PopulatedCount
  repeat' first | ((with_reducible apply Action.dbranch); all_goals intro _) | rref_step

private theorem RefKept.mmapChoiceResolve {α : Type} {sp : AddressSpace} {m : Nat}
    {a : Memory.Mmap.Arguments} {f : Memory.Mmap.Form}
    (k : KernelData) (sid : AddressSpaceId) (chk : Nat → Option Errno)
    (fails : Syscalls.Effect → α) (selects : Nat → α)
    (ch : Memory.Mmap.Choice sp m a f) (P : α → Prop)
    (hf : ∀ eff, RefKept k eff.kernel → P (fails eff))
    (hs : ∀ addr, P (selects addr)) :
    P (ch.resolve k sid chk fails selects) := by
  cases ch with
  | failed _ _ =>
    apply hf; split <;> first | ref_frame | exact RefKept.refl k
  | allocated _ =>
    dsimp only [Memory.Mmap.Choice.resolve]
    split
    · exact hf _ (RefKept.refl _)
    · exact hs _
  | failedAfterUnmap _ _ _ =>
    dsimp only [Memory.Mmap.Choice.resolve]
    split
    · exact hf _ (RefKept.refl _)
    · exact hf _ (RefKept.unmapPages k sid _ _)

private theorem From.seqRun {k : KernelData} {α β : Type} {a : SysM α} {f : α → SysM β}
    (ha : From k a) (hf : ∀ x, (∃ c m, a.run c = .ok (x, m)) → From k (f x)) : From k (a >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  exact hf x ⟨_, _, r1⟩ (ha prior r1) r2

/-- Copied: a file `mmap` selects the file of a
description present in the kernel the source was resolved in. -/
private theorem mmap_selected_target {k : KernelData} {tab args source sid sp choice file addr write}
    (resolved : ∃ c m, (Memory.Mmap.Source.resolve k tab args).run c = .ok (source, m))
    (selected : Memory.Mmap.selectFile k sid sp args source choice =
      .ok (file, addr, write)) :
    ∃ id ofd, k.openFiles.openFiles.get? id = some ofd ∧ ofd.target = .file file := by
  obtain ⟨ctx, mid, resolved⟩ := resolved
  have fromChoice : ∃ md ofd, source = .file file md ofd := by
    cases source with
    | badDescriptor => cases selected
    | file target md ofd =>
      refine ⟨md, ofd, ?_⟩
      cases choice <;> simp only [Memory.Mmap.selectFile, Memory.Mmap.Choice.resolve] at selected <;>
        repeat' first | (cases selected; rfl) | contradiction | split at selected
  obtain ⟨md, ofd, rfl⟩ := fromChoice
  unfold Memory.Mmap.Source.resolve at resolved
  obtain ⟨found, _, _, tail⟩ := run_bind_ok resolved
  cases found with
  | none => cases tail
  | some desc =>
    have fromRoute {i} (route : Files.FileOperations.mmapRoute desc = .file i) :
        desc.openFile.target = .file i := by
      unfold Files.FileOperations.mmapRoute at route
      cases tag : desc.openFile.target <;> rw [tag] at route <;>
        repeat' first | (cases route; rfl) | contradiction | split at route
    suffices target : desc.openFile.target = .file file from
      ⟨_, _, desc.openFilePresent, target⟩
    dsimp only at tail
    split at tail
    · cases tail
    split at tail <;> try cases tail
    rename_i target route
    have tag := fromRoute route
    repeat' first | (cases tail; exact tag) | contradiction | split at tail

theorem Action.mmap (args : Memory.Mmap.Arguments) : Action (Memory.Mmap.execute args) := by
  have hexecFile : Action (Memory.Mmap.executeFile args) := by
    apply From.action; intro k
    unfold Memory.Mmap.executeFile
    with_reducible apply From.ite
    · exact From.of_action (Action.stop _)
    · refine From.seq (From.of_action Action.task) fun task => ?_
      refine From.seq (From.of_action Action.space) fun sp => ?_
      refine From.seq (From.of_action Action.table) fun tab => ?_
      apply From.getContext; intro ctx hk
      peel_jp
      with_reducible apply From.ite
      · exact From.seq (From.of_action (Action.mmapChoiceRead _ _ _ _)) fun _ => From.applyEffect _ hk
      · refine From.seqRun (From.of_action (Action.mmapSourceResolve _ _ _)) fun src hsrc => ?_
        peel_jp
        · refine From.seq (From.of_action (Action.mmapChoiceRead _ _ _ _)) fun ch => ?_
          peel_jp
          · cases hsel : Memory.Mmap.selectFile ctx.kernel task.space sp args src ch with
            | error failEff =>
              dsimp only
              have hfm : RefKept ctx.kernel failEff.kernel := by
                unfold Memory.Mmap.selectFile at hsel
                cases src with
                | badDescriptor => cases hsel; exact RefKept.refl _
                | file file md of =>
                  dsimp only at hsel
                  have hres : ch.resolve ctx.kernel task.space
                      (Memory.Mmap.validateFile sp ctx.kernel.capMmapFloor args · md of) Except.error
                      (fun addr => Except.ok (file, addr, Memory.Mmap.sharedMayWrite md of)) =
                      .error failEff → RefKept ctx.kernel failEff.kernel := fun eq =>
                    RefKept.mmapChoiceResolve ctx.kernel task.space _ Except.error
                      (fun addr => Except.ok (file, addr, Memory.Mmap.sharedMayWrite md of)) ch
                      (fun r => r = .error failEff → RefKept ctx.kernel failEff.kernel)
                      (fun eff hm e => by cases e; exact hm)
                      (fun _ e => by cases e) eq
                  exact hres hsel
              with_reducible apply From.applyEffect
              exact hk.trans hfm
            | ok triple =>
              obtain ⟨file, addr, mayWrite⟩ := triple
              dsimp only
              with_reducible apply From.ite
              · exact From.seq_stop _ _
              · split
                · exact From.seq_stop _ _
                · refine From.seq (From.of_action (Action.mmapPopulatedRead _ _)) fun pop => ?_
                  with_reducible apply From.applyEffect
                  obtain ⟨id, ofd, pres, tgt⟩ := mmap_selected_target hsrc hsel
                  unfold Memory.Mmap.installFile Memory.Mmap.mapFilePages
                  dsimp only
                  refine ((hk.trans (RefKept.mapRegion _ _ _ _ _ (fun n old => ?_))).trans
                    (RefKept.syncFile _ _)).trans (RefKept.cow_pages _ _ _ _)
                  have small := old.opened (id, ofd) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
                    (by simpa only [Std.TreeMap.get?_eq_getElem?] using pres))
                  simp only [tgt] at small
                  dsimp only [Memory.Mmap.fileKind]
                  split <;> exact small
          · -- lean-x86: the hugetlbfs check after the placement
            cases src with
            | file _ _ _ =>
              dsimp only
              repeat' first
                | use_jp
                | peel_jp
                | (with_reducible apply From.ite)
                | refine From.seq (From.of_action (Action.stop _)) fun _ => ?_
            | _ => dsimp only; use_jp
        · -- the noexec and hugetlbfs checks before the placement
          cases src with
          | file _ _ _ =>
            dsimp only
            repeat' first
              | use_jp
              | peel_jp
              | (with_reducible apply From.ite)
              | refine From.seq (From.of_action (Action.stop _)) fun _ => ?_
          | _ => dsimp only; use_jp
  have hexecDrv (of : OpenFile) (ne : Bool) (m : DriverMapping) :
      Action (Memory.Mmap.executeDriverMapping args of ne m) := by
    apply From.action; intro k
    unfold Memory.Mmap.executeDriverMapping
    with_reducible apply From.ite
    · exact From.of_action (Action.stop _)
    · refine From.seq (From.of_action Action.task) fun task => ?_
      refine From.seq (From.of_action Action.space) fun sp => ?_
      apply From.getContext; intro ctx hk
      peel_jp
      refine From.seq (From.of_action (Action.mmapChoiceRead _ _ _ _)) fun ch => ?_
      with_reducible apply From.ite
      · (with_reducible apply From.applyEffect); exact hk
      · refine RefKept.mmapChoiceResolve ctx.kernel task.space _ Except.error Except.ok ch
          (fun r => From k (match r with
            | Except.error f => Syscalls.applyEffect f
            | Except.ok addr => do
              if let some reason := m.shapeGap? then throw (.gap reason)
              Syscalls.applyEffect (Memory.Mmap.installDriverMapping ctx.kernel task.space m args addr)))
          (fun eff hm => by dsimp only; (with_reducible apply From.applyEffect); exact hk.trans hm)
          (fun _ => by
            dsimp only; split
            · exact From.seq_stop _ _
            · (with_reducible apply From.applyEffect)
              unfold Memory.Mmap.installDriverMapping
              exact hk.trans (by ref_frame))
  have hexecNoMmap {k k0 : KernelData} {t0 : FileTable} (hk0 : RefKept k k0) (d : Files.DescriptorContext k0 t0) :
      From k (Memory.Mmap.executeDriverWithoutMmap args d) := by
    unfold Memory.Mmap.executeDriverWithoutMmap
    with_reducible apply From.ite
    · exact From.of_action (Action.stop _)
    · refine From.seq (From.of_action Action.task) fun task => ?_
      refine From.seq (From.of_action Action.space) fun sp => ?_
      refine From.seq (From.of_action (Action.mmapChoiceRead _ _ _ _)) fun ch => ?_
      with_reducible apply From.ite
      · (with_reducible apply From.applyEffect); exact hk0
      · peel_jp
        exact RefKept.mmapChoiceResolve k0 task.space _ id _ ch
          (fun (eff : Syscalls.Effect) => From k (Syscalls.applyEffect eff))
          (fun eff hm => From.applyEffect eff (hk0.trans hm))
          (fun _ => From.applyEffect (.returning Errno.ENODEV.result k0) hk0)
  apply From.action; intro k
  unfold Memory.Mmap.execute
  refine From.seq (From.of_action Action.task) fun task => ?_
  apply From.getContext; intro ctx hk
  peel_jp
  peel_jp
  · peel_jp
    · peel_jp
      · refine From.seq (From.of_action Action.space) fun sp => ?_
        apply From.getContext; intro ctx2 hk2
        peel_jp
        refine From.seq (From.of_action (Action.mmapChoiceRead _ _ _ _)) fun ch => ?_
        with_reducible apply From.applyEffect
        unfold Memory.Mmap.effect
        split
        · exact hk2
        · exact RefKept.mmapChoiceResolve ctx2.kernel task.space _
            (fun (failure : Syscalls.Effect) => failure)
            (Memory.Mmap.install ctx2.kernel task.space args) ch
            (fun (eff : Syscalls.Effect) => RefKept k eff.kernel)
            (fun eff hm => hk2.trans hm)
            (fun _ => by
              unfold Memory.Mmap.install
              exact hk2.trans (RefKept.mapFreshPages _ _ _ _ _ _ _ (fun _ _ => by split <;> trivial)))
      · with_reducible apply From.ite
        · with_reducible apply From.ite
          · exact From.of_action hexecFile
          · use_jp
        · use_jp
    · with_reducible apply From.ite
      · refine From.seq (From.of_action Action.table) fun tab => ?_
        refine From.seq (From.of_action (Action.descriptorContext? ctx.kernel tab _)) fun md => ?_
        cases md with
        | none => dsimp only; use_jp
        | some d =>
          dsimp only
          cases hmr : Files.FileOperations.mmapRoute d with
          | method m =>
            dsimp only
            with_reducible apply From.ite
            · repeat' peel_jp
              have hm (req : MappingRequest) : Action (m req) := by
                unfold Files.FileOperations.mmapRoute at hmr
                cases ht : d.openFile.target <;> simp only [ht] at hmr <;> try cases hmr
                all_goals first
                  | (split at hmr
                     · cases hmr
                     · split at hmr <;> cases hmr)
                  | (rename_i df
                     cases df with
                     | null _ | nsm _ => unfold DriverFile.mapping; exact Action.ret none
                     | kvm o =>
                       cases o with
                       | system _ | vm _ => unfold DriverFile.mapping; exact Action.ret none
                       | vcpu _ =>
                         unfold DriverFile.mapping Kvm.vcpuMapping
                         exact Action.map some (by repeat' rref_step))
              with_reducible apply From.seq (From.of_action (hm _))
              intro opt
              cases opt with
              | some mapping => dsimp only; exact From.of_action (hexecDrv _ _ mapping)
              | none => dsimp only; exact hexecNoMmap hk d
            · use_jp
          | _ => dsimp only; use_jp
      · use_jp
  · apply From.ite
    · exact From.seq (From.of_action (Action.stop _)) fun _ => by use_jp
    · use_jp

theorem Action.mprotect (args : Memory.Mprotect.Arguments) : Action (Memory.Mprotect.execute args) := by
  unfold Memory.Mprotect.execute
  refine From.action fun k => ?_
  refine From.seq (From.of_action Action.task) fun task => ?_
  refine From.seq (From.of_action Action.space) fun sp => ?_
  refine From.getContext _ fun ctx hk => ?_
  refine From.ite (From.of_action (Action.stop _)) ?_
  refine From.ite (From.of_action (Action.stop _)) ?_
  refine From.ite (From.of_action (Action.stop _)) ?_
  refine From.seq (From.of_action (Action.rangeChoice _ _)) fun ch => ?_
  apply From.applyEffect
  unfold Memory.Mprotect.effect Memory.Mprotect.protect
  split
  · exact hk
  · split
    · exact hk
    · cases ch with
      | complete => exact hk.trans (by ref_frame)
      | failed _ _ _ =>
        dsimp only
        split
        · exact hk.trans ((RefKept.protectPages _ _ _ _ _).trans (RefKept.splitRange _ _ _ _))
        · exact hk.trans (by ref_frame)

theorem Action.munmap (args : Memory.Munmap.Arguments) : Action (Memory.Munmap.execute args) := by
  have hread (sp : AddressSpace) : Action (Memory.Munmap.Choice.read sp args) := by
    unfold Memory.Munmap.Choice.read; repeat' rref_step
  apply From.action; intro k
  unfold Memory.Munmap.execute
  peel_jp
  · refine From.seq (From.of_action Action.task) fun task => ?_
    refine From.seq (From.of_action Action.space) fun sp => ?_
    apply From.getContext; intro ctx hk
    try peel_jp
    refine From.seq (From.of_action (hread sp)) fun ch => ?_
    peel_jp
    · apply From.applyEffect
      unfold Memory.Munmap.effect
      cases ch with
      | failed _ _ => dsimp only; split <;> first | exact hk.trans (by ref_frame) | exact hk
      | released => dsimp only; split <;> first | exact hk.trans (RefKept.unmapPages _ _ _ _) | exact hk
    · apply From.ite
      · exact From.seq (From.of_action (Action.stop _)) fun _ => by use_jp
      · use_jp
  · apply From.ite
    · exact From.seq (From.of_action (Action.stop _)) fun _ => by use_jp
    · use_jp

theorem Action.brk (args : Memory.Brk.Arguments) : Action (Memory.Brk.execute args) := by
  unfold Memory.Brk.execute
  have hchoice (unresolved crosses : Bool) : Action (Memory.Brk.Choice.read unresolved crosses) := by
    unfold Memory.Brk.Choice.read
    repeat' first | ((with_reducible apply Action.dbranch); all_goals intro _) | rref_step
  repeat' first
    | with_reducible exact Action.task
    | with_reducible exact Action.space
    | with_reducible exact Action.process
    | with_reducible apply hchoice
    | ((with_reducible apply Action.modifyKernel); intro _; ref_frame)
    | rref_step

theorem Action.dup2 (args : Files.Dup2.Arguments) : Action (Files.Dup2.execute args) := by
  have hrep (o n : DescriptorNumber) (c : Bool) : Action (Files.DescriptorReplacement.execute o n c) := by
    have hread (t : FileTable) (ceil : Option Nat) (fd : DescriptorNumber) (sh : Bool) :
        Action (Files.DescriptorReplacement.Choice.read t ceil fd sh) := by
      unfold Files.DescriptorReplacement.Choice.read; repeat' rref_step
    apply From.action; intro k
    rw [Files.DescriptorReplacement.execute_eq]
    unfold Files.DescriptorReplacement.executeE
    apply From.getContext; intro ctx hk
    peel_jp
    refine From.seq (From.of_action Action.table) fun tab => ?_
    refine From.seq (From.of_action (Action.resourceLimit RLIMIT_NOFILE)) fun lim => ?_
    with_reducible apply From.ite
    · exact From.of_action (Action.ret _)
    · refine From.seq (From.of_action (Action.descriptorContext? ctx.kernel tab o)) fun mold => ?_
      cases mold with
      | none => dsimp only; exact From.of_action (Action.ret _)
      | some old =>
        dsimp only
        refine From.seq (From.of_action (Action.descriptorContext? ctx.kernel tab n)) fun mrep => ?_
        with_reducible apply From.ite
        · exact From.of_action (Action.ret _)
        · refine From.seq (From.of_action Action.current) fun tid => ?_
          refine From.seq (From.of_action Action.task) fun caller => ?_
          refine From.seq (From.of_action (hread tab _ n _)) fun ch => ?_
          have htail : From k (do
              let x ← liftM (Files.DescriptorReplacement.effectE ctx.kernel caller old mrep n c ch)
              modify fun ctx => { ctx with events := ctx.events ++ x.2 }
              Syscalls.applyEffect x.1) := by
            cases heff : Files.DescriptorReplacement.effectE ctx.kernel caller old mrep n c ch with
            | error e =>
              try dsimp only
              intro c0 last v _ ran
              obtain ⟨_, _, r1, _⟩ := run_bind_ok ran
              cases r1
            | ok pair =>
              obtain ⟨res, evs⟩ := pair
              have hres : RefKept ctx.kernel res.kernel := by
                unfold Files.DescriptorReplacement.effectE at heff
                cases ch with
                | growthFailed _ _ | busy _ => cases heff; exact RefKept.refl _
                | installed _ | installedAfterAnswer _ =>
                  obtain ⟨⟨u, es⟩, hinst, htail⟩ := except_bind_ok heff
                  cases htail
                  unfold Files.DescriptorReplacement.installE at hinst
                  cases mrep with
                  | none => cases hinst; ref_frame
                  | some rep => exact RefKept.trans (by ref_frame) (RefKept.releaseOpenFileChecked hinst)
              try dsimp only
              with_reducible apply From.seq_lift_ok
              try dsimp only
              with_reducible apply From.seq (From.of_action (Action.modifyEvents (· ++ evs)))
              intro _
              (with_reducible apply From.applyEffect)
              exact hk.trans hres
          with_reducible apply From.ite
          · cases mrep with
            | none => dsimp only; exact htail
            | some _ =>
              dsimp only
              split
              · exact From.seq_stop _ _
              · exact htail
          · exact htail
  unfold Files.Dup2.execute
  apply Action.ite
  · repeat' first
      | with_reducible exact Action.table
      | with_reducible apply Action.descriptorContext?
      | rref_step
  · exact hrep _ _ false

/-- `socket` (41) with the creation arguments the call policy permits (`AF_VSOCK`,
`SOCK_STREAM | SOCK_CLOEXEC`, protocol 0): `Files.socket_call_installation`. -/
theorem Action.socketCreate {raw : RawArguments} (family : raw.arg1 = 40) (type : raw.arg2 = 0x80001)
    (protocol : raw.arg3 = 0) : Action (Socket.Create.execute (Socket.Create.Arguments.decode raw)) := by
  intro ctx last v ran
  refine ⟨fun old => ?_⟩
  have inst := Files.socket_call_installation family type protocol old.2 ran
  exact ⟨congrArg FileSystem.nextFile inst.tree, inst.refs old.1, inst.protocols⟩

private theorem getProcess_found {ctx last : Context} {p : Process}
    (ran : getProcess.run ctx = .ok (p, last)) :
    last.kernel = ctx.kernel ∧ ∃ pid, ctx.kernel.process? pid = some p := by
  unfold getProcess at ran
  obtain ⟨c0, c1, hget, ran⟩ := run_bind_ok ran
  cases hget
  cases hp : ctx.kernel.currentProcess? with
  | none => simp only [hp] at ran; cases ran
  | some proc =>
    simp only [hp] at ran; cases ran
    unfold KernelData.currentProcess? at hp
    simp only [Option.bind_eq_some_iff] at hp
    obtain ⟨t, _, hproc⟩ := hp
    exact ⟨rfl, t.process, hproc⟩

private theorem getAddressSpace_kernel {ctx last : Context} {sp : AddressSpace}
    (ran : getAddressSpace.run ctx = .ok (sp, last)) :
    last.kernel = ctx.kernel ∧ ctx.kernel.currentSpace? = some sp := by
  unfold getAddressSpace at ran
  obtain ⟨c1, c2, hget, ran⟩ := run_bind_ok ran
  cases hget
  cases hcs : ctx.kernel.currentSpace? with
  | none => simp only [hcs] at ran; cases ran
  | some v => simp only [hcs] at ran; cases ran; exact ⟨rfl, rfl⟩

private theorem Action.withProcessSpaceGet {α : Type} (f : Process → AddressSpace → Context → SysM α)
    (hf : ∀ proc pid sp ctx, ctx.kernel.process? pid = some proc → ctx.kernel.currentSpace? = some sp →
      From ctx.kernel (f proc sp ctx)) :
    Action (getProcess >>= fun proc => getAddressSpace >>= fun sp => get >>= fun ctx => f proc sp ctx) := by
  intro ctx last v ran
  obtain ⟨proc, c1, hproc, ran⟩ := run_bind_ok ran
  obtain ⟨hc1, pid, hpid⟩ := getProcess_found hproc
  obtain ⟨sp, c2, hsp, ran⟩ := run_bind_ok ran
  obtain ⟨c2', c3, hget, ran⟩ := run_bind_ok ran
  cases hget
  obtain ⟨hc21, hcur⟩ := getAddressSpace_kernel hsp
  have hc2 : c2.kernel = ctx.kernel := hc21.trans hc1
  exact hc2 ▸ hf proc pid sp c2 (hc2.symm ▸ hpid) (by rw [hc21]; exact hcur) (RefKept.refl _) ran

private theorem From.seqRunK {k : KernelData} {α β : Type} {a : SysM α} {f : α → SysM β}
    (ha : From k a) (hf : ∀ x, (∃ c m, RefKept k c.kernel ∧ a.run c = .ok (x, m)) → From k (f x)) :
    From k (a >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  exact hf x ⟨_, _, prior, r1⟩ (ha prior r1) r2

private theorem getFsContext_found {c m : Context} {fs : FsContext}
    (ran : getFsContext.run c = .ok (fs, m)) : ∃ id : FsContextId, c.kernel.fsContexts[id]? = some fs := by
  unfold getFsContext at ran
  obtain ⟨c1, c2, hget, ran⟩ := run_bind_ok ran
  cases hget
  cases hcs : c.kernel.currentFsContext? with
  | none => simp only [hcs] at ran; cases ran
  | some v =>
    simp only [hcs] at ran; cases ran
    unfold KernelData.currentFsContext? at hcs
    obtain ⟨t, _, found⟩ := Option.bind_eq_some_iff.mp hcs
    exact ⟨t.fsContext, by simpa only [KernelData.fsContext?, Std.TreeMap.get?_eq_getElem?] using found⟩

private theorem From.cloneModify (k : KernelData) (tid : Tid) (child : Task)
    (cf cfs : Bool) (fid : FileTableId) (files : FileTable) (fsid : FsContextId) (fs : FsContext)
    (owner : Tid) (settled : Task → Task)
    (fsOk : Kept k.fileSystem.nextFile k → fs.currentDirectory < k.fileSystem.nextFile) :
    From k (modify fun state => { state with kernel :=
      { (state.kernel.modifyTask owner settled).setTask tid child with
        fileTables := if cf then state.kernel.fileTables else state.kernel.fileTables.insert fid files.copy
        fsContexts := if cfs then state.kernel.fsContexts else state.kernel.fsContexts.insert fsid fs
        time.observations := state.kernel.time.observations.erase (.threadCpu tid) } } : SysM Unit) := by
  rintro _ _ _ hpr ⟨⟩
  refine ⟨fun old => ?_⟩
  obtain ⟨cur, mid, vs⟩ := hpr.step old
  refine ⟨cur, ⟨mid.tree, ?_, mid.opened, mid.spaces, mid.execs⟩,
    vsock_of_sockets rfl vs⟩
  dsimp only
  split
  · exact mid.cwd
  · rintro ⟨i, g⟩ mem
    have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; exact fsOk old
    · exact mid.cwd _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

theorem Action.clone (args : Clone.Arguments) : Action (Clone.execute args) := by
  unfold Clone.execute
  refine Action.ite (Action.ret _) ?_
  refine Action.bind Action.task fun _ => ?_
  refine Action.ite (Action.ret _) ?_
  refine Action.ite (Action.ret _) ?_
  refine Action.ite (Action.stop _) ?_
  refine Action.bind Action.task fun parent => ?_
  refine Action.bind Action.entry fun entry => ?_
  apply Action.withProcessSpaceGet
  intro proc pid0 sp ctx hfound hsp
  peel_jp
  with_reducible apply From.ite
  · exact From.of_action (Action.stop _)
  · refine From.seq (From.of_action Action.table) fun files => ?_
    refine From.seqRunK (From.of_action Action.fsContext) ?_
    intro fs hfs
    try dsimp only
    have fsOk : Kept ctx.kernel.fileSystem.nextFile ctx.kernel →
        fs.currentDirectory < ctx.kernel.fileSystem.nextFile := by
      intro old
      obtain ⟨c, _, hc, ran⟩ := hfs
      obtain ⟨id, found⟩ := getFsContext_found ran
      obtain ⟨cur, mid, _⟩ := hc.step old
      exact mid.cwd (id, fs) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
    have hchoice : Action (Clone.Choice.read ctx.kernel args files) := by
      unfold Clone.Choice.read
      repeat' choice_step
    with_reducible apply From.seq (From.of_action hchoice)
    intro ch
    cases ch with
    | failed _ _ => dsimp only; exact From.of_action (Action.ret _)
    | created tid valid unused copied =>
      dsimp only
      with_reducible apply From.ite
      · exact From.of_action (Action.ret _)
      · cases hfk : args.isFork
        all_goals
          try simp only [Id.run_pure, Bool.false_eq_true, ite_true, ite_false]
          repeat' first
            | with_reducible apply From.ite
            | with_reducible apply From.seq_stop
            | ((with_reducible apply From.seq (From.of_action Action.current)); intro _)
            | ((with_reducible apply From.seq); · ((with_reducible apply From.set); first | (split; exact RefKept.forkSpace hsp (by assumption) _ _ _) | exact RefKept.forkSpace hsp rfl _ _ _ | (trace_state; fail "fork set"))); intro _
            | ((with_reducible apply From.seq (From.of_action (Action.growing (Action.write32 _ _)))); intro _)
            | ((with_reducible apply From.seq (From.cloneModify _ _ _ _ _ _ _ _ _ _ _ fsOk)); intro _)
            | ((with_reducible apply From.of_action); exact Action.ret _)
            | split

theorem Action.fork : Action Fork.execute := Action.clone _

set_option maxHeartbeats 1000000 in
theorem Action.setresid (kind : Setresid.Kind) (raw : RawArguments) :
    Action (Setresid.execute kind raw) := by
  unfold Setresid.execute
  repeat' first
    | with_reducible exact Action.task
    | with_reducible exact Action.process
    | with_reducible exact Action.current
    | with_reducible apply Action.errors
    | with_reducible exact Action.peekErrorM
    | with_reducible exact Action.peekAnswerM
    | with_reducible apply Action.require
    | exact Action.require _ _
    | with_reducible apply Action.modifyCurrentTask
    | ref_step

theorem Action.archPrctl (opt : BitVec 32) (arg2 : BitVec 64) :
    Action (ArchPrctl.execute opt arg2) := by
  have hsc : Action ArchPrctl.StoreChoice.read := by
    unfold ArchPrctl.StoreChoice.read; repeat' choice_step
  have hstore (addr val : BitVec 64) : Action (ArchPrctl.store addr val) := by
    unfold ArchPrctl.store
    repeat' first
      | with_reducible exact hsc
      | with_reducible apply Action.access
      | with_reducible apply Action.failStore
      | with_reducible apply Action.putUser
      | ref_step
  have hbase (seg : X86.Helpers.Segment) : Action (ArchPrctl.getBase seg) := by
    unfold ArchPrctl.getBase; repeat' ref_step
  have hshstk : Action (ArchPrctl.shstkPrctl opt arg2) := by
    unfold ArchPrctl.shstkPrctl
    repeat' first
      | with_reducible apply hstore
      | with_reducible exact Action.task
      | with_reducible apply Action.modifyCurrentTask
      | ref_step
  unfold ArchPrctl.execute
  repeat' first
    | with_reducible apply hstore
    | with_reducible apply hbase
    | with_reducible exact hshstk
    | with_reducible exact Action.entryContext
    | with_reducible apply Action.modifyEntryContext
    | ref_step

theorem Action.setTidAddress (p : BitVec 64) : Action (SetTidAddress.execute p) := by
  unfold SetTidAddress.execute
  exact Action.bind Action.current fun _ =>
    Action.bind (Action.modifyCurrentTask _) fun _ => Action.ret _

theorem Action.clockGettime (args : Time.ClockGettime.Arguments) :
    Action (Time.ClockGettime.execute args) := by
  have hrc (id : Nat) :
      Action ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
    repeat' first
      | with_reducible exact Action.process
      | with_reducible exact Action.task
      | with_reducible exact Action.current
      | ref_step
  have hchoice (clock : Clock) : Action (Time.ClockGettime.Choice.read clock) := by
    unfold Time.ClockGettime.Choice.read
    repeat' first | with_reducible apply Action.readTime | choice_step
  unfold Time.ClockGettime.execute
  repeat' first
    | with_reducible apply hrc
    | with_reducible apply hchoice
    | with_reducible apply Action.readTime
    | with_reducible exact Action.task
    | with_reducible exact Action.process
    | ((with_reducible apply Action.modifyKernel); intro _; exact RefKept.modifyProcess _ _ _ (fun _ => rfl))
    | with_reducible apply Action.modifyCurrentTask
    | with_reducible apply Action.writeBytes
    | rref_step

theorem Action.pipeCreate (fildes : BitVec 64) (flags : BitVec 32) :
    Action (Pipe.create fildes flags) := by
  have halloc : Action Pipe.Allocation.read := by
    unfold Pipe.Allocation.read; repeat' choice_step
  unfold Pipe.create
  repeat' first
    | with_reducible exact halloc
    | with_reducible exact Action.table
    | with_reducible exact Action.task
    | with_reducible apply Action.resourceLimit
    | with_reducible apply Action.descriptorReservation
    | with_reducible apply Action.writeBytes
    | with_reducible refine Action.forIn_list _ _ _ fun _ _ => ?_
    | ((with_reducible apply Action.modifyKernel); intro _; ref_frame)
    | rref_step

theorem Action.prlimit64 (args : Prlimit64.Arguments) : Action (Prlimit64.execute args) := by
  have hstore (k0 k : KernelData) (hk0 : RefKept k0 k) (addr : BitVec 64) (pair : ResourceLimit) (cnt : Nat) :
      From k0 (Prlimit64.storePair k addr pair cnt) := by
    unfold Prlimit64.storePair
    refine From.seq (From.set hk0) fun _ => ?_
    with_reducible apply From.ite
    · exact From.of_action (Action.ret _)
    · exact From.of_action (Action.bind (Action.writeCount _ _ _ _) fun _ => Action.ret _)
  have hread (t : Prlimit64.Target) (nr : Bool) : Action (Prlimit64.Choice.read args t nr) := by
    unfold Prlimit64.Choice.read
    repeat' first | ((with_reducible apply Action.dbranch); all_goals intro _) | rref_step
  apply From.action; intro k
  unfold Prlimit64.execute
  peel_jp
  · apply From.getContext; intro ctx hk
    peel_jp
    refine From.seq (From.of_action Action.task) fun caller => ?_
    refine From.seq (From.of_action Action.space) fun sp => ?_
    peel_jp
    refine From.seq (From.of_action Action.current) fun cur => ?_
    refine From.seq (From.of_action (hread _ _)) fun ch => ?_
    repeat' first
      | peel_jp
      | use_jp
      | with_reducible apply From.ite
      | ((with_reducible apply From.of_action); exact Action.ret _)
      | ((with_reducible apply From.of_action); exact Action.stop _)
      | ((with_reducible apply From.seq (From.of_action Action.process)); intro _)
      | ((with_reducible apply From.seq (From.of_action (Action.require _ _))); intro _)
      | ((try dsimp only); (with_reducible apply From.applyEffect); first | exact hk | exact hk.trans (RefKept.modifyProcess _ _ _ (fun _ => rfl)))
      | ((with_reducible apply hstore); first | exact hk | exact hk.trans (RefKept.modifyProcess _ _ _ (fun _ => rfl)))
      | split
  · with_reducible apply From.ite
    · exact From.seq (From.of_action (Action.access .read _ _)) fun _ => by use_jp
    · use_jp

theorem Action.getrandom (args : Getrandom.Arguments) : Action (Getrandom.execute args) := by
  have hrb (cnt : Nat) :
      Action ((privconst% LinuxUser.Syscalls.Getrandom LinuxUser.Syscalls.Getrandom.readBytes) cnt) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Getrandom `LinuxUser.Syscalls.Getrandom.readBytes))))
    repeat' first
      | with_reducible exact Action.readAnswersM _
      | (with_reducible refine Action.mapMM (fun _ => ?_) _)
      | rref_step
  have hchoice (ready : Bool) : Action (Getrandom.Choice.read ready args) := by
    unfold Getrandom.Choice.read
    repeat' choice_step
  unfold Getrandom.execute
  with_reducible apply Action.ite
  · exact Action.ret _
  · apply From.action; intro k
    apply From.getContext; intro ctx hk
    peel_jp
    refine From.seq (From.of_action (hchoice _)) fun ch => ?_
    cases ch with
    | failed _ _ => dsimp only; exact From.of_action (Action.ret _)
    | copies cnt within =>
      dsimp only
      have hm (bs : List UInt8) (eff : Syscalls.Effect)
          (hcomp : Getrandom.complete ctx.kernel args bs = some eff) :
          RefKept ctx.kernel eff.kernel := by
        unfold Getrandom.complete at hcomp
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at hcomp
        split at hcomp
        · obtain ⟨_, _, hcomp⟩ := hcomp
          have hstep : RefKept ctx.kernel
              (if !args.has Getrandom.GRND_INSECURE then { ctx.kernel with randomReady := true } else ctx.kernel) := by
            split <;> ref_frame
          split at hcomp
          · split at hcomp
            · cases hcomp; exact hstep
            · cases hcomp
          · simp only [Option.bind_eq_some_iff] at hcomp
            obtain ⟨u, hcopy, heq⟩ := hcomp
            cases heq
            exact hstep.trans (RefKept.copyToUser hcopy)
        · obtain ⟨_, hbad, _⟩ := hcomp; cases hbad
      repeat' first
        | peel_jp
        | use_jp
        | with_reducible apply From.ite
        | ((with_reducible apply From.seq (From.of_action (Action.access .write _ _))); intro _)
        | ((with_reducible apply From.seq (From.of_action (hrb cnt))); intro _)
        | ((with_reducible apply From.seq (From.of_action Action.space)); intro _)
        | ((with_reducible apply From.seq (From.of_action (Action.fault _ _))); intro _)
        | ((with_reducible apply From.applyEffect); exact hk.trans (hm _ _ ‹_›))
        | ((with_reducible apply From.of_action); exact Action.stop _)
        | split

/-! ## Section 3: Direct `Yields` syscalls (`ReadCheckpoint`, `Readv`, `Ioctl`, `Pause`, `Execve`, `Kill`) -/

private theorem Action.readEffect {t : FileTable} (k0 k : KernelData) (hk0 : RefKept k0 k)
    (ctx : Files.Read.Context k t) (ch : Files.Read.Choice k ctx) :
    From k0 (Files.Read.effect k ctx ch) := by
  cases ctx with
  | file fc =>
    unfold Files.Read.effect; dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
    cases ch with
    | failedBeforeTransfer _ => dsimp only; exact From.of_action (Action.ret _)
    | transferred _ =>
      dsimp only; repeat' peel_jp
      cases hcp : k.copyToUser fc.buffer _ with
      | none => dsimp only; (with_reducible apply From.of_action); exact Action.stop _
      | some u =>
        dsimp only
        exact From.applyEffect _ (hk0.trans (RefKept.setOpenFileOffsetFrom fc.openFilePresent (RefKept.copyToUser hcp) _))
    | stoppedDuringTransfer _ =>
      dsimp only; repeat' peel_jp
      cases hcp : k.copyToUser fc.buffer _ with
      | none => dsimp only; (with_reducible apply From.of_action); exact Action.stop _
      | some u =>
        dsimp only
        refine From.ite (From.applyEffect _ (hk0.trans (RefKept.copyToUser hcp)))
          (From.applyEffect _ (hk0.trans (RefKept.setOpenFileOffsetFrom fc.openFilePresent (RefKept.copyToUser hcp) _)))
  | tty tc =>
    unfold Files.Read.effect; dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.TtyTarget.effect))))
    repeat' peel_jp
    cases hri : tc.tty.readInput _ _ with
    | none => dsimp only; (with_reducible apply From.of_action); exact Action.stop _
    | some p =>
      dsimp only; repeat' peel_jp
      cases hcp : k.copyToUser tc.buffer _ with
      | none => dsimp only; (with_reducible apply From.of_action); exact Action.stop _
      | some u =>
        dsimp only; repeat' peel_jp
        (with_reducible apply From.applyEffect)
        exact (hk0.trans (RefKept.copyToUser hcp)).trans (RefKept.modifyTty u _ _)

theorem Yields.read (args : Files.Read.Arguments) : Yields (Files.Read.execute args) := by
  unfold Files.Read.execute
  apply Ends.yields; intro k
  apply Ends.getContext; intro ctx hk
  peel_jp
  refine Ends.seq (From.of_action Action.table) fun tab => ?_
  refine Ends.seq (From.of_action Action.space) fun sp => ?_
  refine Ends.seq (From.of_action (Action.descriptorContext? ctx.kernel tab _)) fun md => ?_
  cases md with
  | none => dsimp only; exact Ends.of_yields (Yields.ret _)
  | some d =>
    dsimp only
    refine Ends.seq (From.of_action (Action.checkRead "read" d _ _)) fun chk => ?_
    cases chk with
    | error _ => dsimp only; exact Ends.of_yields (Yields.ret _)
    | ok acc =>
      dsimp only
      unfold Files.FileOperations.read
      with_reducible apply Ends.seq_pure
      split
      · unfold Files.Read.executeFile
        cases hfc : Files.fileContext? ctx.kernel d with
        | none => exact Ends.of_yields (Yields.stop _)
        | some fc =>
          refine Ends.seq (From.of_action (Action.gapOnDeviceNodeOrDevtmpfsFile _ _)) fun _ => ?_
          split
          · split
            · refine Ends.seq (From.of_action (Action.gapOnDirectTransfer _ _)) fun _ => ?_
              peel_jp
              with_reducible apply Ends.ite
              · exact Ends.of_yields (Yields.ret _)
              · peel_jp; peel_jp
                · peel_jp
                  · refine Ends.seq (From.of_action (Action.readTransferChoice _ _ _ _ _)) fun ch => ?_
                    intro c0 last out prior ran
                    rw [StateT.run_map] at ran
                    cases he : (Files.Read.effect ctx.kernel (.file _) ch).run c0 with
                    | error e => rw [he] at ran; cases ran
                    | ok p =>
                      rw [he] at ran; cases ran
                      exact ⟨Action.readEffect k ctx.kernel hk (.file _) ch prior he,
                        fun _ _ h => by cases h⟩
                  · split
                    · unfold Files.ReadRegularContext.checkDestination
                      exact Ends.seq (From.of_action (Action.access .write _ _)) fun _ => by use_jp
                    · exact Ends.seq (From.of_action (Action.access .write _ _)) fun _ => by use_jp
                · with_reducible apply Ends.ite
                  · exact Ends.seq_stop _ _
                  · use_jp
            · exact Ends.of_yields (Yields.ret _)
          · exact Ends.of_yields (Yields.ret _)
      · unfold Files.Read.executeTty
        repeat' first
          | peel_jp
          | use_jp
          | with_reducible apply Ends.ite
          | with_reducible apply Ends.seq_pure
          | with_reducible apply Ends.seq_stop
          | ((with_reducible apply Ends.seq (From.of_action (Action.access .write _ _))); intro _)
          | ((with_reducible apply Ends.of_yields); exact Yields.ret _)
          | ((with_reducible apply Ends.of_yields); exact Yields.stop _)
          | (intro c0 last out prior ran;
             rw [StateT.run_map] at ran
             cases he : (Files.Read.effect ctx.kernel (.tty _) ()).run c0 with
             | error e => rw [he] at ran; cases ran
             | ok p =>
               rw [he] at ran; cases ran
               exact ⟨Action.readEffect k ctx.kernel hk (.tty _) () prior he, fun _ _ h => by cases h⟩)
          | split
      · exact Ends.of_yields (Yields.eventfdRead _ _ _ _ _)
      · exact Ends.of_yields (Yields.timerfdRead _ _ _ _ _)
      · exact Ends.of_yields (Yields.pipeRead _ _ _ _ _)
      · rename_i df _
        cases df with
        | null _ =>
          unfold DriverFile.read?
          exact Ends.of_yields (Yields.bind (Action.ret _) fun _ => Yields.ret _)
        | kvm _ | nsm _ =>
          unfold DriverFile.read? DriverFile.transferGap
          exact Ends.of_yields (Yields.stop _)
      · exact Ends.ite (Ends.of_yields (Yields.ret _)) (Ends.of_yields (Yields.transferReceive _ _))
      · exact Ends.of_yields (Yields.stop _)
      · exact Ends.of_yields (Yields.stop _)

theorem Yields.readv (args : Files.Readv.Arguments) : Yields (Files.Readv.execute args) := by
  have hreadvCh {t : FileTable} (k : KernelData) (c : Files.Readv.Context k t)
      (r : Option (Files.ReadIovecRegularContext k c.toTransfer)) :
      Action (Files.Readv.Choice.read k c r) := by
    unfold Files.Readv.Choice.read; repeat' ref_step
  have hreadvEff {t : FileTable} (k0 k : KernelData) (hk0 : RefKept k0 k) (c : Files.Readv.Context k t)
      (ch : Files.Readv.Choice k c) : From k0 (Files.Readv.effect k c ch) := by
    unfold Files.Readv.effect; dsimp only
    cases ch with
    | failedBeforeTransfer _ => dsimp only; exact From.of_action (Action.ret _)
    | transferred _ =>
      dsimp only; repeat' peel_jp
      cases hcp : Files.writeIovecBytes k c.iovecs.buffers _ with
      | none => dsimp only; (with_reducible apply From.of_action); exact Action.stop _
      | some u =>
        dsimp only
        exact From.applyEffect _ (hk0.trans (RefKept.setOpenFileOffsetFrom c.openFilePresent (RefKept.writeIovecBytes _ hcp) _))
    | stoppedDuringTransfer _ =>
      dsimp only; repeat' peel_jp
      cases hcp : Files.writeIovecBytes k c.iovecs.buffers _ with
      | none => dsimp only; (with_reducible apply From.of_action); exact Action.stop _
      | some u =>
        dsimp only
        exact From.ite (From.applyEffect _ (hk0.trans (RefKept.writeIovecBytes _ hcp)))
          (From.applyEffect _ (hk0.trans (RefKept.setOpenFileOffsetFrom c.openFilePresent (RefKept.writeIovecBytes _ hcp) _)))
  unfold Files.Readv.execute
  apply Ends.yields; intro k
  apply Ends.getContext; intro ctx hk
  peel_jp
  refine Ends.seq (From.of_action Action.table) fun tab => ?_
  refine Ends.seq (From.of_action Action.space) fun sp => ?_
  refine Ends.seq (From.of_action (Action.descriptorContext? ctx.kernel tab _)) fun md => ?_
  cases md with
  | none => dsimp only; exact Ends.of_yields (Yields.ret _)
  | some d =>
    dsimp only
    refine Ends.seq (From.of_action (Action.checkReadVector "readv" d)) fun chk => ?_
    cases chk with
    | error _ => dsimp only; exact Ends.of_yields (Yields.ret _)
    | ok _ =>
      dsimp only
      unfold Files.FileOperations.readv
      cases ht : d.openFile.target with
      | file _ =>
        have hfile : From k (Files.Readv.executeFile d sp args.vector args.count) := by
          unfold Files.Readv.executeFile
          refine From.seq (From.of_action (Action.importUserIovecs _ _)) fun imp => ?_
          cases imp with
          | failed _ => dsimp only; exact From.of_action (Action.ret _)
          | empty => dsimp only; exact From.of_action (Action.ret _)
          | imported iovs =>
            dsimp only
            with_reducible apply From.seq_pure
            cases hfc : Files.fileContext? ctx.kernel d with
            | none => dsimp only; exact From.of_action (Action.stop _)
            | some fc =>
              dsimp only
              refine From.seq (From.of_action (Action.gapOnDeviceNodeOrDevtmpfsFile _ _)) fun _ => ?_
              split
              · split
                · refine From.seq (From.of_action (Action.gapOnDirectTransfer _ _)) fun _ => ?_
                  with_reducible apply From.ite
                  · exact From.of_action (Action.ret _)
                  · with_reducible apply From.ite
                    · exact From.seq_stop _ _
                    · split
                      · unfold Files.ReadIovecRegularContext.checkDestination
                        refine From.seq (From.of_action (Action.checkIovecsAccess .write _ _)) fun _ => ?_
                        refine From.seq (From.of_action (hreadvCh ctx.kernel _ _)) fun ch => ?_
                        exact hreadvEff k ctx.kernel hk _ ch
                      · refine From.seq (From.of_action (hreadvCh ctx.kernel _ _)) fun ch => ?_
                        exact hreadvEff k ctx.kernel hk _ ch
                · exact From.of_action (Action.ret _)
              · exact From.of_action (Action.ret _)
        intro c0 last out prior ran
        rw [StateT.run_map] at ran
        cases he : (Files.Readv.executeFile d sp args.vector args.count).run c0 with
        | error e => rw [he] at ran; cases ran
        | ok p =>
          rw [he] at ran; cases ran
          exact ⟨hfile prior he, fun _ _ h => by cases h⟩
      | driver df =>
        cases df with
        | null _ =>
          unfold DriverFile.read?
          exact Ends.of_yields (Yields.bind (Action.importUserIovecs _ _) fun imp => by
            cases imp with
            | failed _ => exact Yields.ret _
            | empty => exact Yields.ret _
            | imported _ => exact Yields.bind (Action.ret _) fun _ => Yields.ret _)
        | kvm _ | nsm _ =>
          unfold DriverFile.read? DriverFile.transferGap
          exact Ends.of_yields (Yields.stop _)
      | pipe id => exact Ends.of_yields (Yields.pipeVector _ _ id _ _ false)
      | socket _ => exact Ends.of_yields (Yields.transferVector _ _ _ _ false)
      | tty _ | eventfd _ | timerfd _ | epoll _ | external => exact Ends.of_yields (Yields.stop _)

private theorem NoKvm.grow {k : KernelData} (nk : VM.NoKvm k) (id start count perms kind) :
    VM.NoKvm (StackGrowth.grow k id start count perms kind) := by
  unfold StackGrowth.grow
  split <;> exact ⟨nk.files, nk.vms⟩

private theorem Action.nsmIoctl (cmd addr : BitVec 64) : Action (Nsm.ioctl cmd addr) := by
  have hchoice (n : Nat) : Action (Nsm.Choice.read n) := by
    unfold Nsm.Choice.read; repeat' choice_step
  unfold Nsm.ioctl
  repeat' first
    | with_reducible apply hchoice
    | with_reducible apply Action.readBytes
    | with_reducible apply Action.writeBytes
    | rref_step

private theorem Action.winsizeIoctl (arg : BitVec 64) : Action (Ioctl.Winsize.execute arg) := by
  have hread : Action Ioctl.Winsize.Choice.read := by
    unfold Ioctl.Winsize.Choice.read
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Ioctl.Winsize `LinuxUser.Syscalls.Ioctl.Winsize.Choice.readField))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Ioctl.Winsize `LinuxUser.Syscalls.Ioctl.Winsize.Choice.fieldOf))))
    repeat' rref_step
  unfold Ioctl.Winsize.execute
  with_reducible apply Action.bind
  · exact hread
  · intro ch
    cases ch with
    | hungUp => dsimp only; exact Action.ret _
    | reported _ _ =>
      dsimp only
      with_reducible apply Action.bind
      · exact Action.writeCount _ _ _ _
      · intro _; exact Action.ret _

private theorem Action.tcgetsIoctl (id : TtyId) (arg : BitVec 64) :
    Action (Ioctl.Termios.tcgets id arg) := by
  unfold Ioctl.Termios.tcgets
  repeat' first
    | with_reducible apply Action.discard
    | with_reducible apply Action.require
    | with_reducible apply Action.mapConst
    | with_reducible apply Action.writeBytes
    | rref_step

private theorem Action.tcsetsIoctl (id : TtyId) (arg : BitVec 64) :
    Action (Ioctl.Termios.tcsets id arg) := by
  unfold Ioctl.Termios.tcsets
  repeat' first
    | with_reducible apply Action.discard
    | with_reducible apply Action.require
    | with_reducible apply Action.readBytes
    | ((with_reducible apply Action.modifyKernel); intro _; exact (RefKept.modifyTty _ _ _).trans (RefKept.notifyTty _ _ _))
    | rref_step

theorem Yields.ioctl_nokvm (args : Ioctl.Arguments) {k : KernelData} (nk : VM.NoKvm k)
    {ctx last out} (hk : ctx.kernel = k)
    (ran : (growingStacks (Ioctl.execute args)).run ctx = .ok (out, last)) :
    RefKept k last.kernel ∧ NoRestore out := by
  have hbody (state : KernelData) (nk_s : VM.NoKvm state) :
      ∀ {c l o}, c.kernel = state → (Ioctl.execute args).run c = .ok (o, l) →
        RefKept state l.kernel ∧ NoRestore o := by
    intro c l o hc hrun
    unfold Ioctl.execute at hrun
    obtain ⟨c1, c2, hget, hrun⟩ := run_bind_ok hrun
    cases hget
    obtain ⟨tab, c3, htab, hrun⟩ := run_bind_ok hrun
    have hm1 : RefKept c.kernel c3.kernel := Action.table htab
    obtain ⟨md, c4, hmd, hrun⟩ := run_bind_ok hrun
    have hm2 : RefKept c.kernel c4.kernel := hm1.trans (Action.descriptorContext? _ _ _ hmd)
    cases md with
    | none => cases hrun; exact ⟨hc ▸ hm2, fun _ _ h => by cases h⟩
    | some d =>
      have hend : Ends state (Files.FileOperations.ioctl d (args.request.setWidth 64) args.argument) := by
        unfold Files.FileOperations.ioctl
        cases ht : d.openFile.target with
        | driver df =>
          refine Ends.ite (Ends.of_yields (Yields.ret _)) ?_
          cases df with
          | null _ =>
            unfold DriverFile.ioctl
            exact Ends.ite (Ends.of_yields (Yields.ret _)) (Ends.of_yields (Yields.stop _))
          | nsm _ =>
            unfold DriverFile.ioctl
            exact Ends.of_yields (Yields.of_returning (Action.nsmIoctl _ _))
          | kvm o =>
            exact False.elim (nk_s.files d.entry.openFileId d.openFile (hc ▸ d.openFilePresent) o ht)
        | file _ =>
          exact Ends.ite (Ends.of_yields (Yields.ret _)) (Ends.of_yields (Yields.stop _))
        | tty id =>
          refine Ends.ite ?_ (Ends.of_yields (Yields.stop _))
          refine Ends.ite ?_ ?_
          · split <;> exact Ends.of_yields (Yields.bind (Action.winsizeIoctl _) fun _ => Yields.ret _)
          · refine Ends.ite (Ends.of_yields (Yields.bind (Action.tcgetsIoctl id _) fun _ => Yields.ret _)) ?_
            exact Ends.ite (Ends.of_yields (Yields.bind (Action.tcsetsIoctl id _) fun _ => Yields.ret _))
              (Ends.of_yields (Yields.stop _))
        | pipe _ =>
          exact Ends.ite (Ends.of_yields (Yields.ret _)) (Ends.of_yields (Yields.stop _))
        | socket _ | external | eventfd _ | timerfd _ | epoll _ => exact Ends.of_yields (Yields.stop _)
      exact hend (hc ▸ hm2) hrun
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize answersEq : ctx.answers = answers at ran
  rw [hk] at ran
  clear fuelEq answersEq hk
  induction fuel generalizing k answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · rename_i stack mapping
        obtain ⟨hm, hnr⟩ := ih (NoKvm.grow nk _ _ _ _ _) _ ran
        exact ⟨(RefKept.grow k _ _ _ _ _ (fun _ old => mapping_file_bound old mapping)).trans hm, hnr⟩
      · contradiction
    · rename_i val mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      have ⟨hm, hnr⟩ := hbody k nk rfl ok
      exact ⟨hm, hnr⟩
    · contradiction

theorem Yields.pause : Yields Pause.execute := Yields.block .pause

expose_eqn LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.pointers.loop as execve_pointers_loop_eq

open Lean Meta Elab Tactic in
/-- Zeta-reduce an outer join point with a `PendingExec` or an `Option Loader.Interpreter` parameter,
so that each call site's pending exec, and the interpreter it pins (lean-x86), stays visible. -/
elab "inline_exec_jp" : tactic => withMainContext do
  let mvarId ← getMainGoal
  let target := (← instantiateMVars (← mvarId.getType)).consumeMData
  let fn := target.getAppFn
  let args := target.getAppArgs
  if args.isEmpty then throwError "inline_exec_jp: not an application"
  let op := args.back!.consumeMData.headBeta
  let .letE _ ty val body _ := op | throwError "inline_exec_jp: not a let"
  let pins ← forallTelescope ty fun xs _ => xs.anyM fun x => do
    let dom := (← whnfR (← inferType x)).consumeMData
    return dom.isConstOf ``LinuxUser.PendingExec ||
      (dom.isAppOfArity ``Option 1 && dom.appArg!.consumeMData.isConstOf ``LinuxUser.Loader.Interpreter)
  unless pins do
    throwError "inline_exec_jp: not a PendingExec join point"
  let m' ← mkFreshExprMVar (mkAppN fn (args.pop.push (body.instantiate1 val)))
  mvarId.assign m'
  replaceMainGoal [m'.mvarId!]

/-- A file the tree of a kernel reached from `k0` holds is below `k0`'s cursor. -/
private theorem file_below_of_contents {k0 k : KernelData} {file : FileId} {c : FileContents}
    (h : k.fileSystem.contents.get? file = some c) (hk : RefKept k0 k) :
    Kept k0.fileSystem.nextFile k0 → file < k0.fileSystem.nextFile := fun old => by
  obtain ⟨_, mid, _⟩ := hk.step old
  exact mid.tree.contents _ (Std.TreeMap.mem_keys.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr
    (Option.isSome_iff_exists.mpr ⟨_, by simpa only [Std.TreeMap.get?_eq_getElem?] using h⟩)))

private theorem From.modifyKernelFrom {k0 : KernelData} {f : KernelData → KernelData}
    (h : ∀ k, RefKept k0 k → RefKept k0 (f k)) : From k0 (Syscalls.modifyKernel f) := by
  rintro ctx _ _ prior ⟨⟩; exact h _ prior

/-- An interpreter `Loader.readInterpreterFile` read is a file of the tree. -/
private theorem interpreter_contents {file fs backing} {opened : Loader.Interpreter}
    (h : Loader.readInterpreterFile file fs backing = .ok opened) :
    ∃ c, fs.contents.get? opened.file = some c := by
  unfold Loader.readInterpreterFile at h
  cases hc : fs.contents.get? file with
  | none => simp only [hc] at h <;> cases h
  | some contents =>
    simp only [hc] at h
    repeat' first
      | (cases h; done)
      | (cases h; exact ⟨contents, hc⟩)
      | split at h
      | (simp only [bind, Except.bind, pure, Except.pure] at h)

/-- The files a pending exec pins (`PendingExec.files`: the executable, and the interpreter when
there is one), each read from the tree of a kernel reached from `k0`, are below `k0`'s cursor. -/
private theorem files_below {k0 k : KernelData} {file : FileId} {c : FileContents} {w : PendingExec}
    (exe : k.fileSystem.contents.get? file = some c) (hk : RefKept k0 k)
    (has : ∀ id ∈ w.files, id = file ∨ ∃ c, k.fileSystem.contents.get? id = some c) :
    Kept k0.fileSystem.nextFile k0 → ∀ id ∈ w.files, id < k0.fileSystem.nextFile := by
  intro old id mem
  rcases has id mem with rfl | ⟨_, h⟩
  · exact file_below_of_contents exe hk old
  · exact file_below_of_contents h hk old

/-- `files_below` at a step of `Yields.execve`: the executable's contents and the interpreter read
are hypotheses of the walk. -/
local macro "exec_small" : term => `(files_below (by assumption) (by assumption) (by
    intro id mem
    simp only [PendingExec.files, Option.toList, Option.map, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at mem
    -- Names bound inside this macro are hygienic (an `rfl` pattern would only name the equation).
    cases mem <;> (try subst_vars) <;>
      first | exact .inl rfl | exact .inr (interpreter_contents (by assumption)) | fail "exec_small"))

/-- Registering a pending exec whose files are below the cursor of `k0`. -/
private theorem RefKept.insertExecFrom {k0 k : KernelData} (hk : RefKept k0 k) {w : PendingExec}
    (small : Kept k0.fileSystem.nextFile k0 → ∀ id ∈ w.files, id < k0.fileSystem.nextFile)
    (id : Tid) :
    RefKept k0 { k with pendingExecs := k.pendingExecs.insert id w } := by
  refine ⟨fun old => ?_⟩
  obtain ⟨cur, mid, vs⟩ := hk.step old
  refine ⟨cur, ⟨mid.tree, mid.cwd, mid.opened, mid.spaces, ?_⟩,
    vsock_of_sockets rfl vs⟩
  rintro ⟨t, p⟩ mem
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change (k.pendingExecs.insert id w)[t]? = some p at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact small old
  · exact mid.execs _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

/-- A step that only reads (`LinuxLemmas.Execve.Reads`) keeps the reference bound. -/
theorem Action.of_reads {α : Type} {op : SysM α} (reads : LinuxLemmas.Execve.Reads op) : Action op := by
  intro ctx last v ran
  rw [reads ran]
  exact RefKept.refl _

set_option maxHeartbeats 4000000 in
/-- `execve` by any caller (lean-x86): the path, executable, interpreter, argument and loader
reads only read (`LinuxLemmas.Execve`); the caller's task row, the peers' queued exits and their schedule
(`LinuxLemmas.ExecvePeers`) keep the bound, and the pending exec pins only files of the tree. -/
theorem Yields.execve (raw : RawArguments) : Yields (Execve.execute raw) := by
  have hpeerSched (c : Tid) (ps : List (Tid × Task)) :
      Action ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.runPeerSchedule) c ps) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.runPeerSchedule))))
    repeat' first
      | with_reducible exact Action.of_reads (LinuxLemmas.Execve.Reads.map _ (LinuxLemmas.Execve.Reads.peerOrder _))
      | ((with_reducible apply Action.forIn_list); intro _ _; repeat' first | with_reducible apply Action.exitRunStages | rref_step)
      | rref_step
  have hrefuse (f : Loader.Failure) :
      Yields ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.refuse) f) := by
    cases f <;>
      (run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.refuse))))) <;>
      first | exact Yields.ret _ | exact Yields.stop _
  have hbeg (ps : List (Tid × Task)) (k0 : KernelData) :
      RefKept k0 (ps.foldl (fun k x => Exit.beginThread k x.1 x.2 (ExitStatus.exited 0) false) k0) :=
    List.foldlRecOn (motive := RefKept k0) ps _ (b := k0) (RefKept.refl k0) fun u prev p _ =>
      prev.trans (RefKept.beginThread u p.1 p.2 (ExitStatus.exited 0) false)
  unfold Execve.execute
  apply Ends.yields; intro k0
  repeat' first
    | inline_exec_jp
    | exact Ends.execveComplete _ exec_small
    | exact From.modifyKernelFrom (fun k hk => RefKept.insertExecFrom (hk.trans (hbeg _ k)) exec_small _)
    | peel_jp
    | use_jp
    | exact Ends.of_yields (hrefuse _)
    | exact Ends.of_yields (Yields.ret _)
    | exact Ends.of_yields (Yields.stop _)
    | exact Ends.of_yields Yields.blocked
    | exact Ends.of_yields Yields.exits
    | exact Ends.of_yields (Yields.executes _ _)
    | with_reducible apply Ends.seq_pure
    | with_reducible apply Ends.seq_stop
    | with_reducible refine Ends.getContext _ (fun _ _ => ?_)
    | with_reducible apply Ends.ite
    | with_reducible apply Ends.branch
    | with_reducible refine Ends.seq ?_ (fun _ => ?_)
    | with_reducible apply From.of_action
    | with_reducible exact Action.copyPathAllocation
    | with_reducible apply Action.checkUserString
    | with_reducible exact Action.space
    | with_reducible exact Action.task
    | with_reducible exact Action.process
    | with_reducible exact Action.current
    | with_reducible exact Action.of_reads LinuxLemmas.Execve.Reads.peekError
    | with_reducible exact Action.of_reads (LinuxLemmas.Execve.reads_openExecutable _ _)
    | with_reducible exact Action.of_reads (LinuxLemmas.Execve.reads_input ..)
    | with_reducible exact Action.of_reads (LinuxLemmas.Execve.Reads.readIfNext _)
    | with_reducible exact Action.of_reads LinuxLemmas.Execve.Reads.interpreterOpenFailure
    | with_reducible exact Action.of_reads (LinuxLemmas.Execve.Reads.choice _)
    | with_reducible exact Action.of_reads LinuxLemmas.Execve.Reads.yieldChoice
    | with_reducible apply hpeerSched
    | with_reducible apply Action.require
    | with_reducible apply Action.requireThat
    | with_reducible apply Action.discard
    | with_reducible apply Action.mapConst
    | with_reducible apply Action.modifyCurrentTask
    | rref_step

theorem Yields.kill (raw : RawArguments) : Yields (Kill.execute raw) := by
  have hext (sig : Nat) (known capable : Bool) : Action (Kill.ExternalChoice.read? sig known capable) := by
    unfold Kill.ExternalChoice.read?; repeat' choice_step
  unfold Kill.execute
  apply Ends.yields; intro k
  repeat' peel_jp
  with_reducible apply Ends.ite
  · exact Ends.of_yields (Yields.ret _)
  · with_reducible apply Ends.ite
    · exact Ends.of_yields (Yields.stop _)
    · apply Ends.getContext; intro ctx hk
      peel_jp
      refine Ends.seq (From.of_action Action.task) fun sender => ?_
      repeat' peel_jp
      cases htg : ctx.kernel.signalGroup? _ with
      | none =>
        dsimp only; refine Ends.of_yields ?_; repeat' first | with_reducible apply hext | rref_yield
      | some target =>
        dsimp only
        cases hgp : ctx.kernel.process? target with
        | none => dsimp only; exact Ends.of_yields (Yields.stop _)
        | some group =>
          dsimp only
          repeat' first
            | peel_jp
            | use_jp
            | with_reducible apply Ends.ite
            | with_reducible apply Ends.seq_stop
            | ((with_reducible apply Ends.of_yields); exact Yields.ret _)
            | ((with_reducible apply Ends.of_yields); exact Yields.stop _)
            | ((with_reducible apply Ends.seq (From.of_action (Action.sendSignalDiscardInitStop target _))); intro _)
            | ((with_reducible apply Ends.seq (From.of_action (Action.sendSignalAction group _))); intro _)
            | ((with_reducible apply Ends.seq (From.of_action (Action.sendSignalIgnored ctx.kernel target _ _ _))); intro _)
            | ((with_reducible apply Ends.seq (From.of_action (Action.sendSignalQueueEntry sender sender.process group _ _ Signal.SI_USER)));
               intro rinfo; cases rinfo with
               | error _ => dsimp only; exact Ends.of_yields (Yields.ret _)
               | ok info =>
                 try dsimp only
                 with_reducible apply Ends.seq_pure
                 repeat' peel_jp
                 (with_reducible apply Ends.seq)
                 · (with_reducible apply From.set)
                   exact (hk.trans (RefKept.wakeForSignal _ _ _ _)).trans
                     (RefKept.modifyProcess _ _ _ (fun _ => rfl))
                 · intro _
                   refine Ends.of_yields ?_
                   repeat' first
                     | (unfold SendSignal.killCaller; exact Yields.exitFatal _ _)
                     | with_reducible apply Yields.exitFatal
                     | ((with_reducible apply Action.modifyKernel); intro _; exact RefKept.modifyProcess _ _ _ (fun _ => rfl))
                     | rref_yield)
            | split

/-! ## Section 4: `Write` (1) and `Writev` (20) -/

/-- The privilege drop of a write changes one existing metadata row. -/
theorem RefKept.removeFilePrivileges (k : KernelData) (file : FileId) (cred : Credentials) :
    RefKept k (k.removeFilePrivileges file cred) := by
  refine ⟨fun ⟨old, vs⟩ => ⟨rfl, ⟨⟨old.tree.contents, ?_, old.tree.dirs⟩, old.cwd, old.opened, old.spaces, old.execs⟩, vsock_of_sockets rfl vs⟩⟩
  intro x hx
  exact old.tree.metaKeys x (Std.TreeMap.mem_keys.mpr (Std.TreeMap.mem_modify.mp (Std.TreeMap.mem_keys.mp hx)))

theorem Ends.map_returns {k : KernelData} {op : SysM (BitVec 64)} (h : From k op) :
    Ends k (Outcome.returns <$> op) := by
  intro ctx last out prior ran
  rw [StateT.run_map] at ran
  cases hr : op.run ctx with
  | error e => rw [hr] at ran; cases ran
  | ok p =>
    rw [hr] at ran; cases ran
    exact ⟨h prior hr, fun _ _ hc => by cases hc⟩

private theorem From.writeRefusal? (k0 k : KernelData) (hk0 : RefKept k0 k) (call : String)
    (md : FileMetadata) (cred : Credentials) (file : FileId) (of : OpenFile) (lim : ResourceLimit)
    (seals : FileSeals) (sz pos req : Nat) (sf : Bool) (chk : Nat → SysM Unit)
    (hchk : ∀ n, Action (chk n)) :
    From k0 (Files.writeRefusal? k call md cred file of lim seals sz pos req sf chk) := by
  unfold Files.writeRefusal?
  refine From.seq (From.of_action (Action.limitRefusal? md of lim pos req)) fun opt => ?_
  cases opt with
  | some _ => dsimp only; exact From.of_action (Action.ret _)
  | none =>
    dsimp only
    apply From.ite
    · refine From.seq (From.of_action (Action.requireHolds _ _)) fun _ => ?_
      refine From.seq (From.of_action (Action.writeErrorBeforeSeal _ _)) fun _ => ?_
      refine From.seq (From.applyEffect _ (hk0.trans (RefKept.removeFilePrivileges k file cred))) fun _ => ?_
      exact From.of_action (Action.ret _)
    · apply From.ite
      · exact From.of_action (Action.stop _)
      · refine From.seq (From.of_action (hchk _)) fun _ => From.of_action (Action.ret none)

private theorem RefKept.writeEffect {t : FileTable} (k : KernelData)
    (c : Files.Write.Context k t) (ch : Files.Write.Choice k c) :
    RefKept k (Files.Write.effect k c ch).kernel := by
  cases c with
  | tty tc =>
    cases ch <;> simp only [Files.Write.effect, tty_write_eq] <;>
      repeat' first | exact RefKept.refl _ | exact RefKept.of_fields | split
  | file fc =>
    cases ch <;> simp only [Files.Write.effect, file_write_eq]
    all_goals
      repeat' first
        | exact RefKept.refl _
        | exact RefKept.removeFilePrivileges k _ _
        | exact (RefKept.writeFile k _ _ _).trans (RefKept.removeFilePrivileges _ _ _)
        | exact RefKept.setOpenFileOffsetFrom fc.openFilePresent
            ((RefKept.writeFile k _ _ _).trans (RefKept.removeFilePrivileges _ _ _)) _
        | split

private theorem RefKept.writevEffect {t : FileTable} (k : KernelData)
    (c : Files.Writev.Context k t) (ch : Files.Writev.Choice k c) :
    RefKept k (Files.Writev.effect k c ch).kernel := by
  cases c with
  | tty tc =>
    unfold Files.Writev.effect; dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.TtyTarget.effect))))
    cases ch <;> dsimp only <;>
      repeat' first | exact RefKept.refl _ | exact RefKept.of_fields | split
  | file fc =>
    unfold Files.Writev.effect; dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
    cases ch with
    | failedBeforeTransfer f =>
      dsimp only
      split
      · exact RefKept.removeFilePrivileges k _ _
      · exact RefKept.refl _
    | transferred s =>
      dsimp only
      split
      · exact RefKept.refl _
      · exact RefKept.setOpenFileOffsetFrom fc.openFilePresent
          ((RefKept.writeFile k _ _ _).trans (RefKept.removeFilePrivileges _ _ _)) _
    | stoppedDuringTransfer s =>
      dsimp only
      split
      · exact (RefKept.writeFile k _ _ _).trans (RefKept.removeFilePrivileges _ _ _)
      · exact RefKept.setOpenFileOffsetFrom fc.openFilePresent
          ((RefKept.writeFile k _ _ _).trans (RefKept.removeFilePrivileges _ _ _)) _

theorem Yields.write (args : Files.Write.Arguments) : Yields (Files.Write.execute args) := by
  unfold Files.Write.execute
  apply Ends.yields; intro k
  apply Ends.getContext; intro ctx hk
  peel_jp
  refine Ends.seq (From.of_action Action.table) fun tab => ?_
  refine Ends.seq (From.of_action Action.space) fun sp => ?_
  refine Ends.seq (From.of_action (Action.descriptorContext? ctx.kernel tab _)) fun md => ?_
  cases md with
  | none => dsimp only; exact Ends.of_yields (Yields.ret _)
  | some d =>
    dsimp only
    refine Ends.seq (From.of_action (Action.checkWrite "write" d _ _)) fun chk => ?_
    cases chk with
    | error _ => dsimp only; exact Ends.of_yields (Yields.ret _)
    | ok acc =>
      dsimp only
      unfold Files.FileOperations.write
      with_reducible apply Ends.seq_pure
      split
      · unfold Files.Write.executeFile
        cases hfc : Files.fileContext? ctx.kernel d with
        | none => exact Ends.of_yields (Yields.stop _)
        | some fc =>
          refine Ends.seq (From.of_action (Action.gapOnDeviceNodeOrDevtmpfsFile _ _)) fun _ => ?_
          split
          · split
            · with_reducible apply Ends.ite
              · exact Ends.of_yields (Yields.ret _)
              · refine Ends.seq (From.of_action (Action.gapOnDirectTransfer _ _)) fun _ => ?_
                refine Ends.seq (From.of_action (Action.immutableRefusalM _ _)) fun imm => ?_
                cases imm with
                | some _ => exact Ends.of_yields (Yields.ret _)
                | none =>
                  try dsimp only
                  refine Ends.seq (From.of_action (Action.resourceLimit RLIMIT_FSIZE)) fun lim => ?_
                  refine Ends.seq (From.of_action Action.task) fun task => ?_
                  repeat' peel_jp
                  split
                  · rename_i known _
                    have href : From k (known.refusal? "write" fc.metadata task.credentials) := by
                      unfold Files.WriteKnownContext.refusal?
                      exact From.writeRefusal? k ctx.kernel hk "write" fc.metadata task.credentials
                        _ _ _ _ _ _ _ _ _ (fun _ => Action.access .read _ _)
                    with_reducible apply Ends.seq href
                    intro opt
                    cases opt with
                    | some _ => exact Ends.of_yields (Yields.ret _)
                    | none =>
                      try peel_jp
                      refine Ends.seq (From.of_action (Action.writeTransferChoice _ _ _ _ _ _)) fun ch => ?_
                      (with_reducible apply Ends.map_returns)
                      (with_reducible apply From.applyEffect)
                      apply hk.trans; apply RefKept.writeEffect
                  · try dsimp only
                    split
                    · (with_reducible apply Ends.seq (From.of_action (Action.limitRefusal? _ _ _ _ _))); intro opt
                      cases opt with
                      | some _ => exact Ends.of_yields (Yields.ret _)
                      | none =>
                        (with_reducible apply Ends.seq (From.of_action (Action.requireUnsealedWrite _ _))); intro _
                        (with_reducible apply Ends.seq (From.of_action (Action.access .read _ _))); intro _
                        (with_reducible apply Ends.seq (From.of_action (Action.writeTransferChoice _ _ _ _ _ _))); intro ch
                        (with_reducible apply Ends.map_returns); (with_reducible apply From.applyEffect)
                        apply hk.trans; apply RefKept.writeEffect
                    · (with_reducible apply Ends.seq (From.of_action (Action.requireUnsealedWrite _ _))); intro _
                      (with_reducible apply Ends.seq (From.of_action (Action.access .read _ _))); intro _
                      (with_reducible apply Ends.seq (From.of_action (Action.writeTransferChoice _ _ _ _ _ _))); intro ch
                      (with_reducible apply Ends.map_returns); (with_reducible apply From.applyEffect)
                      apply hk.trans; apply RefKept.writeEffect
            · exact Ends.of_yields (Yields.ret _)
          · exact Ends.of_yields (Yields.ret _)
      · unfold Files.Write.executeTty
        split
        · peel_jp
          · refine Ends.seq (From.of_action (Action.ttyWriteChoice _ _ _ _ (fun _ => Action.access .read _ _))) fun ch => ?_
            (with_reducible apply Ends.map_returns)
            (with_reducible apply From.applyEffect)
            apply hk.trans
            apply RefKept.writeEffect
          · split
            · use_jp
            · exact Ends.seq_stop _ _
        · exact Ends.of_yields (Yields.stop _)
      · exact Ends.of_yields (Yields.eventfdWrite _ _ _ _ _)
      · exact Ends.of_yields (Yields.pipeWrite _ _ _ _ _)
      · rename_i df _
        cases df with
        | null _ =>
          unfold DriverFile.write?
          exact Ends.of_yields (Yields.bind (Action.ret _) fun _ => Yields.ret _)
        | kvm _ | nsm _ =>
          unfold DriverFile.write? DriverFile.transferGap
          exact Ends.of_yields (Yields.stop _)
      · exact Ends.of_yields (Yields.transferSend _)
      · exact Ends.of_yields (Yields.stop _)
      · exact Ends.of_yields (Yields.stop _)
      · exact Ends.of_yields (Yields.stop _)

theorem Yields.writev (args : Files.Writev.Arguments) : Yields (Files.Writev.execute args) := by
  unfold Files.Writev.execute
  apply Ends.yields; intro k
  apply Ends.getContext; intro ctx hk
  peel_jp
  refine Ends.seq (From.of_action Action.table) fun tab => ?_
  refine Ends.seq (From.of_action Action.space) fun sp => ?_
  refine Ends.seq (From.of_action (Action.descriptorContext? ctx.kernel tab _)) fun md => ?_
  cases md with
  | none => dsimp only; exact Ends.of_yields (Yields.ret _)
  | some d =>
    dsimp only
    refine Ends.seq (From.of_action (Action.checkWriteVector "writev" d)) fun chk => ?_
    cases chk with
    | error _ => dsimp only; exact Ends.of_yields (Yields.ret _)
    | ok acc =>
      dsimp only
      unfold Files.FileOperations.writev
      with_reducible apply Ends.seq_pure
      split
      · apply Ends.map_returns
        unfold Files.Writev.executeFile
        refine From.seq (From.of_action (Action.importUserIovecs _ _)) fun imp => ?_
        cases imp with
        | failed _ => exact From.of_action (Action.ret _)
        | empty => exact From.of_action (Action.ret _)
        | imported iovs =>
          dsimp only
          with_reducible apply From.seq_pure
          cases hfc : Files.fileContext? ctx.kernel d with
          | none => exact From.of_action (Action.stop _)
          | some fc =>
            refine From.seq (From.of_action (Action.gapOnDeviceNodeOrDevtmpfsFile _ _)) fun _ => ?_
            split
            · split
              · with_reducible apply From.ite
                · exact From.of_action (Action.ret _)
                · refine From.seq (From.of_action (Action.gapOnDirectTransfer _ _)) fun _ => ?_
                  refine From.seq (From.of_action (Action.immutableRefusalM _ _)) fun imm => ?_
                  cases imm with
                  | some _ => exact From.of_action (Action.ret _)
                  | none =>
                    try dsimp only
                    refine From.seq (From.of_action (Action.resourceLimit RLIMIT_FSIZE)) fun lim => ?_
                    refine From.seq (From.of_action Action.task) fun task => ?_
                    repeat' peel_jp
                    split
                    · rename_i known _
                      have href : From k (known.refusal? fc.metadata task.credentials) := by
                        unfold Files.WriteIovecKnownContext.refusal?
                        exact From.writeRefusal? k ctx.kernel hk "writev" fc.metadata task.credentials
                          _ _ _ _ _ _ _ _ _ (fun _ => Action.checkIovecsAccess .read _ _)
                      with_reducible apply From.seq href
                      intro opt
                      cases opt with
                      | some _ => exact From.of_action (Action.ret _)
                      | none =>
                        refine From.seq (From.of_action (Action.writevChoiceRead ctx.kernel _)) fun ch => ?_
                        exact From.applyEffect _ (hk.trans (RefKept.writevEffect ctx.kernel (.file _) ch))
                    · split
                      · (with_reducible apply From.seq (From.of_action (Action.limitRefusal? _ _ _ _ _))); intro opt
                        cases opt with
                        | some _ => (with_reducible apply From.of_action); exact Action.ret _
                        | none =>
                          (with_reducible apply From.seq (From.of_action (Action.requireUnsealedWrite _ _))); intro _
                          (with_reducible apply From.seq (From.of_action (Action.writevChoiceRead ctx.kernel _))); intro ch
                          (with_reducible apply From.applyEffect); apply hk.trans; apply RefKept.writevEffect
                      · (with_reducible apply From.seq (From.of_action (Action.requireUnsealedWrite _ _))); intro _
                        (with_reducible apply From.seq (From.of_action (Action.writevChoiceRead ctx.kernel _))); intro ch
                        (with_reducible apply From.applyEffect); apply hk.trans; apply RefKept.writevEffect
              · exact From.of_action (Action.ret _)
            · exact From.of_action (Action.ret _)
      · apply Ends.map_returns
        unfold Files.Writev.executeTty
        split
        · peel_jp
          · refine From.seq (From.of_action (Action.importUserIovecs _ _)) fun imp => ?_
            cases imp with
            | failed _ => exact From.of_action (Action.ret _)
            | empty => exact From.of_action (Action.ret _)
            | imported _ =>
              dsimp only
              with_reducible apply From.seq_pure
              repeat' peel_jp
              refine From.seq (From.of_action (Action.ttyWriteChoice _ _ _ _ (fun _ => Action.checkIovecsAccess .read _ _))) fun ch => ?_
              (with_reducible apply From.applyEffect)
              apply hk.trans
              apply RefKept.writevEffect
          · split
            · use_jp
            · exact From.seq_stop _ _
        · exact From.of_action (Action.stop _)
      · rename_i df _
        cases df with
        | null _ =>
          unfold DriverFile.write?
          exact Ends.of_yields (Yields.bind (Action.importUserIovecs _ _) fun imp => by
            cases imp with
            | failed _ => exact Yields.ret _
            | empty => exact Yields.ret _
            | imported _ => exact Yields.bind (Action.ret _) fun _ => Yields.ret _)
        | kvm _ | nsm _ =>
          unfold DriverFile.write? DriverFile.transferGap
          exact Ends.of_yields (Yields.stop _)
      · exact Ends.of_yields (Yields.pipeVector _ _ _ _ _ true)
      · exact Ends.of_yields (Yields.transferVector _ _ _ _ true)
      · exact Ends.of_yields (Yields.stop _)
      · exact Ends.of_yields (Yields.stop _)
      · exact Ends.of_yields (Yields.stop _)
      · exact Ends.of_yields (Yields.stop _)

end RefWalk

/-! ## Section 5: Unified dispatch theorem for all 29 non-`Open` syscalls in `gateReplyNumbers` -/

theorem dispatch_nonOpen_gate_reply {k : KernelData} {nr : Nat} {raw answers cpu result}
    (mem : nr ∈ gateReplyNumbers) (notOpen : nr ≠ 2) (nk : VM.NoKvm k)
    (sock : nr = 41 → raw.arg1 = 40 ∧ raw.arg2 = 0x80001 ∧ raw.arg3 = 0)
    (ran : Syscalls.execute k (BitVec.ofNat 64 nr) raw answers cpu = .ok result) :
    RefKept k result.kernel ∧ RefWalk.NoRestore result.outcome := by
  have ofYields {h : Handler} (which : catalog.lookup (BitVec.ofNat 64 nr) = some h)
      (hy : RefWalk.Yields (h raw)) :
      RefKept k result.kernel ∧ RefWalk.NoRestore result.outcome :=
    let ⟨hm, hn⟩ := RefWalk.Yields.dispatch which hy ran
    ⟨hm, hn⟩
  have ofRet {body : RawArguments → SysM (BitVec 64)}
      (which : catalog.lookup (BitVec.ofNat 64 nr) = some (Handler.returning body))
      (ha : RefWalk.Action (body raw)) :
      RefKept k result.kernel ∧ RefWalk.NoRestore result.outcome :=
    ofYields which (RefWalk.Yields.of_returning ha)
  unfold gateReplyNumbers at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 0: read
    exact ofYields rfl (RefWalk.Yields.growing (RefWalk.Yields.read _))
  · -- 1: write
    exact RefWalk.Yields.dispatch rfl (RefWalk.Yields.growing (RefWalk.Yields.write _)) ran
  · -- 2: open (excluded)
    exact (notOpen rfl).elim
  · -- 3: close
    exact ofRet rfl (RefWalk.Action.close _)
  · -- 8: lseek
    exact ofRet rfl (RefWalk.Action.lseek _)
  · -- 9: mmap
    exact ofRet rfl (RefWalk.Action.mmap _)
  · -- 10: mprotect
    exact ofRet rfl (RefWalk.Action.mprotect _)
  · -- 11: munmap
    exact ofRet rfl (RefWalk.Action.munmap _)
  · -- 12: brk
    exact ofRet rfl (RefWalk.Action.brk _)
  · -- 16: ioctl (uses VM.NoKvm)
    unfold Syscalls.execute at ran
    have which : catalog.lookup (BitVec.ofNat 64 16) =
        some (fun raw => growingStacks (Ioctl.execute (Ioctl.Arguments.decode raw))) := rfl
    rw [which] at ran
    unfold runOutcome at ran
    dsimp only at ran
    cases eq : (withDriverReleaseOnReturn (growingStacks (Ioctl.execute (Ioctl.Arguments.decode raw)))).run
        { kernel := k, answers, cpu } with
    | error stop => rw [eq] at ran; cases ran
    | ok pair =>
      obtain ⟨out, ctx⟩ := pair
      rw [eq] at ran
      have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
        rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
          (Except.ok x >>= f) = f x from fun _ _ => rfl] at ran
        dsimp only at ran
        split at ran
        · first
            | cases ran
            | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at ran
        · cases ran; exact ⟨rfl, rfl⟩
      rw [shape.1, shape.2]
      unfold withDriverReleaseOnReturn at eq
      obtain ⟨inner, mid, bodyRan, rest⟩ := run_bind_ok eq
      obtain ⟨hm1, hnr1⟩ := RefWalk.Yields.ioctl_nokvm (Ioctl.Arguments.decode raw) nk rfl bodyRan
      dsimp only at rest
      split at rest
      · obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok rest
        have h1 := RefWalk.Action.task got
        obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
        cases tail
        exact ⟨((hm1.trans h1).trans (RefWalk.Action.driverRelease _ sweep)), hnr1⟩
      · cases rest
        exact ⟨hm1, hnr1⟩
  · -- 19: readv
    exact ofYields rfl (RefWalk.Yields.growing (RefWalk.Yields.readv _))
  · -- 20: writev
    exact RefWalk.Yields.dispatch rfl (RefWalk.Yields.growing (RefWalk.Yields.writev _)) ran
  · -- 33: dup2
    exact ofRet rfl (RefWalk.Action.dup2 _)
  · -- 34: pause
    exact ofYields rfl RefWalk.Yields.pause
  · -- 41: socket
    obtain ⟨family, type, protocol⟩ := sock rfl
    exact ofRet rfl (RefWalk.Action.socketCreate family type protocol)
  · -- 42: connect
    exact ofYields rfl (RefWalk.Yields.growing (RefWalk.Yields.connectExecute _))
  · -- 57: fork
    exact ofRet rfl RefWalk.Action.fork
  · -- 59: execve
    exact ofYields rfl (RefWalk.Yields.growing (RefWalk.Yields.execve raw))
  · -- 61: wait4
    exact ofYields rfl (RefWalk.Yields.growing (RefWalk.Yields.wait4Execute raw))
  · -- 62: kill
    exact ofYields rfl (RefWalk.Yields.kill raw)
  · -- 117: setresuid
    exact ofRet rfl (RefWalk.Action.setresid .user raw)
  · -- 119: setresgid
    exact ofRet rfl (RefWalk.Action.setresid .group raw)
  · -- 158: arch_prctl
    exact ofRet rfl (RefWalk.Action.growing (RefWalk.Action.archPrctl _ _))
  · -- 218: set_tid_address
    exact ofRet rfl (RefWalk.Action.setTidAddress _)
  · -- 228: clock_gettime
    exact ofRet rfl (RefWalk.Action.growing (RefWalk.Action.clockGettime _))
  · -- 230: clock_nanosleep
    exact ofYields rfl (RefWalk.Yields.growing (RefWalk.Yields.nanosleepExecute _))
  · -- 231: exit_group
    exact ofYields rfl (RefWalk.Yields.growing (RefWalk.Yields.exitGroup _))
  · -- 293: pipe2
    exact ofRet rfl (RefWalk.Action.growing (RefWalk.Action.pipeCreate _ _))
  · -- 302: prlimit64
    exact ofRet rfl (RefWalk.Action.growing (RefWalk.Action.prlimit64 _))
  · -- 318: getrandom
    exact ofRet rfl (RefWalk.Action.growing (RefWalk.Action.getrandom _))

end ProvableZdr.Gate.Proof.Files.Ref
