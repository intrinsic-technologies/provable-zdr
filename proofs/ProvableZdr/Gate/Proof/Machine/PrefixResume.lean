import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerGrowth
import ProvableZdr.Gate.Proof.Machine.PrefixTransfers

/-!
# `AvoidRel` and `BssStep` across `Decision.resume`

Proves that any accepted `.resume tid answers` step preserves `AvoidRel P` and `SideKept`
(given `WaitWriteDisjoint P tid wait` and, when `tid = pid1`, `task.signalPending = false`).
Specializing to `P := fun _ => True` and `tid ≠ pid1` yields `BssStep.resume_peer`, showing that
resuming any peer task preserves PID 1's entire BSS.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls CallSetup
open KCur PrefixTransfers

namespace PrefixResume

/-- Disjointness of a blocked task's user-memory write targets from `P`. Trivially satisfied for
every peer (`tid ≠ pid1`). -/
def WaitWriteDisjoint (P : Nat → Prop) (tid : Tid) (wait : Wait) : Prop :=
  tid ≠ pid1 ∨ match wait with
  | .pipeRead _ buffer count =>
    buffer.toNat + count ≤ 2 ^ 64 ∧ ∀ i < count, ¬ P (buffer.toNat + i)
  | .pipeReadv _ buffers _ => BuffersAvoid P buffers
  | .child _ status usage =>
    (status = 0 ∨ ∀ i < 4, ¬ P (status.toNat + i)) ∧
    (usage = 0 ∨ ∀ i < 144, ¬ P (usage.toNat + i))
  | .sleep sleep =>
    match sleep.remainder with
    | none => True
    | some r => r = 0 ∨ ∀ i < 16, ¬ P (r.toNat + i)
  | .socket (.vsock (.receive iter)) => BuffersAvoid P iter.buffers
  | .pipeWrite .. | .pipeWritev .. | .pause
  | .socket (.vsock (.connect _)) | .socket (.vsock (.send _)) => True
  | _ => False

/-! ## Wait-operation `KCur.Ends` lemmas -/

private theorem getPipe_cur (P : Nat → Prop) (cur : Option Tid) (file : OpenFileId) :
    Action P cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' kcur_step

private theorem pipeResumeRead_cur (P : Nat → Prop) (cur : Option Tid) (origin : KernelData)
    (file : OpenFileId) (buffers : List UserBuffer) (count : Nat)
    (ok : cur ≠ some pid1 ∨ BuffersAvoid P buffers) :
    Ends P cur origin (Pipe.resumeRead file buffers count) := by
  unfold Pipe.resumeRead
  repeat' first
    | with_reducible exact Ends.of_yields (readPass_cur P cur _ _ _ buffers count false ok)
    | with_reducible apply From.of_action (getPipe_cur P cur _)
    | kcur_ends_step
    | kcur_from_step

private theorem pipeInterruptRead_cur (P : Nat → Prop) (cur : Option Tid) (origin : KernelData)
    (file : OpenFileId) : Ends P cur origin (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  repeat' first
    | with_reducible apply From.of_action (getPipe_cur P cur _)
    | with_reducible apply From.of_action (pipeOf_cur P cur _)
    | kcur_ends_step
    | kcur_from_step

private theorem pipeResumeWrite_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (file : OpenFileId) (buffers : List UserBuffer)
    (count written : Nat) : Ends P cur origin (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first
    | with_reducible exact writePass_cur ready ..
    | with_reducible apply From.of_action (getPipe_cur P cur _)
    | kcur_ends_step
    | kcur_from_step

private theorem pipeInterruptWrite_cur (P : Nat → Prop) (cur : Option Tid) (origin : KernelData)
    (file : OpenFileId) (written : Nat) : Ends P cur origin (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' first
    | with_reducible apply From.of_action (getPipe_cur P cur _)
    | with_reducible apply From.of_action (pipeOf_cur P cur _)
    | with_reducible apply From.of_action (notifyAfterWrite_cur P cur ..)
    | kcur_ends_step
    | kcur_from_step

private theorem vsockResumeConnect_cur (P : Nat → Prop) (cur : Option Tid) (origin : KernelData)
    (file : OpenFileId) (interrupt : Bool) :
    Ends P cur origin (Socket.Vsock.resumeConnect file interrupt) := by
  unfold Socket.Vsock.resumeConnect
  repeat' first
    | with_reducible apply From.of_action (vsockHeld_cur P cur _)
    | with_reducible apply From.of_action (PrefixSyscalls.vsockSetState_cur P cur ..)
    | kcur_ends_step
    | kcur_from_step

private theorem readTime_cur (P : Nat → Prop) (cur : Option Tid) (clock : Clock) :
    KCur.Action P cur (Time.readTime clock) := by
  unfold Time.readTime; repeat' kcur_step

private theorem vsockResumeTransfer_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (iter : SocketTransfer) (sending interrupt : Bool)
    (ok : sending = true ∨ cur ≠ some pid1 ∨ BuffersAvoid P iter.buffers) :
    Ends P cur origin (Socket.Vsock.resumeTransfer iter sending interrupt) := by
  unfold Socket.Vsock.resumeTransfer Socket.Stream.stopped
  cases sending with
  | true =>
    simp only [ite_true]
    repeat' first
      | with_reducible exact vsockSend_cur ready ..
      | with_reducible apply From.of_action (vsockHeld_cur P cur _)
      | kcur_ends_step
      | kcur_from_step
  | false =>
    have hok : cur ≠ some pid1 ∨ BuffersAvoid P iter.buffers := by
      rcases ok with h | h; cases h; exact h
    simp only [Bool.false_eq_true, ite_false]
    repeat' first
      | with_reducible exact Ends.of_yields (vsockReceive_cur P cur iter true hok)
      | with_reducible apply From.of_action (vsockHeld_cur P cur _)
      | kcur_ends_step
      | kcur_from_step

private theorem sleepResume_cur (P : Nat → Prop) (cur : Option Tid) (origin : KernelData)
    (sleep : Sleep) : Ends P cur origin (Time.Nanosleep.resume sleep) := by
  unfold Time.Nanosleep.resume Time.readExpiry Time.readAtOrAfter
  repeat' first
    | with_reducible refine From.of_action (Action.discarded ?_)
    | with_reducible apply readTime_cur
    | kcur_ends_step
    | kcur_from_step
    | kcur_step

private theorem sleepInterrupt_cur (P : Nat → Prop) (cur : Option Tid) (origin : KernelData)
    (sleep : Sleep)
    (ok : cur ≠ some pid1 ∨ match sleep.remainder with
      | none => True
      | some r => r = 0 ∨ ∀ i < 16, ¬ P (r.toNat + i)) :
    Ends P cur origin (Time.Nanosleep.interrupt sleep) := by
  have hbrEnds {c : Prop} [Decidable c] {yes no : SysM Outcome}
      (hl : c → Ends P cur origin yes) (hr : ¬ c → Ends P cur origin no) :
      Ends P cur origin (if c then yes else no) := by split; exact hl ‹_›; exact hr ‹_›
  unfold Time.Nanosleep.interrupt
  cases hrem : sleep.remainder with
  | none => exact Ends.returns P cur _
  | some remainder =>
    dsimp only
    repeat' first
      | with_reducible apply From.of_action (readTime_cur P cur _)
      | (apply From.of_action
         apply Action.write
         rcases ok with hne | hdisj
         · exact .inl hne
         · rw [hrem] at hdisj
           rcases hdisj with hz | hd
           · have hne0 : (remainder != 0) = true := by assumption
             simp [hz] at hne0
           · exact .inr fun i hi => hd i (by simp only [TimeSpec.encode, List.length_map, List.length_range] at hi; exact hi))
      | with_reducible refine hbrEnds (fun _ => ?_) (fun _ => ?_)
      | kcur_ends_step
      | kcur_from_step

private theorem operations {P : Nat → Prop} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (tid : Tid) (task : Task) (entry : SyscallEntry)
    {wait : Wait} (gate : GateWait wait) (disj : WaitWriteDisjoint P tid wait) :
    (∀ body, (waitOperations tid task entry wait).interrupt = some body →
      Ends P (some tid) origin body ∧ Walk.Ends origin body) ∧
    ((∃ body, (waitOperations tid task entry wait).resume = .signalOnly body ∧
        Ends P (some tid) origin body ∧ Walk.Ends origin body) ∨
      ∃ step, (waitOperations tid task entry wait).resume = .asCurrent step ∧
        Ends P (some tid) origin step ∧ Walk.Ends origin step) := by
  have hne : tid ≠ pid1 → (some tid : Option Tid) ≠ some pid1 := fun h e => h (Option.some.inj e)
  cases wait <;> try exact False.elim gate
  case pipeRead file buffer count =>
    have hbuf : (some tid : Option Tid) ≠ some pid1 ∨ BuffersAvoid P [⟨buffer.toNat, count⟩] :=
      disj.imp hne fun ⟨hw, hd⟩ => BuffersAvoid.singleton (Nat.le_refl count) hw hd
    exact ⟨fun body eq => by cases eq; exact ⟨pipeInterruptRead_cur P _ _ _, Resume.pipeInterruptRead _⟩,
      .inr ⟨_, rfl, pipeResumeRead_cur P _ _ _ _ _ hbuf, Resume.pipeResumeRead _ _ _⟩⟩
  case pipeWrite file buffer count written =>
    exact ⟨fun body eq => by cases eq; exact ⟨pipeInterruptWrite_cur P _ _ _ _, Resume.pipeInterruptWrite _ _⟩,
      .inr ⟨_, rfl, pipeResumeWrite_cur ready _ _ _ _, Resume.pipeResumeWrite ready _ _ _ _⟩⟩
  case pipeReadv file buffers count =>
    exact ⟨fun body eq => by cases eq; exact ⟨pipeInterruptRead_cur P _ _ _, Resume.pipeInterruptRead _⟩,
      .inr ⟨_, rfl, pipeResumeRead_cur P _ _ _ _ _ (disj.imp hne id), Resume.pipeResumeRead _ _ _⟩⟩
  case pipeWritev file buffers count written =>
    exact ⟨fun body eq => by cases eq; exact ⟨pipeInterruptWrite_cur P _ _ _ _, Resume.pipeInterruptWrite _ _⟩,
      .inr ⟨_, rfl, pipeResumeWrite_cur ready _ _ _ _, Resume.pipeResumeWrite ready _ _ _ _⟩⟩
  case child target status usage =>
    have hst : (some tid : Option Tid) ≠ some pid1 ∨ status = 0 ∨ ∀ i < 4, ¬ P (status.toNat + i) :=
      disj.imp hne And.left
    have hus : (some tid : Option Tid) ≠ some pid1 ∨ usage = 0 ∨ ∀ i < 144, ¬ P (usage.toNat + i) :=
      disj.imp hne And.right
    exact ⟨fun body eq => by cases eq; exact ⟨Ends.returns P _ _, Walk.Ends.returns _⟩,
      .inr ⟨_, rfl, PrefixSyscalls.doWait_cur P _ _ _ _ _ _ hst hus,
        Walk.Ends.of_yields (Handlers.doWait _ _ _ _)⟩⟩
  case pause =>
    exact ⟨(fun _ eq => nomatch eq), .inl ⟨_, rfl, Ends.returns P _ _, Walk.Ends.returns _⟩⟩
  case sleep sleep =>
    exact ⟨fun body eq => by cases eq; exact ⟨sleepInterrupt_cur P _ _ _ (disj.imp hne id), Resume.sleepInterrupt _⟩,
      .inr ⟨_, rfl, sleepResume_cur P _ _ _, Resume.sleepResume _⟩⟩
  case socket wait =>
    cases wait <;> try exact False.elim gate
    rename_i wait
    cases wait with
    | connect file =>
      exact ⟨fun body eq => by cases eq; exact ⟨vsockResumeConnect_cur P _ _ _ _, Resume.vsockResumeConnect _ _⟩,
        .inr ⟨_, rfl, vsockResumeConnect_cur P _ _ _ _, Resume.vsockResumeConnect _ _⟩⟩
    | send iter =>
      exact ⟨fun body eq => by cases eq; exact ⟨vsockResumeTransfer_cur ready _ _ _ (.inl rfl),
          Resume.vsockResumeTransfer ready _ _ _⟩,
        .inr ⟨_, rfl, vsockResumeTransfer_cur ready _ _ _ (.inl rfl),
          Resume.vsockResumeTransfer ready _ _ _⟩⟩
    | receive iter =>
      have hok : false = true ∨ (some tid : Option Tid) ≠ some pid1 ∨ BuffersAvoid P iter.buffers :=
        .inr (disj.imp hne id)
      exact ⟨fun body eq => by cases eq; exact ⟨vsockResumeTransfer_cur ready _ _ _ hok,
          Resume.vsockResumeTransfer ready _ _ _⟩,
        .inr ⟨_, rfl, vsockResumeTransfer_cur ready _ _ _ hok,
          Resume.vsockResumeTransfer ready _ _ _⟩⟩

/-! ## Release and `started` helpers -/

private theorem releaseOpenFilesChecked_side {k u : KernelData} {files : List OpenFileId}
    {es : List Event} (pk : PrefixData k)
    (ran : k.releaseOpenFilesChecked files = .ok (u, es)) : SideKept k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  refine (KernelData.releaseFold_rec (fun m => PrefixData m ∧ SideKept k m) ⟨pk, .refl _⟩ ?_ fold).2
  rintro m file _ ⟨pm, side⟩ gap rfl
  have run : m.releaseOpenFileCheckedE file =
      .ok (m.releaseOpenFile file, KernelData.releaseOutputs m (m.releaseOpenFile file)) := by
    rw [KernelData.releaseOpenFileCheckedE_of_gap gap]; rfl
  have hav : AvoidRel (fun _ => False) m (m.releaseOpenFile file) := AvoidRel.releaseOpenFileChecked run
  exact ⟨hav.prefixData pm, side.trans (PrefixSyscalls.releaseOpenFileChecked_side pm.sockets run)⟩

private theorem started_avoid (P : Nat → Prop) {k : KernelData} {tid : Tid} {task : Task}
    {entry : SyscallEntry} (found : k.task? tid = some task) :
    AvoidRel P k (Resume.started k tid task entry) ∧
    Space0Layout k (Resume.started k tid task entry) ∧
    SideKept k (Resume.started k tid task entry) := by
  unfold Resume.started
  have h1 : AvoidRel P k { k with current := some tid } := AvoidRel.current P k (some tid)
  have h2 : AvoidRel P { k with current := some tid }
      (({ k with current := some tid } : KernelData).setTask tid { task with phase := .syscall entry }) :=
    AvoidRel.setTask P _ tid _ found rfl (fun h => h) (fun h => h) (fun _ h => h)
      (fun _ => by nofun) (fun _ _ _ => by nofun) (fun _ _ _ h => by cases h)
      (fun _ s => ⟨s.rseq, s.notify, trivial⟩)
  exact ⟨h1.trans h2, Space0Layout.of_sameSpace0 rfl,
    SideKept.trans SideKept.of_same (SideKept.setTask _ found rfl)⟩

/-- The end of `resumeStep` (lean-x86): the checked releases of the wait's
descriptions, folded, then installed with their outputs (`setReleased`). -/
private theorem finish_ok {P : Nat → Prop} {k : KernelData} {wait : Wait} {selected : Option Tid}
    {ctx last : Context} {v : BitVec 64} (pk : PrefixData k)
    (hav : AvoidRel P k ctx.kernel) (hside : SideKept k ctx.kernel)
    (ran : (do
      match (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
          (fun (current : KernelData) file => current.releaseOpenFileChecked file)
          ({ctx.kernel with current := selected} : KernelData) with
      | .ok released => setReleased released
      | .error reason => throw (Stop.gap reason)
      pure (0 : BitVec 64)).run ctx = .ok (v, last)) :
    AvoidRel P k last.kernel ∧ SideKept k last.kernel := by
  cases fold : (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
      (fun (current : KernelData) file => current.releaseOpenFileChecked file)
      ({ctx.kernel with current := selected} : KernelData) with
  | error reason =>
    rw [fold] at ran
    dsimp only at ran
    first
      | (obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad)
      | cases ran
  | ok u =>
    rw [fold] at ran
    dsimp only at ran
    obtain ⟨_, _, emit, done_⟩ := run_bind_ok ran
    cases done_
    rw [setReleased_run] at emit
    cases emit
    have released : ({ ctx.kernel with current := selected } : KernelData).releaseOpenFilesChecked
        (wait.releaseOrder ({ ctx.kernel with current := selected } : KernelData).openFileHeld) =
        .ok (u, KernelData.releaseOutputs ({ ctx.kernel with current := selected } : KernelData) u) := by
      unfold KernelData.releaseOpenFilesChecked
      rw [fold]
      try rfl
    have hav1 : AvoidRel P k { ctx.kernel with current := selected } :=
      hav.trans (AvoidRel.current P ctx.kernel selected)
    have hside1 : SideKept k { ctx.kernel with current := selected } :=
      hside.trans SideKept.of_same
    exact ⟨hav1.trans (AvoidRel.releaseOpenFilesChecked released),
      hside1.trans (releaseOpenFilesChecked_side (hav1.prefixData pk) released)⟩

private theorem finish_no_grew {wait : Wait} {selected : Option Tid} {ctx : Context}
    {sp start count rem : Nat}
    (ran : (do
      match (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
          (fun (current : KernelData) file => current.releaseOpenFileChecked file)
          ({ctx.kernel with current := selected} : KernelData) with
      | .ok released => setReleased released
      | .error reason => throw (Stop.gap reason)
      pure (0 : BitVec 64)).run ctx = .error (.input (.grewStack sp start count rem))) : False := by
  cases fold : (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
      (fun (current : KernelData) file => current.releaseOpenFileChecked file)
      ({ctx.kernel with current := selected} : KernelData) with
  | error reason =>
    rw [fold] at ran
    dsimp only at ran
    first
      | (rcases KWalk.run_bind_error ran with h1 | ⟨_, _, h1, _⟩ <;> cases h1)
      | cases ran
  | ok u =>
    rw [fold] at ran
    dsimp only at ran
    rcases KWalk.run_bind_error ran with h1 | ⟨_, _, _, h2⟩
    · rw [setReleased_run] at h1; cases h1
    · cases h2

private theorem run_else_ok {α β : Type} {c : Prop} [Decidable c] {err : Stop} {f : α → SysM β}
    {y : SysM β} {ctx last : Context} {v : β}
    (ran : (if c then (throw err : SysM α) >>= f else y).run ctx = .ok (v, last)) :
    ¬ c ∧ y.run ctx = .ok (v, last) := by
  split at ran
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad
  · exact ⟨‹_›, ran⟩

private theorem run_then_ok {α β : Type} {c : Prop} [Decidable c] {err : Stop} {f : α → SysM β}
    {y : SysM β} {ctx last : Context} {v : β}
    (ran : (if c then y else (throw err : SysM α) >>= f).run ctx = .ok (v, last)) :
    c ∧ y.run ctx = .ok (v, last) := by
  split at ran
  · exact ⟨‹_›, ran⟩
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad

private theorem run_else_err {α β : Type} {c : Prop} [Decidable c] {err : Stop} {f : α → SysM β}
    {y : SysM β} {ctx : Context} {sp start count rem : Nat}
    (hne : err ≠ .input (.grewStack sp start count rem))
    (ran : (if c then (throw err : SysM α) >>= f else y).run ctx = .error (.input (.grewStack sp start count rem))) :
    ¬ c ∧ y.run ctx = .error (.input (.grewStack sp start count rem)) := by
  split at ran
  · rcases KWalk.run_bind_error ran with h1 | ⟨_, _, h1, _⟩
    · cases h1; exact (hne rfl).elim
    · cases h1
  · exact ⟨‹_›, ran⟩

private theorem run_then_err {α β : Type} {c : Prop} [Decidable c] {err : Stop} {f : α → SysM β}
    {y : SysM β} {ctx : Context} {sp start count rem : Nat}
    (hne : err ≠ .input (.grewStack sp start count rem))
    (ran : (if c then y else (throw err : SysM α) >>= f).run ctx = .error (.input (.grewStack sp start count rem))) :
    c ∧ y.run ctx = .error (.input (.grewStack sp start count rem)) := by
  split at ran
  · exact ⟨‹_›, ran⟩
  · rcases KWalk.run_bind_error ran with h1 | ⟨_, _, h1, _⟩
    · cases h1; exact (hne rfl).elim
    · cases h1

/-- The interrupt check (lean-x86): an interrupt answer next, read with `readIfNext`. -/
private theorem answeredInterrupt_ok {opt : Option (SysM Outcome)} {ctx mid : Context}
    {r : Option (SysM Outcome)}
    (ran : ((do
      let some body := opt | return none
      if !(← readIfNext .interrupt) then return none
      return some body) : SysM (Option (SysM Outcome))).run ctx = .ok (r, mid)) :
    ∀ bodyI, r = some bodyI → opt = some bodyI := by
  cases opt with
  | none => cases ran; exact fun _ h => by cases h
  | some b =>
    dsimp only at ran
    obtain ⟨_, _, _, fin⟩ := run_bind_ok ran
    split at fin
    · cases fin; exact fun _ h => by cases h
    · cases fin; exact fun _ h => by cases h; rfl

private theorem readIfNext_cur (P : Nat → Prop) (cur : Option Tid) (a : Answer) :
    Action P cur (readIfNext a) := by
  unfold readIfNext
  repeat' first
    | with_reducible exact Action.peekAnswer P cur
    | with_reducible apply discard_cur
    | kcur_step

private theorem answeredInterrupt_cur (P : Nat → Prop) (cur : Option Tid) (opt : Option (SysM Outcome)) :
    Action P cur ((do
      let some body := opt | return none
      if !(← readIfNext .interrupt) then return none
      return some body) : SysM (Option (SysM Outcome))) := by
  cases opt <;> (try dsimp only) <;> repeat' first
    | with_reducible exact readIfNext_cur P cur _
    | kcur_step

private theorem getCurrentTask_no_grew {ctx : Context} {sp start count rem : Nat}
    (h : getCurrentTask.run ctx = .error (.input (.grewStack sp start count rem))) : False := by
  unfold getCurrentTask at h; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  split at h <;> cases h

private theorem modifyCurrentTask_no_grew {f : Task → Task} {ctx : Context}
    {sp start count rem : Nat}
    (h : (modifyCurrentTask f).run ctx = .error (.input (.grewStack sp start count rem))) : False := by
  unfold modifyCurrentTask getCurrent getCurrentTask modifyKernel setKernel at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  split at h
  · simp only [StateT.run_pure, pure_bind] at h
    split at h
    · simp only [StateT.run_pure, StateT.run_modify, pure_bind] at h; cases h
    · cases h
  · cases h

/-! ## `resumeStep` `.ok` and `.grewStack` proofs -/

set_option hygiene false in
local macro "resume_rest_ok" : tactic => `(tactic|
  (obtain ⟨⟨body, interrupts⟩, c1, pureRan, tail⟩ := run_bind_ok tail
   cases pureRan
   dsimp only at tail
   have ⟨_, tail⟩ := run_else_ok tail
   obtain ⟨_, c2, setRan, tail⟩ := run_bind_ok tail
   have hc2 : c2.kernel = Resume.started ctx.kernel tid task entry := by cases setRan; rfl
   obtain ⟨outcome, c3, bodyRan, tail⟩ := run_bind_ok tail
   obtain ⟨hav0, hlay0, hside0⟩ := started_avoid P (entry := entry) found
   have pkStart : PrefixData (Resume.started ctx.kernel tid task entry) := hav0.prefixData pk
   obtain ⟨havBody, _, hsideBody, noRestore⟩ :=
     ends.ok (ctx := c2) pkStart (by rw [hc2]; rfl) (hc2 ▸ .refl P _) (hc2 ▸ .refl _) (hc2 ▸ .refl _) bodyRan
   obtain ⟨handled, _⟩ := wends (hc2 ▸ .refl _) bodyRan
   have hav3 : AvoidRel P ctx.kernel c3.kernel := hav0.trans havBody
   have hside3 : SideKept ctx.kernel c3.kernel := hside0.trans hsideBody
   cases outcome with
   | returns value =>
     dsimp only at tail
     have ⟨hnoIntr, tail⟩ := run_else_ok tail
     obtain ⟨_, c6, modRan, tail⟩ := run_bind_ok tail
     obtain ⟨tid', task', current', found', kernel'⟩ := run_modifyCurrentTask modRan
     have selectedNow : c3.kernel.current = some tid := by
       rw [LinuxLemmas.ResumeCurrent.returns_current gate chosen bodyRan, hc2]; rfl
     obtain rfl : tid = tid' := Option.some.inj (selectedNow.symm.trans current')
     have tail := Transfers.run_get_bind tail
     let ph : Task.Phase := match Errno.restartCode? value with
       | some code => .interrupted entry code
       | none => .parked (entry.complete value)
     have hgood : tid = pid1 → GoodPhase ph := by
       intro h1
       rcases hq with hne | hq'
       · exact (hne h1).elim
       · cases hrc : Errno.restartCode? value with
         | none => simp only [ph, hrc]; trivial
         | some code =>
           exfalso; apply hnoIntr
           first
             | (simp only [hrc, hq', Bool.not_false, Bool.and_true]; done)
             | simp [hrc, hq']
     have havMod : AvoidRel P c3.kernel c6.kernel := by
       rw [kernel']
       refine AvoidRel.setTask P c3.kernel tid _ found' rfl (fun h => h) (fun h => h) (fun _ h => h)
         ?_ ?_ ?_ (fun h1 s => ⟨s.rseq, s.notify, hgood h1⟩)
       · intro _; cases Errno.restartCode? value <;> nofun
       · intro _ _ _; cases Errno.restartCode? value <;> nofun
       · intro _ _ _ h; generalize Errno.restartCode? value = rc at h; cases rc <;> cases h
     have hsideMod : SideKept c3.kernel c6.kernel := by
       rw [kernel']; exact SideKept.setTask _ found' rfl
     exact finish_ok pk (hav3.trans havMod) (hside3.trans hsideMod) tail
   | blocked =>
     dsimp only at tail
     obtain ⟨cur, c5, curRan, tail⟩ := run_bind_ok tail
     rw [(run_getCurrentTask curRan).1] at tail
     cases curPhase : cur.phase with
     | blocked again held =>
       rw [curPhase] at tail; dsimp only at tail
       have ⟨_, tail⟩ := run_else_ok tail
       have tail := Transfers.run_get_bind tail
       exact finish_ok pk hav3 hside3 tail
     | user | parked _ | syscall _ | interrupted _ _ | trapped _ | starting _ _ | exiting _ | exec =>
       rw [curPhase] at tail
       first | cases tail | (obtain ⟨_, _, bad, _⟩ := run_bind_ok tail; cases bad)
   | exits =>
     dsimp only at tail
     have ⟨_, tail⟩ := run_then_ok tail
     have tail := Transfers.run_get_bind tail
     have ⟨_, tail⟩ := run_else_ok tail
     have tail := Transfers.run_get_bind tail
     exact finish_ok pk hav3 hside3 tail
   | restores context fp => exact (noRestore.1 context fp rfl).elim
   | executes work =>
     dsimp only at tail
     first | cases tail | (obtain ⟨_, _, bad, _⟩ := run_bind_ok tail; cases bad)))

set_option hygiene false in
local macro "resume_rest_grew" : tactic => `(tactic|
  (obtain ⟨_, tail⟩ := run_else_err (by nofun) tail
   rcases KWalk.run_bind_error tail with hset | ⟨_, c2, setRan, tail⟩
   · unfold setKernel at hset; simp only [StateT.run_modify] at hset; cases hset
   have hc2 : c2.kernel = Resume.started ctx.kernel tid task entry := by cases setRan; rfl
   obtain ⟨hav0, hlay0, hside0⟩ := started_avoid P (entry := entry) found
   have pkStart : PrefixData (Resume.started ctx.kernel tid task entry) := hav0.prefixData pk
   rcases KWalk.run_bind_error tail with hbody | ⟨outcome, c3, bodyRan, tail⟩
   · exact (ends.grew (ctx := c2) pkStart (by rw [hc2]; rfl) (hc2 ▸ .refl P _) (hc2 ▸ .refl _)
       (hc2 ▸ .refl _) hbody).pullback hlay0 pk
   obtain ⟨havBody, _, _, noRestore⟩ :=
     ends.ok (ctx := c2) pkStart (by rw [hc2]; rfl) (hc2 ▸ .refl P _) (hc2 ▸ .refl _) (hc2 ▸ .refl _) bodyRan
   obtain ⟨handled, _⟩ := wends (hc2 ▸ .refl _) bodyRan
   have hav3 : AvoidRel P ctx.kernel c3.kernel := hav0.trans havBody
   cases outcome with
   | returns value =>
     dsimp only at tail
     have ⟨_, tail⟩ := run_else_err (by nofun) tail
     rcases KWalk.run_bind_error tail with hmod | ⟨_, c6, modRan, tail⟩
     · exact (modifyCurrentTask_no_grew hmod).elim
     simp only [StateT.run_bind, StateT.run_get, pure_bind] at tail
     exact (finish_no_grew tail).elim
   | blocked =>
     dsimp only at tail
     rcases KWalk.run_bind_error tail with hcur | ⟨cur, c5, curRan, tail⟩
     · exact (getCurrentTask_no_grew hcur).elim
     rw [(run_getCurrentTask curRan).1] at tail
     cases curPhase : cur.phase with
     | blocked again held =>
       rw [curPhase] at tail; dsimp only at tail
       have ⟨_, tail⟩ := run_else_err (by nofun) tail
       simp only [StateT.run_bind, StateT.run_get, pure_bind] at tail
       exact (finish_no_grew tail).elim
     | user | parked _ | syscall _ | interrupted _ _ | trapped _ | starting _ _ | exiting _ | exec =>
       rw [curPhase] at tail
       rcases KWalk.run_bind_error tail with h1 | ⟨_, _, h1, _⟩ <;> cases h1
   | exits =>
     dsimp only at tail
     have ⟨_, tail⟩ := run_then_err (by nofun) tail
     simp only [StateT.run_bind, StateT.run_get, pure_bind] at tail
     have ⟨_, tail⟩ := run_else_err (by nofun) tail
     simp only [StateT.run_bind, StateT.run_get, pure_bind] at tail
     exact (finish_no_grew tail).elim
   | restores context fp => exact (noRestore.1 context fp rfl).elim
   | executes work =>
     dsimp only at tail
     rcases KWalk.run_bind_error tail with h1 | ⟨_, _, h1, _⟩ <;> cases h1))

private theorem resumeStep_ok {P : Nat → Prop} {tid : Tid} {ctx last : Context} {v : BitVec 64}
    (pk : PrefixData ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (quiet : ∀ task, tid = pid1 → ctx.kernel.task? pid1 = some task → task.signalPending = false)
    (disj : ∀ task entry wait, ctx.kernel.task? tid = some task →
      task.phase = .blocked entry wait → WaitWriteDisjoint P tid wait)
    (ran : (resumeStep tid).run ctx = .ok (v, last)) :
    AvoidRel P ctx.kernel last.kernel ∧ SideKept ctx.kernel last.kernel := by
  unfold resumeStep at ran
  have tail := Transfers.run_get_bind ran; clear ran; dsimp only at tail
  cases found : ctx.kernel.task? tid with
  | none => rw [found] at tail; cases tail
  | some task =>
    rw [found] at tail; dsimp only at tail
    cases phase : task.phase with
    | blocked entry wait =>
      rw [phase] at tail; dsimp only at tail
      by_cases selected : (ctx.kernel.current == some tid) = true
      · simp only [selected, ite_true] at tail; cases tail
      simp only [selected] at tail
      have gate : GateWait wait := pk.waits tid task entry wait found phase
      have hdisj : WaitWriteDisjoint P tid wait := disj task entry wait found phase
      have hq : tid ≠ pid1 ∨ task.signalPending = false := by
        by_cases h1 : tid = pid1
        · exact .inr (quiet task h1 (h1 ▸ found))
        · exact .inl h1
      have hready1 : Files.DeliveryReady (Resume.started ctx.kernel tid task entry) :=
        (started_avoid P (entry := entry) found).2.2.ready ready
      obtain ⟨interruptOk, resumeKind⟩ := operations (P := P) hready1 tid task entry gate hdisj
      rcases resumeKind with ⟨b, eqR, «ends», wends⟩ | ⟨st, eqR, «ends», wends⟩
      · rw [eqR] at tail; dsimp only at tail
        have chosen : LinuxLemmas.ResumeCurrent.Chosen tid task entry wait b := .inr (.inr eqR)
        resume_rest_ok
      · rw [eqR] at tail; dsimp only at tail
        obtain ⟨r, c0, ans, tail⟩ := run_bind_ok tail
        have hopt := answeredInterrupt_ok (opt := (waitOperations tid task entry wait).interrupt) ans
        cases r with
        | none =>
          dsimp only at tail
          have chosen : LinuxLemmas.ResumeCurrent.Chosen tid task entry wait st := .inr (.inl eqR)
          resume_rest_ok
        | some bodyI =>
          dsimp only at tail
          obtain ⟨«ends», wends⟩ := interruptOk bodyI (hopt bodyI rfl)
          have chosen : LinuxLemmas.ResumeCurrent.Chosen tid task entry wait bodyI := .inl (hopt bodyI rfl)
          resume_rest_ok
    | user | parked _ | syscall _ | interrupted _ _ | trapped _ | starting _ _ | exiting _ | exec =>
      rw [phase] at tail; cases tail

private theorem resumeStep_grew {P : Nat → Prop} {tid : Tid} {ctx : Context}
    {sp start count rem : Nat}
    (pk : PrefixData ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (quiet : ∀ task, tid = pid1 → ctx.kernel.task? pid1 = some task → task.signalPending = false)
    (disj : ∀ task entry wait, ctx.kernel.task? tid = some task →
      task.phase = .blocked entry wait → WaitWriteDisjoint P tid wait)
    (ran : (resumeStep tid).run ctx = .error (.input (.grewStack sp start count rem))) :
    ValidGrowthTarget ctx.kernel sp start count := by
  unfold resumeStep at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases found : ctx.kernel.task? tid with
  | none => rw [found] at ran; cases ran
  | some task =>
    rw [found] at ran; dsimp only at ran
    cases phase : task.phase with
    | blocked entry wait =>
      rw [phase] at ran; dsimp only at ran
      obtain ⟨_, ran⟩ := run_else_err (by nofun) ran
      have gate : GateWait wait := pk.waits tid task entry wait found phase
      have hdisj : WaitWriteDisjoint P tid wait := disj task entry wait found phase
      have hq : tid ≠ pid1 ∨ task.signalPending = false := by
        by_cases h1 : tid = pid1
        · exact .inr (quiet task h1 (h1 ▸ found))
        · exact .inl h1
      have hready1 : Files.DeliveryReady (Resume.started ctx.kernel tid task entry) :=
        (started_avoid P (entry := entry) found).2.2.ready ready
      obtain ⟨interruptOk, resumeKind⟩ := operations (P := P) hready1 tid task entry gate hdisj
      rcases resumeKind with ⟨b, eqR, «ends», wends⟩ | ⟨st, eqR, «ends», wends⟩
      · rw [eqR] at ran; dsimp only at ran
        have tail := ran
        resume_rest_grew
      · rw [eqR] at ran; dsimp only at ran
        rcases KWalk.run_bind_error ran with hans | ⟨r, c0, ans, tail⟩
        · exact (answeredInterrupt_cur P ctx.kernel.current
            (waitOperations tid task entry wait).interrupt).grew pk rfl hans
        have hopt := answeredInterrupt_ok (opt := (waitOperations tid task entry wait).interrupt) ans
        cases r with
        | none =>
          dsimp only at tail
          resume_rest_grew
        | some bodyI =>
          dsimp only at tail
          obtain ⟨«ends», wends⟩ := interruptOk bodyI (hopt bodyI rfl)
          resume_rest_grew
    | user | parked _ | syscall _ | interrupted _ _ | trapped _ | starting _ _ | exiting _ | exec =>
      rw [phase] at ran; cases ran

private theorem withDriverRelease_ok {P : Nat → Prop} {tid : Tid} {ctx last : Context}
    {v : BitVec 64} (pk : PrefixData ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (quiet : ∀ task, tid = pid1 → ctx.kernel.task? pid1 = some task → task.signalPending = false)
    (disj : ∀ task entry wait, ctx.kernel.task? tid = some task →
      task.phase = .blocked entry wait → WaitWriteDisjoint P tid wait)
    (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run ctx = .ok (v, last)) :
    AvoidRel P ctx.kernel last.kernel ∧ SideKept ctx.kernel last.kernel := by
  unfold withDriverReleaseOnCompletion at ran
  have tail := Transfers.run_get_bind ran; clear ran; dsimp only at tail
  split at tail
  · rename_i task _
    obtain ⟨val, mid, stepRan, tail⟩ := run_bind_ok tail
    obtain ⟨hav, hside⟩ := resumeStep_ok pk ready quiet disj stepRan
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, c, sweep, fin⟩ := run_bind_ok tail
      have hsame : c = mid := by
        have href : mid.kernel.allKvmReferenced = true := (hav.prefixData pk).noKvm.allKvmReferenced
        have hrun := VM.releaseUnheld_run_of_allKvmReferenced task.space mid href
        change Kvm.releaseUnheld task.space mid = .ok ((), c) at sweep
        rw [hrun] at sweep
        exact (Prod.mk.inj (Except.ok.inj sweep)).2.symm
      cases fin
      rw [hsame]; exact ⟨hav, hside⟩
    · cases tail; exact ⟨hav, hside⟩
  · cases tail

private theorem withDriverRelease_grew {P : Nat → Prop} {tid : Tid} {ctx : Context}
    {sp start count rem : Nat} (pk : PrefixData ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (quiet : ∀ task, tid = pid1 → ctx.kernel.task? pid1 = some task → task.signalPending = false)
    (disj : ∀ task entry wait, ctx.kernel.task? tid = some task →
      task.phase = .blocked entry wait → WaitWriteDisjoint P tid wait)
    (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run ctx =
      .error (.input (.grewStack sp start count rem))) :
    ValidGrowthTarget ctx.kernel sp start count := by
  unfold withDriverReleaseOnCompletion at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran
  · rename_i task _
    rcases KWalk.run_bind_error ran with hstep | ⟨val, mid, stepRan, tail⟩
    · exact resumeStep_grew pk ready quiet disj hstep
    · obtain ⟨hav, _⟩ := resumeStep_ok pk ready quiet disj stepRan
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at tail
      split at tail
      · rcases KWalk.run_bind_error tail with hsw | ⟨_, _, _, hfin⟩
        · have href : mid.kernel.allKvmReferenced = true := (hav.prefixData pk).noKvm.allKvmReferenced
          have hrun := VM.releaseUnheld_run_of_allKvmReferenced task.space mid href
          change Kvm.releaseUnheld task.space mid = _ at hsw
          rw [hrun] at hsw; cases hsw
        · cases hfin
      · cases tail
  · cases ran

end PrefixResume

/-! ## Exported `.resume` theorems -/

namespace AvoidRel

/-- The retry also carries isolated non-file parent mappings and their backing bytes
across the actual growing-stack attempts when a peer is resumed. -/
theorem resume_with_parent_reads {Q : Nat → Prop} {s u : KernelState} {tid : Tid} {answers es}
    (pk : PrefixData s.external) (ready : Files.DeliveryReady s.external)
    (quiet : ∀ task, tid = pid1 → s.external.task? pid1 = some task → task.signalPending = false)
    (disj : ∀ task entry wait, s.external.task? tid = some task →
      task.phase = .blocked entry wait → PrefixResume.WaitWriteDisjoint Q tid wait)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    AvoidRel Q s.external u.external ∧ SideKept s.external u.external ∧
      (tid ≠ pid1 → KernelFrame.ParentReads s.external u.external) := by
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  dsimp only
  rw [kernel]
  unfold Syscalls.resume at body
  let initCtx : Context := { kernel := s.external, answers := answers, cpu := Engine.cpuInfo P }
  have pk0 : PrefixData initCtx.kernel := pk
  have ready0 : Files.DeliveryReady initCtx.kernel := ready
  have quiet0 : ∀ task, tid = pid1 → initCtx.kernel.task? pid1 = some task → task.signalPending = false := quiet
  have disj0 : ∀ task entry wait, initCtx.kernel.task? tid = some task →
      task.phase = .blocked entry wait → PrefixResume.WaitWriteDisjoint Q tid wait := disj
  change AvoidRel Q initCtx.kernel last.kernel ∧ SideKept initCtx.kernel last.kernel ∧
    (tid ≠ pid1 → KernelFrame.ParentReads initCtx.kernel last.kernel)
  change (growingStacks (withDriverReleaseOnCompletion tid (resumeStep tid))).run initCtx = .ok (v, last) at body
  unfold growingStacks at body
  dsimp only [StateT.run] at body
  generalize fuelEq : initCtx.answers.length + 1 = fuel at body
  generalize stateEq : initCtx.kernel = state at body pk0 ready0 quiet0 disj0 ⊢
  generalize answersEq : initCtx.answers = ans at body
  clear fuelEq stateEq answersEq pk ready quiet disj
  induction fuel generalizing state ans with
  | zero => contradiction
  | succ fuel ih =>
    conv at body => lhs; whnf
    split at body
    · rename_i sp start count rem hstep
      dsimp only at body
      split at body
      · rename_i stack hmap
        have hgrow : AvoidRel Q state (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind) := by
          by_cases hpeer : (⟨sp⟩ : AddressSpaceId) ≠ ⟨0⟩
          · exact AvoidRel.grow_peer Q state hpeer start count stack.permissions stack.kind
          · have hzero : sp = 0 := by
              have : (⟨sp⟩ : AddressSpaceId) = ⟨0⟩ := Classical.not_not.mp hpeer
              exact congrArg AddressSpaceId.val this
            subst hzero
            exact AvoidRel.grow_zero hmap (fun pk' =>
              PrefixResume.withDriverRelease_grew pk' ready0 quiet0 disj0 hstep)
        have hqG := Quiet.grow state ⟨sp⟩ start count stack.permissions stack.kind
        have htasks : (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind).tasks = state.tasks :=
          hqG.tasks
        have hsideG := SideKept.grow state ⟨sp⟩ start count stack.permissions stack.kind
        obtain ⟨hih, hside, reads⟩ := ih _ (hgrow.prefixData pk0) (hsideG.ready ready0)
          (fun task h1 ht => quiet0 task h1 (by simpa only [KernelData.task?, htasks] using ht))
          (fun task e w ht => disj0 task e w (by simpa only [KernelData.task?, htasks] using ht))
          _ body
        have target := PrefixResume.withDriverRelease_grew pk0 ready0 quiet0 disj0 hstep
        have growReads := KernelFrame.ParentReads.grow target hmap
        exact ⟨hgrow.trans hih, hsideG.trans hside, fun peer => growReads.trans (reads peer)⟩
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj body)
      obtain ⟨avoid, side⟩ := PrefixResume.withDriverRelease_ok pk0 ready0 quiet0 disj0 accepted
      exact ⟨avoid, side, fun peer => Fields.PeerPages.Retry.completed_peer_reads pk0.peerPages ready0
        pk0.noKvm pk0.sockets (pk0.waits tid) peer accepted⟩
    · contradiction

/-- Accepted retries preserve the prefix data and the bytes outside the wait's write targets. -/
theorem resume {Q : Nat → Prop} {s u : KernelState} {tid : Tid} {answers es}
    (pk : PrefixData s.external) (ready : Files.DeliveryReady s.external)
    (quiet : ∀ task, tid = pid1 → s.external.task? pid1 = some task → task.signalPending = false)
    (disj : ∀ task entry wait, s.external.task? tid = some task →
      task.phase = .blocked entry wait → PrefixResume.WaitWriteDisjoint Q tid wait)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    AvoidRel Q s.external u.external ∧ SideKept s.external u.external := by
  obtain ⟨avoid, side, _⟩ := resume_with_parent_reads pk ready quiet disj step
  exact ⟨avoid, side⟩

end AvoidRel

namespace BssStep

/-- Any accepted `.resume tid answers` of a peer task (`tid ≠ pid1`) preserves PID 1's entire BSS. -/
theorem resume_peer {s u : KernelState} {tid : Tid} {answers es}
    (pk : PrefixData s.external) (ready : Files.DeliveryReady s.external) (hne : tid ≠ pid1)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    BssStep s.external u.external :=
  (AvoidRel.resume (Q := fun _ => True) pk ready
    (fun _ h1 _ => (hne h1).elim)
    (fun _ _ _ _ _ => .inl hne) step).1.bssAll (fun _ => trivial) pk

end BssStep

end ProvableZdr.Gate.Proof
