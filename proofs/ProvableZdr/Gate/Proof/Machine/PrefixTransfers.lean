import ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
import ProvableZdr.Gate.Proof.Machine.ChildIoctl
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps

/-!
# `AvoidRel` for transfer syscalls (`read`, `write`, `readv`, `writev`) and `ioctl`

Builds on `Machine/PrefixSyscallsA.lean` to prove `AvoidRel P` and `SideKept` for:
* `read` (0), given PID-1 disjointness from `[buf, buf + count)`;
* `write` (1), unconditionally (writes no user memory);
* `readv` (19), for peers (`k.current ≠ some pid1`);
* `writev` (20), unconditionally (writes no user memory);
* `ioctl` (16), on NSM (given two-region `NsmWriteDisjoint` for PID 1) or pipe;
and exports the pipe, AF_VSOCK, and signal `KCur` combinators used by `Machine/PrefixResume.lean`.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls CallSetup
open KCur

namespace PrefixTransfers

/-! ## Additional `KCur` combinators for transfers -/

theorem Ends.ret {P : Nat → Prop} {cur : Option Tid} {origin : KernelData} {out : Outcome}
    (good : Walk.NoRestore out) : Ends P cur origin (pure out : SysM Outcome) :=
  Ends.of_yields (Yields.ret out good)

theorem Ends.after {P : Nat → Prop} {cur : Option Tid} {origin : KernelData} {α : Type}
    {op : SysM α} {mid : α → Prop} {f : α → SysM Outcome}
    (first : Yields P cur op mid) (rest : ∀ v, mid v → Ends P cur origin (f v)) :
    Ends P cur origin (op >>= f) :=
  ⟨fun pk0 hc hav hlay hside ran => by
    obtain ⟨v, between, r1, r2⟩ := run_bind_ok ran
    have m := first.ok (hav.prefixData pk0) hc r1
    exact (rest v m.2.2.2.2).ok pk0 m.1 (hav.trans m.2.1) (hlay.trans m.2.2.1) (hside.trans m.2.2.2.1) r2,
   fun pk0 hc hav hlay hside ran => by
    rcases KWalk.run_bind_error ran with r1 | ⟨v, between, r1, r2⟩
    · exact (first.grew (hav.prefixData pk0) hc r1).pullback hlay pk0
    · have m := first.ok (hav.prefixData pk0) hc r1
      exact (rest v m.2.2.2.2).grew pk0 m.1 (hav.trans m.2.1) (hlay.trans m.2.2.1) (hside.trans m.2.2.2.1) r2⟩

theorem Ends.seq_anyCur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    {op : SysM Outcome} {f : Outcome → SysM Outcome}
    (h1 : Ends P cur origin op)
    (h2 : ∀ out, Walk.NoRestore out → ∀ cur', Ends P cur' origin (f out)) :
    Ends P cur origin (op >>= f) :=
  ⟨fun pk0 hc hav hlay hside ran => by
    obtain ⟨out, mid, r1, r2⟩ := run_bind_ok ran
    have m := h1.ok pk0 hc hav hlay hside r1
    exact (h2 out m.2.2.2 mid.kernel.current).ok pk0 rfl m.1 m.2.1 m.2.2.1 r2,
   fun pk0 hc hav hlay hside ran => by
    rcases KWalk.run_bind_error ran with r1 | ⟨out, mid, r1, r2⟩
    · exact h1.grew pk0 hc hav hlay hside r1
    · have m := h1.ok pk0 hc hav hlay hside r1
      exact (h2 out m.2.2.2 mid.kernel.current).grew pk0 rfl m.1 m.2.1 m.2.2.1 r2⟩

theorem Ends.returning {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    {body : SysM (BitVec 64)} (h : From P cur origin body) :
    Ends P cur origin (Outcome.returns <$> body) :=
  ⟨fun pk0 hc hav hlay hside ran => by
    rw [StateT.run_map] at ran
    cases inner : body.run _ with
    | error _ => rw [inner] at ran; cases ran
    | ok pair =>
      rw [inner] at ran; cases ran
      have m := h.ok pk0 hc hav hlay hside inner
      exact ⟨m.2.1, m.2.2.1, m.2.2.2, fun _ _ => nofun, fun _ _ => nofun⟩,
   fun pk0 hc hav hlay hside ran => by
    rw [StateT.run_map] at ran
    cases inner : body.run _ with
    | error _ => rw [inner] at ran; cases ran; exact h.grew pk0 hc hav hlay hside inner
    | ok pair => rw [inner] at ran; cases ran⟩

theorem earlyOk_done_none (P : Nat → Prop) (cur : Option Tid) {σ : Type} (s : σ) :
    Yields P cur (pure (ForInStep.done ((Option.none : Option Outcome), s)) : SysM _)
      (fun step => Walk.EarlyOk step.value) :=
  Yields.ret (ForInStep.done (Option.none, s)) (Walk.EarlyOk.none s)

theorem earlyOk_yield_none (P : Nat → Prop) (cur : Option Tid) {σ : Type} (s : σ) :
    Yields P cur (pure (ForInStep.yield ((Option.none : Option Outcome), s)) : SysM _)
      (fun step => Walk.EarlyOk step.value) :=
  Yields.ret (ForInStep.yield (Option.none, s)) (Walk.EarlyOk.none s)

theorem earlyOk_done_returns (P : Nat → Prop) (cur : Option Tid) {σ : Type} (value : BitVec 64) (s : σ) :
    Yields P cur (pure (ForInStep.done (some (Outcome.returns value), s)) : SysM _)
      (fun step => Walk.EarlyOk step.value) :=
  Yields.ret (ForInStep.done (some (Outcome.returns value), s)) (Walk.EarlyOk.returns value s)

theorem earlyOk_yields {P : Nat → Prop} {cur : Option Tid} {σ : Type} {r : Option Outcome × σ}
    (good : Walk.EarlyOk r) {out : Outcome} (eq : r.1 = some out) :
    Yields P cur (pure out : SysM Outcome) Walk.NoRestore :=
  Yields.ret out (good out eq)

/-! ## Common user-buffer, signal, and pipe combinators -/

/-- Every user buffer in `buffers` (and every suffix produced by `advanceBuffers`) is disjoint from `P`. -/
def BuffersAvoid (P : Nat → Prop) (buffers : List UserBuffer) : Prop :=
  ∀ b ∈ buffers, ∀ k < b.length, ∀ i < b.length - k,
    ¬ P ((BitVec.ofNat 64 (b.address + k)).toNat + i)

theorem BuffersAvoid.singleton {P : Nat → Prop} {addr : BitVec 64} {len limit : Nat}
    (hle : len ≤ limit) (hnoWrap : addr.toNat + len ≤ 2 ^ 64)
    (h : ∀ i < limit, ¬ P (addr.toNat + i)) :
    BuffersAvoid P [⟨addr.toNat, len⟩] := by
  intro b hb k hk i hi
  simp only [List.mem_singleton] at hb
  subst hb
  dsimp only at hk hi ⊢
  have hlt : addr.toNat + k < 2 ^ 64 := by omega
  have hbv : (BitVec.ofNat 64 (addr.toNat + k)).toNat = addr.toNat + k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [hbv, Nat.add_assoc]
  exact h (k + i) (by omega)

open LinuxUser.Syscalls.Files in
theorem importIovecs_cur (P : Nat → Prop) (cur : Option Tid) (vector : BitVec 64) (count : Nat) :
    Action P cur (importUserIovecs vector count) := by
  have allocation : Action P cur (IovecAllocationChoice.read count) := by
    unfold IovecAllocationChoice.read; repeat' kcur_step
  have loop (n : Nat) (xs : List Iovec) : Action P cur (copyIovecs.loop vector.toNat n xs) := by
    induction n generalizing xs with
    | zero => simp only [copyIovecs.loop]; exact Action.ret P cur _
    | succ n ih =>
      simp only [copyIovecs.loop]
      repeat' first
        | with_reducible apply Action.readBytes
        | with_reducible apply ih
        | kcur_step
  have copied : Action P cur (copyIovecs vector.toNat count) := by
    unfold copyIovecs
    repeat' first | with_reducible apply loop | kcur_step
  unfold importUserIovecs
  repeat' first | with_reducible exact allocation | with_reducible exact copied | kcur_step

theorem readBuffers_cur (P : Nat → Prop) (cur : Option Tid) (buffers : List UserBuffer)
    (count : Nat) (fault : Option Nat) :
    Action P cur (LinuxUser.Syscalls.Files.readBuffers buffers count fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first
    | with_reducible refine Action.loop _ _ _ (fun _ _ => ?_)
    | kcur_step

/-- The copy primitive of lean-x86 that `scatterWithCount` calls per buffer
(`PrefixSyscallsA`'s `Action.copy_count` proof, for `writeUserBytesEnd` itself). -/
private theorem copyEnd_cur (P : Nat → Prop) (cur : Option Tid) (addr : BitVec 64)
    (bytes : List UInt8) (count : Nat) (full : Bool)
    (ok : cur ≠ some pid1 ∨ ∀ i < min bytes.length count, ¬ P (addr.toNat + i)) :
    Action P cur (writeUserBytesEnd addr bytes count full) := by
  apply From.action; intro origin
  unfold writeUserBytesEnd
  repeat' first
    | (apply From.set
       · exact (copyToUser_current (by assumption)).trans (by assumption)
       · exact AvoidRel.trans (by assumption) (AvoidRel.copyToUser_any (by assumption) (by
           rcases ok with hne | hdisj
           · exact .inl (by rw [‹KernelData.current _ = cur›]; exact hne)
           · right; intro i hi
             have hlt : i < min bytes.length count := by
               have : (bytes.take count).length ≤ min bytes.length count := by simp; omega
               omega
             exact hdisj i hlt))
       · exact Space0Layout.trans (by assumption) (Space0Layout.copyToUser (by assumption))
       · exact SideKept.trans (by assumption) (SideKept.copyToUser (by assumption)))
    | with_reducible apply From.of_action (Action.fault _ _ ..)
    | kcur_from_step

theorem scatterCount_cur (P : Nat → Prop) (cur : Option Tid) (buffers : List UserBuffer)
    (bytes : List UInt8) (count : Nat) (ok : cur ≠ some pid1 ∨ BuffersAvoid P buffers) :
    Action P cur (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  have hloop {β : Type} (xs : List UserBuffer) (sub : ∀ x ∈ xs, x ∈ buffers) (init : β)
      (f : UserBuffer → β → SysM (ForInStep β)) (body : ∀ x ∈ buffers, ∀ st, Action P cur (f x st)) :
      Action P cur (forIn xs init f) := by
    induction xs generalizing init with
    | nil => simp only [List.forIn_nil]; exact Action.ret P cur init
    | cons b rest ih =>
      rw [List.forIn_cons]
      refine Action.bind (body b (sub b List.mem_cons_self) init) (fun step => ?_)
      cases step with
      | done st => exact Action.ret P cur st
      | yield st => exact ih (fun x hx => sub x (List.mem_cons_of_mem _ hx)) st
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first
    | (refine Action.bind (hloop buffers (fun _ h => h) _ _ (fun b hb st => ?_)) (fun _ => ?_))
    | (apply copyEnd_cur
       rcases ok with hne | hav
       · exact .inl hne
       · refine .inr fun i hi => ?_
         simp only [List.length_take] at hi
         have h0 := hav b hb 0 (by omega) i (by omega)
         simpa only [Nat.add_zero] using h0)
    | kcur_step

/-! ### Signals (`SIGPIPE` / `SIGXFSZ`) -/

theorem prepare_cur (P : Nat → Prop) (cur : Option Tid) (target : Tid) (receiver : Task)
    (signal : Nat) (code : BitVec 32) :
    Action P cur (SendSignal.prepare target receiver signal code) := by
  unfold SendSignal.prepare
  repeat' first
    | with_reducible apply PrefixSyscalls.discardStop_cur
    | with_reducible apply PrefixSyscalls.sendAction_cur
    | with_reducible apply PrefixSyscalls.sendIgnored_cur
    | with_reducible apply PrefixSyscalls.queueEntry_cur
    | kcur_step

theorem queue_cur (P : Nat → Prop) (cur : Option Tid) (target : Tid) (info : Signal.Info) :
    Action P cur (SendSignal.queue target info) :=
  Action.update _ (fun _ => rfl)
    (fun k _ _ => AvoidRel.modifyTask P k target _ (fun _ => rfl) (fun _ h => h) (fun _ h => h)
      (fun _ _ h => h) (fun _ h => h) (fun _ _ _ h => h _ _) (fun _ _ _ h => h _ _)
      (fun _ _ s => ⟨s.rseq, s.notify, s.phase⟩))
    (fun _ _ _ => Space0Layout.of_sameSpace0 rfl)
    (fun k => ⟨id, fun ready => ⟨ready.root, by
      have h := ready.init
      rw [task?_modifyTask]; split
      · rename_i eq; subst eq; cases h0 : k.task? pid1 <;> rw [h0] at h <;> simp at h ⊢; exact h
      · exact h, ready.actions⟩⟩)

theorem fileSizeSignal_cur (P : Nat → Prop) (cur : Option Tid) :
    Action P cur SendSignal.sendFileSizeSignal := by
  unfold SendSignal.sendFileSizeSignal
  repeat' first
    | with_reducible apply prepare_cur
    | with_reducible apply queue_cur
    | kcur_step

theorem signal_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (target : Tid) (receiver : Task)
    (signal : Nat) (code : BitVec 32) :
    Ends P cur origin (Tkill.send target receiver signal code) := by
  unfold Tkill.send SendSignal.killCaller
  repeat' first
    | exact Ends.fatal ready _ _
    | with_reducible apply From.of_action (prepare_cur P cur ..)
    | with_reducible apply From.of_action (queue_cur P cur ..)
    | kcur_ends_step
    | kcur_from_step

/-! ### Pipe ends -/

section PipeEnds
open LinuxUser.Syscalls.Pipe

theorem pipeOf_cur (P : Nat → Prop) (cur : Option Tid) (id : PipeId) :
    Action P cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' kcur_step

theorem setPipe_cur (P : Nat → Prop) (cur : Option Tid) (id : PipeId) (pipe : LinuxUser.Pipe) :
    Action P cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id pipe) :=
  Action.update _ (fun _ => rfl) (fun _ _ _ => AvoidRel.of_same)
    (fun _ _ _ => Space0Layout.of_sameSpace0 rfl) (fun _ => SideKept.of_same)

theorem notifyReaders_cur (P : Nat → Prop) (cur : Option Tid) (id : PipeId) :
    Action P cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) :=
  Action.update _ (fun _ => rfl) (fun k _ _ => AvoidRel.notifyPipeReaders P k id _)
    (fun _ _ _ => Space0Layout.of_sameSpace0 rfl) (fun _ => SideKept.of_same)

theorem notifyWriters_cur (P : Nat → Prop) (cur : Option Tid) (id : PipeId) :
    Action P cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) :=
  Action.update _ (fun _ => rfl) (fun k _ _ => AvoidRel.notifyPipeWriters P k id _)
    (fun _ _ _ => Space0Layout.of_sameSpace0 rfl) (fun _ => SideKept.of_same)

theorem notifyAfterWrite_cur (P : Nat → Prop) (cur : Option Tid) (id : PipeId) (first : Bool) :
    Action P cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first
    | with_reducible apply notifyReaders_cur
    | with_reducible apply notifyWriters_cur
    | kcur_step

theorem peek_cur (P : Nat → Prop) (cur : Option Tid) (n : Nat) : Action P cur (peekAnswers n) := by
  unfold peekAnswers; repeat' kcur_step

theorem discard_cur {P : Nat → Prop} {cur : Option Tid} {α : Type} {op : SysM α}
    (act : Action P cur op) : Action P cur (discard op) :=
  show Action P cur (op >>= fun _ => pure PUnit.unit) from Action.bind act (fun _ => Action.ret P cur _)

theorem readCount_cur (P : Nat → Prop) (cur : Option Tid) : Action P cur readCount := by
  unfold readCount; repeat' kcur_step

/-- The bound the pipe read pass (lean-x86) puts on the reply's count. -/
theorem ofCount_cur (P : Nat → Prop) (cur : Option Tid) (available n : Nat) :
    Action P cur (Pipe.ReadChoice.ofCount available n) := by
  unfold Pipe.ReadChoice.ofCount; repeat' kcur_step

/-- The failure choice of the pipe write pass (lean-x86). -/
theorem pipeWriteChoice_cur (P : Nat → Prop) (cur : Option Tid) (chunks : Nat) :
    Action P cur (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read
  repeat' first | with_reducible exact peek_cur P cur _ | with_reducible apply discard_cur | kcur_step

theorem readPass_cur (P : Nat → Prop) (cur : Option Tid) (file : OpenFileId) (opened : OpenFile)
    (id : PipeId) (buffers : List UserBuffer) (count : Nat) (first : Bool)
    (ok : cur ≠ some pid1 ∨ BuffersAvoid P buffers) :
    Yields P cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id buffers count first) Walk.NoRestore := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible exact readCount_cur P cur
    | with_reducible apply ofCount_cur
    | with_reducible apply discard_cur
    | with_reducible apply pipeOf_cur
    | with_reducible exact scatterCount_cur P cur buffers _ _ ok
    | with_reducible apply setPipe_cur
    | with_reducible apply notifyReaders_cur
    | with_reducible apply notifyWriters_cur
    | kcur_yields_step
    | kcur_step

private theorem readIterator_cur (P : Nat → Prop) (cur : Option Tid) (file : OpenFileId)
    (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer) (count : Nat)
    (ok : cur ≠ some pid1 ∨ BuffersAvoid P buffers) :
    Yields P cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
      file opened id buffers count) Walk.NoRestore := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first
    | with_reducible exact readPass_cur P cur file opened id buffers count true ok
    | with_reducible apply pipeOf_cur
    | kcur_yields_step
    | kcur_step

theorem pipeRead_cur (P : Nat → Prop) (cur : Option Tid) (file : OpenFileId) (opened : OpenFile)
    (id : PipeId) (buffer count : BitVec 64)
    (ok : cur ≠ some pid1 ∨ (buffer.toNat + min count.toNat Files.maxRwCount ≤ 2 ^ 64 ∧
      ∀ i < count.toNat, ¬ P (buffer.toNat + i))) :
    Yields P cur (Pipe.read file opened id buffer count) Walk.NoRestore :=
  readIterator_cur P cur _ _ _ _ _ (ok.imp _root_.id fun ⟨hw, hd⟩ =>
    BuffersAvoid.singleton (Nat.min_le_left _ _) hw hd)

set_option maxHeartbeats 3000000 in
theorem writePass_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count written : Nat) (first : Bool) :
    Ends P cur origin ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | (refine Ends.seq_anyCur (signal_cur ready _ _ _ _) (fun _ _ cur' => ?_))
    | with_reducible apply From.of_action (pipeOf_cur P _ _)
    | with_reducible apply From.of_action (setPipe_cur P _ ..)
    | with_reducible apply From.of_action (notifyAfterWrite_cur P _ ..)
    | with_reducible apply From.of_action (notifyReaders_cur P _ _)
    | with_reducible exact From.of_action (Action.discarded (Action.answer P _))
    | with_reducible apply From.of_action (pipeWriteChoice_cur P _ _)
    | with_reducible refine From.of_action (Action.loop _ _ _ (fun _ _ => ?_))
    | with_reducible apply readBuffers_cur
    | kcur_ends_step
    | kcur_from_step
    | kcur_step

theorem pipeWrite_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (file : OpenFileId) (opened : OpenFile)
    (id : PipeId) (buffer count : BitVec 64) :
    Ends P cur origin (Pipe.write file opened id buffer count) := by
  unfold Pipe.write
  repeat' first
    | with_reducible exact writePass_cur ready ..
    | kcur_ends_step
    | kcur_from_step

theorem pipeVector_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (address : BitVec 64) (count : BitVec 32) (writing : Bool)
    (ok : writing = true ∨ cur ≠ some pid1) :
    Ends P cur origin (Pipe.vector file opened id address count writing) := by
  unfold Pipe.vector
  cases writing with
  | true =>
    simp only [ite_true]
    repeat' first
      | with_reducible exact writePass_cur ready ..
      | with_reducible apply From.of_action (importIovecs_cur P cur ..)
      | kcur_ends_step
      | kcur_from_step
  | false =>
    have hpeer : cur ≠ some pid1 := by rcases ok with h | h; cases h; exact h
    simp only [Bool.false_eq_true, ite_false]
    repeat' first
      | with_reducible exact Ends.of_yields (readIterator_cur P cur file opened id _ _ (.inl hpeer))
      | with_reducible apply From.of_action (importIovecs_cur P cur ..)
      | kcur_ends_step
      | kcur_from_step

end PipeEnds

/-! ## Regular files (`read`, `write`, `readv`, `writev`) -/

section RegularFiles
open LinuxUser.Syscalls.Files

private theorem avoid_removeFilePrivileges (P : Nat → Prop) (k : KernelData) (file : FileId)
    (cred : Credentials) :
    AvoidRel P k (k.removeFilePrivileges file cred) ∧
    Space0Layout k (k.removeFilePrivileges file cred) ∧
    SideKept k (k.removeFilePrivileges file cred) := by
  have hsub : ∀ p ∈ (k.removeFilePrivileges file cred).fileSystem.pages, p ∈ k.fileSystem.pages := by
    intro p mem; exact mem
  refine ⟨AvoidRel.of_bss (fun _ => fun alloc =>
      BssFrame.of_pageFrame alloc (fun _ _ => rfl) rfl (fun _ _ _ _ => rfl)
        ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun p mem => .inl (hsub p mem),
          fun _ sp found q _ hit => .inl ⟨sp, q, found, hit⟩, fun a _ pg => .inl ⟨a, pg⟩⟩)
      (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
      (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
      (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
      (fun pk => pk.sockets) (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
      (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _)),
    Space0Layout.of_sameSpace0 rfl,
    ⟨NoKvmDevice.removeFilePrivileges, ReadyKept.same⟩⟩

private theorem writeFile_full (P : Nat → Prop) (k : KernelData) (file : FileId) (pos : Nat)
    (bytes : List UInt8) :
    (k.writeFile file pos bytes).current = k.current ∧
    AvoidRel P k (k.writeFile file pos bytes) ∧
    Space0Layout k (k.writeFile file pos bytes) ∧
    SideKept k (k.writeFile file pos bytes) := by
  have hcur : (k.writeFile file pos bytes).current = k.current := (Quiet.writeFile k file pos bytes).current
  refine ⟨hcur, AvoidRel.writeFile P k file pos bytes, Space0Layout.writeFile k file pos bytes,
    ⟨NoKvmDevice.writeFile, (Handled.of_quiet (Quiet.writeFile k file pos bytes)).ready⟩⟩

private theorem written_full (P : Nat → Prop) (k : KernelData) (file : FileId) (pos : Nat)
    (bytes : List UInt8) (cred : Credentials) :
    ((k.writeFile file pos bytes).removeFilePrivileges file cred).current = k.current ∧
    AvoidRel P k ((k.writeFile file pos bytes).removeFilePrivileges file cred) ∧
    Space0Layout k ((k.writeFile file pos bytes).removeFilePrivileges file cred) ∧
    SideKept k ((k.writeFile file pos bytes).removeFilePrivileges file cred) := by
  have hw := writeFile_full P k file pos bytes
  have hr := avoid_removeFilePrivileges P (k.writeFile file pos bytes) file cred
  exact ⟨hw.1, hw.2.1.trans hr.1, hw.2.2.1.trans hr.2.1, hw.2.2.2.trans hr.2.2⟩

private theorem setOffset_after_openFilePresent {P : Nat → Prop} {k mid : KernelData}
    {id : OpenFileId} {file : OpenFile} (hopen : mid.openFiles = k.openFiles)
    (found : k.openFiles.openFiles.get? id = some file) (n : Nat) :
    AvoidRel P mid (mid.setOpenFileOffset id file n) :=
  AvoidRel.setOpenFileOffset (hopen ▸ found) n

private theorem writeFile_openFiles (k : KernelData) (file : FileId) (pos : Nat) (bytes : List UInt8) :
    (k.writeFile file pos bytes).openFiles = k.openFiles := by
  unfold KernelData.writeFile
  split
  · rfl
  · cases k.fileSystem.contents.get? file with
    | none => rfl
    | some c => cases c with
      | unknown _ => rfl
      | known _ _ => exact (BssStep.syncFile_meta _ file).2.2.1

private theorem written_openFiles (k : KernelData) (file : FileId) (pos : Nat) (bytes : List UInt8)
    (cred : Credentials) :
    ((k.writeFile file pos bytes).removeFilePrivileges file cred).openFiles = k.openFiles :=
  writeFile_openFiles k file pos bytes

private theorem written_offset_full {P : Nat → Prop} {k : KernelData} {file : FileId} {pos : Nat}
    {bytes : List UInt8} {cred : Credentials} {id : OpenFileId} {of : OpenFile}
    (found : k.openFiles.openFiles.get? id = some of) (off : Nat) :
    (((k.writeFile file pos bytes).removeFilePrivileges file cred).setOpenFileOffset id of off).current = k.current ∧
    AvoidRel P k (((k.writeFile file pos bytes).removeFilePrivileges file cred).setOpenFileOffset id of off) ∧
    Space0Layout k (((k.writeFile file pos bytes).removeFilePrivileges file cred).setOpenFileOffset id of off) ∧
    SideKept k (((k.writeFile file pos bytes).removeFilePrivileges file cred).setOpenFileOffset id of off) :=
  let hw := written_full P k file pos bytes cred
  ⟨hw.1, hw.2.1.trans (setOffset_after_openFilePresent (written_openFiles k file pos bytes cred) found off),
   hw.2.2.1.trans (Space0Layout.of_sameSpace0 rfl), hw.2.2.2.trans SideKept.of_same⟩

private theorem copyToUser_openFiles {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (hw : k.copyToUser addr bytes = some u) : u.openFiles = k.openFiles := by
  unfold KernelData.copyToUser at hw
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
  obtain ⟨task, _, _, _, _, _, rfl⟩ := hw
  have go (n page : Nat) (s : KernelData) :
      (KernelData.copyFilePages.go task.space s page n).openFiles = s.openFiles := by
    induction n generalizing s page with
    | zero => rfl
    | succ n ih =>
      simp only [KernelData.copyFilePages.go]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      cases got : s.copyFilePage task.space page with
      | none => exact ih _ _
      | some ch =>
        have hch : ch.openFiles = s.openFiles := by
          unfold KernelData.copyFilePage at got
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
          obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got; rfl
        exact (ih _ _).trans hch
  unfold KernelData.copyFilePages; split <;> first | rfl | exact go _ _ k

private theorem writeIovecBytes_peer {P : Nat → Prop} {k u : KernelData}
    {buffers : List Iovec} {bytes : List UInt8} (hpeer : k.current ≠ some pid1)
    (ok : writeIovecBytes k buffers bytes = some u) :
    u.current = k.current ∧ u.openFiles = k.openFiles ∧
    AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
  induction buffers generalizing k bytes with
  | nil =>
    simp only [writeIovecBytes] at ok; cases ok
    exact ⟨rfl, rfl, .refl P _, .refl _, .refl _⟩
  | cons buffer rest ih =>
    cases bytes with
    | nil =>
      simp only [writeIovecBytes] at ok; cases ok
      exact ⟨rfl, rfl, .refl P _, .refl _, .refl _⟩
    | cons b bs =>
      simp only [writeIovecBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨mid, copied, tail⟩ := ok
      have hc := copyToUser_current copied
      have ho := copyToUser_openFiles copied
      have hav : AvoidRel P k mid := AvoidRel.copyToUser_any copied (.inl hpeer)
      have hlay : Space0Layout k mid := Space0Layout.copyToUser copied
      have hside : SideKept k mid := SideKept.copyToUser copied
      obtain ⟨hc2, ho2, hav2, hlay2, hside2⟩ := ih (hc ▸ hpeer) tail
      exact ⟨hc2.trans hc, ho2.trans ho, hav.trans hav2, hlay.trans hlay2, hside.trans hside2⟩

private theorem readTransferBytes_length_le (k : KernelData) {ctx : ReadTransferContext}
    (reg : ReadRegularContext k ctx) (count : Nat) :
    (readTransferBytes k reg count).length ≤ count := by
  unfold readTransferBytes FileContents.read
  simp only [Option.getD_some, List.length_map, List.length_range]
  exact Nat.min_le_left _ _

private theorem deviceGap_cur (P : Nat → Prop) (cur : Option Tid) (call : String) (md : FileMetadata) :
    Action P cur (gapOnDeviceNodeOrDevtmpfsFile call md) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap; repeat' kcur_step

/-- The `O_DIRECT` gap of the regular-file transfers (lean-x86). -/
private theorem directGap_cur (P : Nat → Prop) (cur : Option Tid) {k : KernelData} {table : FileTable}
    (call : String) (file : FileContext k table) : Action P cur (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer; repeat' kcur_step

private theorem holds_cur (P : Nat → Prop) (cur : Option Tid) (r : Recorded Bool) (fact : MissingFact) :
    Action P cur (r.requireHolds fact) := by
  unfold Recorded.requireHolds liftRequire
  cases r.requireHoldsExcept fact with
  | ok _ => exact Action.ret P cur ()
  | error f => exact Action.stop P cur _ (fun _ _ _ _ => by cases f <;> nofun)

private theorem limit_cur (P : Nat → Prop) (cur : Option Tid) (resource : Nat) :
    Action P cur (resourceLimit resource) := by
  unfold resourceLimit; repeat' kcur_step

private theorem iovecsAccess_cur (P : Nat → Prop) (cur : Option Tid) (a : AddressSpace.Access)
    (buffers : List Iovec) (count : Nat) :
    Action P cur (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => simp only [checkIovecsAccess]; exact Action.ret P cur ()
  | cons buffer rest ih =>
    cases count with
    | zero => simp only [checkIovecsAccess]; exact Action.ret P cur ()
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply ih | kcur_step

private theorem readChoice_cur (P : Nat → Prop) (cur : Option Tid) (call : String)
    (position : TransferPosition) (k : KernelData) (context : ReadTransferContext)
    (regular : Option (ReadRegularContext k context)) :
    Action P cur (readTransferChoice call position k context regular) := by
  unfold readTransferChoice; repeat' kcur_step

private theorem writeError_cur (P : Nat → Prop) (cur : Option Tid) (error : Errno) :
    Action P cur (WriteError.read error) := by
  unfold WriteError.read; repeat' kcur_step

/-- The refusal of a write to an immutable file (lean-x86). -/
private theorem immutable_cur (P : Nat → Prop) (cur : Option Tid) (call : String) (md : FileMetadata) :
    Action P cur (immutableRefusal? call md) := by
  unfold immutableRefusal?
  repeat' first
    | with_reducible exact Action.peekAnswer P cur
    | with_reducible apply writeError_cur
    | kcur_step

private theorem beforeCeiling_cur (P : Nat → Prop) (cur : Option Tid) (md : FileMetadata) :
    Action P cur (WriteError.readBeforeSizeCeiling md) := by
  unfold WriteError.readBeforeSizeCeiling
  repeat' first | with_reducible apply writeError_cur | kcur_step

private theorem beforeSeal_cur (P : Nat → Prop) (cur : Option Tid) (md : FileMetadata) (ch : Bool) :
    Action P cur (WriteError.readBeforeSeal md ch) := by
  unfold WriteError.readBeforeSeal; repeat' kcur_step

private theorem atLimit_cur (P : Nat → Prop) (cur : Option Tid) (md : FileMetadata) :
    Action P cur (WriteError.readAtFileSizeLimit md) := by
  unfold WriteError.readAtFileSizeLimit failAtFileSizeLimit
  repeat' first
    | with_reducible exact fileSizeSignal_cur P cur
    | with_reducible apply beforeCeiling_cur
    | kcur_step

private theorem limitRefusal_cur (P : Nat → Prop) (cur : Option Tid) (md : FileMetadata)
    (openFile : OpenFile) (limit : ResourceLimit) (pos req : Nat) :
    Action P cur (limitRefusal? md openFile limit pos req) := by
  unfold limitRefusal?
  repeat' first
    | with_reducible apply atLimit_cur
    | with_reducible apply beforeCeiling_cur
    | kcur_step

private theorem writeChoice_cur (P : Nat → Prop) (cur : Option Tid) (call : String)
    (pos : TransferPosition) (k : KernelData) (ctx : WriteTransferContext)
    (md : FileMetadata) (reg : Option (WriteRegularContext k ctx)) :
    Action P cur (writeTransferChoice call pos k ctx md reg) := by
  unfold writeTransferChoice
  repeat' first
    | with_reducible apply holds_cur
    | with_reducible apply writeError_cur
    | kcur_step

private theorem writeRefusal_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    (hc : k.current = cur) (hav : AvoidRel P origin k) (hlay : Space0Layout origin k)
    (hside : SideKept origin k) (call : String) (md : FileMetadata) (cred : Credentials)
    (file : FileId) (openFile : OpenFile) (limit : ResourceLimit) (seals : FileSeals)
    (size pos req : Nat) (follows : Bool) (checkSource : Nat → SysM Unit)
    (source : ∀ n, Action P cur (checkSource n)) :
    From P cur origin (writeRefusal? k call md cred file openFile limit seals size pos req follows checkSource) := by
  unfold writeRefusal?
  repeat' first
    | (apply From.effect
       · exact hc
       · exact hav.trans (avoid_removeFilePrivileges P k file cred).1
       · exact hlay.trans (avoid_removeFilePrivileges P k file cred).2.1
       · exact hside.trans (avoid_removeFilePrivileges P k file cred).2.2)
    | with_reducible apply From.of_action (limitRefusal_cur P cur ..)
    | with_reducible apply From.of_action (immutable_cur P cur ..)
    | with_reducible apply From.of_action (holds_cur P cur ..)
    | with_reducible apply From.of_action (beforeSeal_cur P cur ..)
    | with_reducible apply From.of_action (source _)
    | kcur_from_step

private theorem readEffect_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    {table : FileTable} (hc : k.current = cur) (hav : AvoidRel P origin k)
    (hlay : Space0Layout origin k) (hside : SideKept origin k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context)
    (ok : cur ≠ some pid1 ∨ ∀ i < context.request, ¬ P (context.buffer + i)) :
    From P cur origin (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  cases choice with
  | failedBeforeTransfer failure => exact From.of_action (Action.ret P cur _)
  | transferred success =>
    dsimp only
    have hlen : (readTransferBytes k success.regular success.count.val).length ≤ context.request := by
      have h1 := readTransferBytes_length_le k success.regular success.count.val
      have h2 := success.count.bounded
      have h3 := success.regular.bound_eq
      have h4 : transferBound context.toTransfer.request (success.regular.size - context.toTransfer.position)
          (context.toTransfer.space.readPrefix k.backing .write context.toTransfer.buffer context.toTransfer.request).bytes.length ≤
          context.toTransfer.request := Nat.min_le_left _ _
      have hreq : context.toTransfer.request = context.request := rfl
      omega
    cases hcp : k.copyToUser context.buffer (readTransferBytes k success.regular success.count.val) with
    | none => exact From.of_action (Action.stop P cur _ (fun _ _ _ _ => by nofun))
    | some k1 =>
      dsimp only
      have hok1 : k.current ≠ some pid1 ∨
          ∀ i < (readTransferBytes k success.regular success.count.val).length, ¬ P (context.buffer + i) :=
        ok.imp (fun hne => hc ▸ hne) (fun hd i hi => hd i (Nat.lt_of_lt_of_le hi hlen))
      have hav1 : AvoidRel P k k1 := AvoidRel.copyToUser_any hcp hok1
      have hlay1 : Space0Layout k k1 := Space0Layout.copyToUser hcp
      have hside1 : SideKept k k1 := SideKept.copyToUser hcp
      have hcur1 : k1.current = cur := (copyToUser_current hcp).trans hc
      exact From.effect _ hcur1
        ((hav.trans hav1).trans (setOffset_after_openFilePresent (copyToUser_openFiles hcp) context.openFilePresent _))
        (hlay.trans hlay1) ((hside.trans hside1).trans SideKept.of_same)
  | stoppedDuringTransfer stopped =>
    dsimp only
    have hlen : (readTransferBytes k stopped.regular stopped.copied.val).length ≤ context.request := by
      have h1 := readTransferBytes_length_le k stopped.regular stopped.copied.val
      have h2 := stopped.copied.property
      have h3 := stopped.regular.bound_eq
      have h4 : transferBound context.toTransfer.request (stopped.regular.size - context.toTransfer.position)
          (context.toTransfer.space.readPrefix k.backing .write context.toTransfer.buffer context.toTransfer.request).bytes.length ≤
          context.toTransfer.request := Nat.min_le_left _ _
      have hreq : context.toTransfer.request = context.request := rfl
      omega
    cases hcp : k.copyToUser context.buffer (readTransferBytes k stopped.regular stopped.copied.val) with
    | none => exact From.of_action (Action.stop P cur _ (fun _ _ _ _ => by nofun))
    | some k1 =>
      dsimp only
      have hok1 : k.current ≠ some pid1 ∨
          ∀ i < (readTransferBytes k stopped.regular stopped.copied.val).length, ¬ P (context.buffer + i) :=
        ok.imp (fun hne => hc ▸ hne) (fun hd i hi => hd i (Nat.lt_of_lt_of_le hi hlen))
      have hav1 : AvoidRel P k k1 := AvoidRel.copyToUser_any hcp hok1
      have hlay1 : Space0Layout k k1 := Space0Layout.copyToUser hcp
      have hside1 : SideKept k k1 := SideKept.copyToUser hcp
      have hcur1 : k1.current = cur := (copyToUser_current hcp).trans hc
      split
      · exact From.effect _ hcur1 (hav.trans hav1) (hlay.trans hlay1) (hside.trans hside1)
      · exact From.effect _ hcur1
          ((hav.trans hav1).trans (setOffset_after_openFilePresent (copyToUser_openFiles hcp) context.openFilePresent _))
          (hlay.trans hlay1) ((hside.trans hside1).trans SideKept.of_same)

theorem readFile_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    {table : FileTable} (hc : k.current = cur) (hav : AvoidRel P origin k)
    (hlay : Space0Layout origin k) (hside : SideKept origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64)
    (ok : cur ≠ some pid1 ∨ ∀ i < count.toNat, ¬ P (buffer.toNat + i)) :
    Ends P cur origin (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible refine Ends.returning ?_
    | exact readEffect_cur hc hav hlay hside _ _ ok
    | with_reducible apply From.of_action (deviceGap_cur P cur ..)
    | with_reducible apply From.of_action (directGap_cur P cur ..)
    | with_reducible apply From.of_action (readChoice_cur P cur ..)
    | kcur_ends_step
    | kcur_from_step

private theorem readvChoice_cur (P : Nat → Prop) (cur : Option Tid) {k : KernelData}
    {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    Action P cur (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read; repeat' kcur_step

private theorem readvEffect_peer {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    {table : FileTable} (hpeer : cur ≠ some pid1) (hc : k.current = cur)
    (hav : AvoidRel P origin k) (hlay : Space0Layout origin k) (hside : SideKept origin k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    From P cur origin (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (rename_i hwi
       obtain ⟨hc1, ho1, hav1, hlay1, hside1⟩ := writeIovecBytes_peer (P := P) (hc ▸ hpeer) hwi
       first
         | exact From.effect _ (hc1.trans hc)
             ((hav.trans hav1).trans (setOffset_after_openFilePresent ho1 context.openFilePresent _))
             (hlay.trans hlay1) ((hside.trans hside1).trans SideKept.of_same)
         | exact From.effect _ (hc1.trans hc) (hav.trans hav1) (hlay.trans hlay1) (hside.trans hside1))
    | kcur_from_step

theorem readvFile_peer {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    {table : FileTable} (hpeer : cur ≠ some pid1) (hc : k.current = cur)
    (hav : AvoidRel P origin k) (hlay : Space0Layout origin k) (hside : SideKept origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    From P cur origin (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | exact readvEffect_peer hpeer hc hav hlay hside _ _
    | with_reducible apply From.of_action (importIovecs_cur P cur ..)
    | with_reducible apply From.of_action (deviceGap_cur P cur ..)
    | with_reducible apply From.of_action (directGap_cur P cur ..)
    | with_reducible apply From.of_action (iovecsAccess_cur P cur ..)
    | with_reducible apply From.of_action (readvChoice_cur P cur ..)
    | kcur_from_step

private theorem writeEffect_full {P : Nat → Prop} {k : KernelData} {table : FileTable}
    (context : Write.FileTarget.Context k table) (choice : Write.FileTarget.Choice k context) :
    (Write.effect k (.file context) choice).kernel.current = k.current ∧
    AvoidRel P k (Write.effect k (.file context) choice).kernel ∧
    Space0Layout k (Write.effect k (.file context) choice).kernel ∧
    SideKept k (Write.effect k (.file context) choice).kernel := by
  unfold Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' ((try dsimp [Effect.returning]) <;> first
    | exact ⟨rfl, .refl P _, .refl _, .refl _⟩
    | exact ⟨rfl, (avoid_removeFilePrivileges P k _ _).1, (avoid_removeFilePrivileges P k _ _).2.1,
        (avoid_removeFilePrivileges P k _ _).2.2⟩
    | exact written_offset_full context.openFilePresent _
    | exact written_full P k _ _ _ _
    | split)

set_option maxHeartbeats 2000000 in
theorem writeFile_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    {table : FileTable} (hc : k.current = cur) (hav : AvoidRel P origin k)
    (hlay : Space0Layout origin k) (hside : SideKept origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Ends P cur origin (Write.executeFile d space buffer count) := by
  unfold Write.executeFile WriteKnownContext.refusal? requireUnsealedWrite
  repeat' first
    | with_reducible refine Ends.returning ?_
    | (apply From.effect
       · exact (writeEffect_full (P := P) ..).1.trans hc
       · exact hav.trans (writeEffect_full (P := P) ..).2.1
       · exact hlay.trans (writeEffect_full (P := P) ..).2.2.1
       · exact hside.trans (writeEffect_full (P := P) ..).2.2.2)
    | (with_reducible apply writeRefusal_cur hc hav hlay hside; intro n; exact Action.checkUserAccess P cur ..)
    | with_reducible apply From.of_action (deviceGap_cur P cur ..)
    | with_reducible apply From.of_action (directGap_cur P cur ..)
    | with_reducible apply From.of_action (limit_cur P cur _)
    | with_reducible apply From.of_action (limitRefusal_cur P cur ..)
    | with_reducible apply From.of_action (immutable_cur P cur ..)
    | with_reducible apply From.of_action (writeChoice_cur P cur ..)
    | kcur_ends_step
    | kcur_from_step

private theorem writevChoice_cur (P : Nat → Prop) (cur : Option Tid) {k : KernelData}
    {table : FileTable} (context : Writev.FileTarget.Context k table) :
    Action P cur (Writev.Choice.read k (.file context)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show Action P cur (α := Writev.FileTarget.Choice k context) _
  repeat' first
    | with_reducible apply holds_cur
    | with_reducible apply writeError_cur
    | kcur_step

private theorem writevEffect_full {P : Nat → Prop} {k : KernelData} {table : FileTable}
    (context : Writev.FileTarget.Context k table) (choice : Writev.FileTarget.Choice k context) :
    (Writev.effect k (.file context) choice).kernel.current = k.current ∧
    AvoidRel P k (Writev.effect k (.file context) choice).kernel ∧
    Space0Layout k (Writev.effect k (.file context) choice).kernel ∧
    SideKept k (Writev.effect k (.file context) choice).kernel := by
  unfold Writev.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
  repeat' ((try dsimp [Effect.returning]) <;> first
    | exact ⟨rfl, .refl P _, .refl _, .refl _⟩
    | exact ⟨rfl, (avoid_removeFilePrivileges P k _ _).1, (avoid_removeFilePrivileges P k _ _).2.1,
        (avoid_removeFilePrivileges P k _ _).2.2⟩
    | exact written_offset_full context.openFilePresent _
    | exact written_full P k _ _ _ _
    | split)

set_option maxHeartbeats 2000000 in
theorem writevFile_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    {table : FileTable} (hc : k.current = cur) (hav : AvoidRel P origin k)
    (hlay : Space0Layout origin k) (hside : SideKept origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    From P cur origin (Writev.executeFile d space vector count) := by
  unfold Writev.executeFile WriteIovecKnownContext.refusal? requireUnsealedWrite
  repeat' first
    | (apply From.effect
       · exact (writevEffect_full (P := P) ..).1.trans hc
       · exact hav.trans (writevEffect_full (P := P) ..).2.1
       · exact hlay.trans (writevEffect_full (P := P) ..).2.2.1
       · exact hside.trans (writevEffect_full (P := P) ..).2.2.2)
    | (with_reducible apply writeRefusal_cur hc hav hlay hside; intro n; exact iovecsAccess_cur P cur ..)
    | with_reducible apply From.of_action (importIovecs_cur P cur ..)
    | with_reducible apply From.of_action (deviceGap_cur P cur ..)
    | with_reducible apply From.of_action (directGap_cur P cur ..)
    | with_reducible apply From.of_action (limit_cur P cur _)
    | with_reducible apply From.of_action (limitRefusal_cur P cur ..)
    | with_reducible apply From.of_action (immutable_cur P cur ..)
    | with_reducible apply From.of_action (writevChoice_cur P cur ..)
    | kcur_from_step

end RegularFiles

/-! ## AF_VSOCK sockets -/

section Sockets
open LinuxUser.Syscalls.Socket

theorem vsockHeld_cur (P : Nat → Prop) (cur : Option Tid) (file : OpenFileId) :
    Action P cur ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' kcur_step

theorem messageGather_cur (P : Nat → Prop) (cur : Option Tid) (buffers : List UserBuffer) (count : Nat) :
    Action P cur (Message.gather buffers count) := by
  unfold Message.gather
  repeat' first
    | with_reducible apply readBuffers_cur
    | with_reducible exact peek_cur P cur _
    | with_reducible apply discard_cur
    | kcur_step

private theorem vsockWait_cur (P : Nat → Prop) (cur : Option Tid) (iter : SocketTransfer)
    (wait : VsockWait) :
    Yields P cur ((privconst% LinuxUser.Syscalls.Socket.Vsock
      LinuxUser.Syscalls.Socket.Vsock.waitFor) iter wait) Walk.NoRestore := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  unfold Stream.stopped
  repeat' first
    | kcur_yields_step
    | kcur_step

theorem brokenPipe_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (completed : Nat) (flags : BitVec 32) :
    Ends P cur origin (Stream.brokenPipe completed flags) := by
  unfold Stream.brokenPipe Stream.stopped
  repeat' first
    | (refine Ends.seq_anyCur (signal_cur ready _ _ _ _) (fun _ good _ => ?_))
    | exact Ends.ret (by assumption)
    | kcur_ends_step
    | kcur_from_step

set_option maxHeartbeats 2500000 in
theorem vsockReceive_cur (P : Nat → Prop) (cur : Option Tid) (iter : SocketTransfer)
    (resuming : Bool) (ok : cur ≠ some pid1 ∨ BuffersAvoid P iter.buffers) :
    Yields P cur (Vsock.receive iter resuming) Walk.NoRestore := by
  unfold Vsock.receive
  repeat' first
    | with_reducible exact vsockWait_cur P cur ..
    | (refine Yields.bind_post (vsockWait_cur P cur ..) (fun _ good => Yields.ret _ good))
    | with_reducible apply vsockHeld_cur
    | with_reducible apply PrefixSyscalls.vsockSetState_cur
    | with_reducible exact readCount_cur P cur
    | with_reducible exact scatterCount_cur P cur iter.buffers _ _ ok
    | kcur_yields_step
    | kcur_step

set_option maxHeartbeats 2500000 in
theorem vsockSend_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (iter : SocketTransfer) :
    Ends P cur origin (Vsock.send iter) := by
  unfold Vsock.send Stream.stopped
  repeat' first
    | exact brokenPipe_cur ready _ _
    | with_reducible exact Ends.of_yields (vsockWait_cur P cur ..)
    | (refine Ends.after (Yields.range Walk.EarlyOk _ _ _ (Walk.EarlyOk.none _) (fun _ _ kept => ?_)) (fun _ good => ?_))
    | with_reducible exact earlyOk_done_none P cur _
    | with_reducible exact earlyOk_yield_none P cur _
    | with_reducible exact earlyOk_done_returns P cur _ _
    | exact Ends.of_yields (earlyOk_yields (by assumption) (by assumption))
    | with_reducible apply From.of_action (vsockHeld_cur P cur _)
    | with_reducible apply messageGather_cur
    | with_reducible apply PrefixSyscalls.inetEmit_cur
    | with_reducible apply PrefixSyscalls.vsockSetState_cur
    | kcur_ends_step
    | kcur_from_step
    | kcur_yields_step
    | kcur_step

theorem heldSocket_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData} (file : OpenFileId)
    {f : SocketId × LinuxUser.Socket → SysM Outcome}
    (rest : ∀ id sock st, sock.protocolState = .vsock st → Ends P cur origin (f (id, sock))) :
    Ends P cur origin (heldSocket file >>= f) :=
  ⟨fun pk0 hc hav hlay hside ran => by
    obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
    obtain ⟨same, st, kind⟩ := Files.held_socket_protocol (hav.prefixData pk0).sockets held
    exact (rest id sock st kind).ok pk0 (same ▸ hc) (same ▸ hav) (same ▸ hlay) (same ▸ hside) tail,
   fun pk0 hc hav hlay hside ran => by
    rcases KWalk.run_bind_error ran with h1 | ⟨⟨id, sock⟩, mid, held, tail⟩
    · unfold heldSocket at h1
      repeat' first | cases h1 | split at h1 | simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
    · obtain ⟨same, st, kind⟩ := Files.held_socket_protocol (hav.prefixData pk0).sockets held
      exact (rest id sock st kind).grew pk0 (same ▸ hc) (same ▸ hav) (same ▸ hlay) (same ▸ hside) tail⟩

theorem socketReceive_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (iter : SocketTransfer) (addressed : Bool)
    (ok : cur ≠ some pid1 ∨ BuffersAvoid P iter.buffers) :
    Ends P cur origin (Transfer.receive iter addressed) := by
  unfold Transfer.receive
  refine heldSocket_cur _ (fun id sock st kind => ?_)
  dsimp only
  try simp only [kind]
  repeat' first
    | with_reducible exact Ends.of_yields (vsockReceive_cur P cur iter _ ok)
    | kcur_ends_step
    | kcur_from_step

theorem socketSend_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (iter : SocketTransfer) (addressed : Bool) :
    Ends P cur origin (Transfer.send iter addressed) := by
  unfold Transfer.send
  refine heldSocket_cur _ (fun id sock st kind => ?_)
  dsimp only
  try simp only [kind]
  repeat' first
    | with_reducible exact vsockSend_cur ready ..
    | kcur_ends_step
    | kcur_from_step

theorem socketVector_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (file : OpenFileId) (flags : BitVec 32)
    (address : BitVec 64) (count : BitVec 32) (write : Bool)
    (ok : write = true ∨ cur ≠ some pid1) :
    Ends P cur origin (Transfer.vector file flags address count write) := by
  unfold Transfer.vector
  refine Ends.seq (From.of_action (importIovecs_cur P cur address count.toNat)) (fun imported => ?_)
  cases imported with
  | failed _ => exact Ends.returns P cur _
  | empty => exact Ends.returns P cur _
  | imported iovecs =>
    dsimp only
    cases write with
    | true =>
      exact socketSend_cur ready _ _
    | false =>
      have hpeer : cur ≠ some pid1 := by rcases ok with h | h; cases h; exact h
      exact socketReceive_cur _ _ (.inl hpeer)

end Sockets

/-! ## Transfer target dispatch (`read`, `write`, `readv`, `writev`) -/

section Targets
open LinuxUser.Syscalls.Files

private theorem driverRead_cur (P : Nat → Prop) (cur : Option Tid) {file : DriverFile}
    {method : TransferRequest → SysM (BitVec 64)} (found : file.read? = some method)
    (request : TransferRequest) : Action P cur (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact Action.ret P cur _

private theorem driverWrite_cur (P : Nat → Prop) (cur : Option Tid) {file : DriverFile}
    {method : TransferRequest → SysM (BitVec 64)} (found : file.write? = some method)
    (request : TransferRequest) : Action P cur (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact Action.ret P cur _

private theorem readTarget_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    {table : FileTable} (hc : k.current = cur) (hav : AvoidRel P origin k)
    (hlay : Space0Layout origin k) (hside : SideKept origin k)
    (d : DescriptorContext k table) (plain : Transfers.TransferTarget d.openFile.target)
    (space : AddressSpace) (buffer count : BitVec 64) (access : ReadBuffer d buffer.toNat count.toNat)
    (ok : cur ≠ some pid1 ∨ (buffer.toNat + min count.toNat Files.maxRwCount ≤ 2 ^ 64 ∧
      ∀ i < count.toNat, ¬ P (buffer.toNat + i))) :
    Ends P cur origin (FileOperations.read d space buffer count access) := by
  unfold FileOperations.read
  split <;> first
    | exact readFile_cur hc hav hlay hside d space buffer count (ok.imp _root_.id And.right)
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact Ends.of_yields (pipeRead_cur P cur _ _ _ buffer count ok)
    | (apply Ends.stop; intro _ _ _ _; nofun)
    | skip
  · unfold DriverFile.transferGap
    repeat' first
      | with_reducible apply From.of_action (driverRead_cur P cur (by assumption) _)
      | kcur_ends_step
      | kcur_from_step
  · split
    · exact Ends.returns P cur _
    · exact socketReceive_cur _ _
        (ok.imp id fun ⟨hw, hd⟩ => BuffersAvoid.singleton (Nat.min_le_left _ _) hw hd)

private theorem writeTarget_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    {table : FileTable} (ready : Files.DeliveryReady origin) (hc : k.current = cur)
    (hav : AvoidRel P origin k) (hlay : Space0Layout origin k) (hside : SideKept origin k)
    (d : DescriptorContext k table) (plain : Transfers.TransferTarget d.openFile.target)
    (space : AddressSpace) (buffer count : BitVec 64) (access : WriteBuffer d buffer.toNat count.toNat) :
    Ends P cur origin (FileOperations.write d space buffer count access) := by
  unfold FileOperations.write
  split <;> first
    | exact writeFile_cur hc hav hlay hside d space buffer count
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact pipeWrite_cur ready _ _ _ buffer count
    | exact socketSend_cur ready _ _
    | (apply Ends.stop; intro _ _ _ _; nofun)
    | skip
  · unfold DriverFile.transferGap
    repeat' first
      | with_reducible apply From.of_action (driverWrite_cur P cur (by assumption) _)
      | kcur_ends_step
      | kcur_from_step

private theorem readvTarget_peer {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    {table : FileTable} (ready : Files.DeliveryReady origin) (hpeer : cur ≠ some pid1)
    (hc : k.current = cur) (hav : AvoidRel P origin k) (hlay : Space0Layout origin k)
    (hside : SideKept origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (vector : BitVec 64) (count : BitVec 32) :
    Ends P cur origin (FileOperations.readv d space vector count) := by
  unfold FileOperations.readv
  split <;> first
    | exact Ends.returning (readvFile_peer hpeer hc hav hlay hside d space vector count)
    | exact pipeVector_cur ready _ _ _ vector count false (.inr hpeer)
    | exact socketVector_cur ready _ _ vector count false (.inr hpeer)
    | (apply Ends.stop; intro _ _ _ _; nofun)
    | skip
  · unfold DriverFile.transferGap
    repeat' first
      | with_reducible apply From.of_action (driverRead_cur P cur (by assumption) _)
      | with_reducible apply From.of_action (importIovecs_cur P cur ..)
      | kcur_ends_step
      | kcur_from_step

private theorem writevTarget_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    {table : FileTable} (ready : Files.DeliveryReady origin) (hc : k.current = cur)
    (hav : AvoidRel P origin k) (hlay : Space0Layout origin k) (hside : SideKept origin k)
    (d : DescriptorContext k table) (plain : Transfers.TransferTarget d.openFile.target)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) (access : WriteAccess d) :
    Ends P cur origin (FileOperations.writev d space vector count access) := by
  unfold FileOperations.writev
  split <;> first
    | exact Ends.returning (writevFile_cur hc hav hlay hside d space vector count)
    | exact (plain.1 _ (by assumption)).elim
    | exact pipeVector_cur ready _ _ _ vector count true (.inl rfl)
    | exact socketVector_cur ready _ _ vector count true (.inl rfl)
    | (apply Ends.stop; intro _ _ _ _; nofun)
    | skip
  · unfold DriverFile.transferGap
    repeat' first
      | with_reducible apply From.of_action (driverWrite_cur P cur (by assumption) _)
      | with_reducible apply From.of_action (importIovecs_cur P cur ..)
      | kcur_ends_step
      | kcur_from_step

/-- Body-level `AvoidRel` + `SideKept` + `ValidGrowthTarget` starting directly at `ctx.kernel`. -/
structure AtStart (P : Nat → Prop) (cur : Option Tid) (Inv : KernelData → Prop) (body : SysM Outcome) : Prop where
  ok : ∀ {ctx next out}, PrefixData ctx.kernel → ctx.kernel.current = cur → Inv ctx.kernel →
    body.run ctx = .ok (out, next) →
    AvoidRel P ctx.kernel next.kernel ∧ SideKept ctx.kernel next.kernel ∧ Walk.NoRestore out
  grew : ∀ {ctx sp start count rem}, PrefixData ctx.kernel → ctx.kernel.current = cur → Inv ctx.kernel →
    body.run ctx = .error (.input (.grewStack sp start count rem)) →
    ValidGrowthTarget ctx.kernel sp start count

/-- General `growingStacks` wrapper for bodies parameterized by a kernel property preserved by `StackGrowth.grow`. -/
theorem growing_with {P : Nat → Prop} {cur : Option Tid} {Inv : KernelData → Prop}
    {body : SysM Outcome}
    (hgrowInv : ∀ k id start count perms kind, PrefixData k → Inv k →
      AvoidRel (fun _ => True) k (StackGrowth.grow k id start count perms kind) →
      Inv (StackGrowth.grow k id start count perms kind))
    (hbody : AtStart P cur Inv body)
    {ctx next : Context} {out : Outcome}
    (pk : PrefixData ctx.kernel) (hcur : ctx.kernel.current = cur) (hinv : Inv ctx.kernel)
    (ran : (growingStacks body).run ctx = .ok (out, next)) :
    AvoidRel P ctx.kernel next.kernel ∧ SideKept ctx.kernel next.kernel ∧ Walk.NoRestore out := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran pk hcur hinv ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · rename_i sp start count rem hstep
      dsimp only at ran
      split at ran
      · rename_i stack hmap
        have hcurG : (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind).current = cur := by
          unfold StackGrowth.grow; split <;> exact hcur
        have hgrowAll : AvoidRel (fun _ => True) state
            (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind) := by
          by_cases hpeer : (⟨sp⟩ : AddressSpaceId) ≠ ⟨0⟩
          · exact AvoidRel.grow_peer (fun _ => True) state hpeer start count stack.permissions stack.kind
          · have hzero : sp = 0 := by
              have : (⟨sp⟩ : AddressSpaceId) = ⟨0⟩ := Classical.not_not.mp hpeer
              exact congrArg AddressSpaceId.val this
            subst hzero
            exact AvoidRel.grow_zero hmap (fun pk' => hbody.grew pk' hcur hinv hstep)
        have hgrow : AvoidRel P state (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind) :=
          hgrowAll.mono (fun _ _ => trivial)
        obtain ⟨hih, hside, hpost⟩ := ih _ (hgrow.prefixData pk) hcurG
          (hgrowInv state ⟨sp⟩ start count stack.permissions stack.kind pk hinv hgrowAll) _ ran
        exact ⟨hgrow.trans hih, (SideKept.grow state ..).trans hside, hpost⟩
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact hbody.ok pk hcur hinv accepted
    · contradiction

private theorem front_error {ctx : Context} {fd sp start count rem : Nat}
    {tail : (table : FileTable) → AddressSpace → Option (DescriptorContext ctx.kernel table) → SysM Outcome}
    (ran : (getFileTable >>= fun table => getAddressSpace >>= fun space =>
      descriptorContext? ctx.kernel table fd >>= fun d => tail table space d).run ctx =
        .error (.input (.grewStack sp start count rem))) :
    ∃ table space d mid, ctx.kernel.currentFileTable? = some table ∧ mid.kernel = ctx.kernel ∧
      (tail table space d).run mid = .error (.input (.grewStack sp start count rem)) := by
  rcases KWalk.run_bind_error ran with h1 | ⟨table, c1, r1, ran⟩
  · unfold getFileTable at h1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
    split at h1 <;> cases h1
  · obtain ⟨rfl, hft⟩ := Transfers.run_getFileTable r1
    rcases KWalk.run_bind_error ran with h2 | ⟨space, c2, r2, ran⟩
    · unfold getAddressSpace at h2; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h2
      split at h2 <;> cases h2
    · have eq2 := Walk.Reads.space r2
      rcases KWalk.run_bind_error ran with h3 | ⟨d, c3, r3, ran⟩
      · unfold descriptorContext? at h3; repeat' first | cases h3 | split at h3
      · exact ⟨table, space, d, c3, hft, (Walk.Reads.descriptor _ _ _ r3).trans eq2, ran⟩

private theorem check_no_grew {α : Type} {op : SysM α}
    (hreads : Walk.Reads op)
    (hno : ∀ {ctx sp start count rem}, op.run ctx ≠ .error (.input (.grewStack sp start count rem)))
    {f : α → SysM Outcome} {ctx : Context} {sp start count rem : Nat}
    (ran : (op >>= f).run ctx = .error (.input (.grewStack sp start count rem))) :
    ∃ x mid, mid.kernel = ctx.kernel ∧ (f x).run mid = .error (.input (.grewStack sp start count rem)) := by
  rcases KWalk.run_bind_error ran with h1 | ⟨x, mid, r1, r2⟩
  · exact (hno h1).elim
  · exact ⟨x, mid, hreads r1, r2⟩

private theorem transferSupport_no_grew {k : KernelData} {table : FileTable}
    (call : String) (d : DescriptorContext k table) (field : OpenTarget.Properties → TransferSupport)
    {ctx : Context} {sp start count rem : Nat} :
    (transferSupport call d field).run ctx ≠ .error (.input (.grewStack sp start count rem)) := by
  intro h; unfold transferSupport at h; repeat' first | cases h | split at h

private theorem run_get_bind_error {α : Type} {f : Context → SysM α} {ctx : Context} {e : Stop}
    (ran : ((get : SysM Context) >>= f).run ctx = .error e) : (f ctx).run ctx = .error e := by
  simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran

private theorem checkRead_no_grew {k : KernelData} {table : FileTable}
    (call : String) (d : DescriptorContext k table) (buf cnt : Nat)
    {ctx : Context} {sp start count rem : Nat} :
    (checkRead call d buf cnt).run ctx ≠ .error (.input (.grewStack sp start count rem)) := by
  intro h; unfold checkRead at h
  split at h
  · rcases KWalk.run_bind_error h with h1 | ⟨_, _, _, h2⟩
    · exact transferSupport_no_grew call d _ h1
    · repeat' first | cases h2 | split at h2
  · cases h

private theorem checkWrite_no_grew {k : KernelData} {table : FileTable}
    (call : String) (d : DescriptorContext k table) (buf cnt : Nat)
    {ctx : Context} {sp start count rem : Nat} :
    (checkWrite call d buf cnt).run ctx ≠ .error (.input (.grewStack sp start count rem)) := by
  intro h; unfold checkWrite at h
  split at h
  · rcases KWalk.run_bind_error h with h1 | ⟨_, _, _, h2⟩
    · exact transferSupport_no_grew call d _ h1
    · repeat' first | cases h2 | split at h2
  · cases h

private theorem checkReadVector_no_grew {k : KernelData} {table : FileTable}
    (call : String) (d : DescriptorContext k table)
    {ctx : Context} {sp start count rem : Nat} :
    (checkReadVector call d).run ctx ≠ .error (.input (.grewStack sp start count rem)) := by
  intro h; unfold checkReadVector at h
  split at h
  · rcases KWalk.run_bind_error h with h1 | ⟨_, _, _, h2⟩
    · exact transferSupport_no_grew call d _ h1
    · repeat' first | cases h2 | split at h2
  · cases h

private theorem checkWriteVector_no_grew {k : KernelData} {table : FileTable}
    (call : String) (d : DescriptorContext k table)
    {ctx : Context} {sp start count rem : Nat} :
    (checkWriteVector call d).run ctx ≠ .error (.input (.grewStack sp start count rem)) := by
  intro h; unfold checkWriteVector at h
  split at h
  · rcases KWalk.run_bind_error h with h1 | ⟨_, _, _, h2⟩
    · exact transferSupport_no_grew call d _ h1
    · repeat' first | cases h2 | split at h2
  · cases h

private def TransferInv (k : KernelData) : Prop :=
  Files.DeliveryReady k ∧ Transfers.CallerTargets k

private theorem TransferInv.grow {k : KernelData} {id : AddressSpaceId} {start count perm kind}
    (h : TransferInv k) : TransferInv (StackGrowth.grow k id start count perm kind) :=
  ⟨(SideKept.grow k id start count perm kind).ready h.1, h.2.grow id start count perm kind⟩

private theorem readBody_start (P : Nat → Prop) (cur : Option Tid) (args : Read.Arguments)
    (ok : cur ≠ some pid1 ∨ (args.buffer.toNat + min args.count.toNat Files.maxRwCount ≤ 2 ^ 64 ∧
      ∀ i < args.count.toNat, ¬ P (args.buffer.toNat + i))) :
    AtStart P cur TransferInv (Read.execute args) := by
  refine ⟨fun {ctx next out} pk hc hinv ran => ?_, fun {ctx sp start count rem} pk hc hinv ran => ?_⟩
  · unfold Read.execute at ran
    have ran := Transfers.run_get_bind ran; dsimp only at ran
    obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
    cases d with
    | none => cases ran; rw [same]; exact ⟨.refl P _, .refl _, fun _ _ => nofun, fun _ _ => nofun⟩
    | some d =>
      dsimp only at ran
      have plain := hinv.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
      obtain ⟨checked, c1, hchk, ran⟩ := run_bind_ok ran
      have eq1 : c1.kernel = ctx.kernel := (Transfers.checkedRead _ _ _ _ hchk).trans same
      cases checked with
      | error _ => cases ran; rw [eq1]; exact ⟨.refl P _, .refl _, fun _ _ => nofun, fun _ _ => nofun⟩
      | ok acc =>
        dsimp only at ran
        have res := (readTarget_cur hc (.refl P _) (.refl _) (.refl _) d plain space _ _ acc ok).ok
          pk (eq1 ▸ hc) (eq1 ▸ .refl P _) (eq1 ▸ .refl _) (eq1 ▸ .refl _) ran
        exact ⟨res.1, res.2.2.1, res.2.2.2⟩
  · unfold Read.execute at ran
    have ran := run_get_bind_error ran; dsimp only at ran
    obtain ⟨table, space, d, mid, found, same, ran⟩ := front_error ran
    cases d with
    | none => cases ran
    | some d =>
      dsimp only at ran
      have plain := hinv.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
      obtain ⟨checked, c1, hchk, ran⟩ := check_no_grew (Transfers.checkedRead _ _ _ _) (checkRead_no_grew _ _ _ _) ran
      have eq1 : c1.kernel = ctx.kernel := hchk.trans same
      cases checked with
      | error _ => cases ran
      | ok acc =>
        dsimp only at ran
        exact (readTarget_cur hc (.refl P _) (.refl _) (.refl _) d plain space _ _ acc ok).grew
          pk (eq1 ▸ hc) (eq1 ▸ .refl P _) (eq1 ▸ .refl _) (eq1 ▸ .refl _) ran

private theorem writeBody_start (P : Nat → Prop) (cur : Option Tid) (args : Write.Arguments) :
    AtStart P cur TransferInv (Write.execute args) := by
  refine ⟨fun {ctx next out} pk hc hinv ran => ?_, fun {ctx sp start count rem} pk hc hinv ran => ?_⟩
  · unfold Write.execute at ran
    have ran := Transfers.run_get_bind ran; dsimp only at ran
    obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
    cases d with
    | none => cases ran; rw [same]; exact ⟨.refl P _, .refl _, fun _ _ => nofun, fun _ _ => nofun⟩
    | some d =>
      dsimp only at ran
      have plain := hinv.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
      obtain ⟨checked, c1, hchk, ran⟩ := run_bind_ok ran
      have eq1 : c1.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ hchk).trans same
      cases checked with
      | error _ => cases ran; rw [eq1]; exact ⟨.refl P _, .refl _, fun _ _ => nofun, fun _ _ => nofun⟩
      | ok acc =>
        dsimp only at ran
        have res := (writeTarget_cur hinv.1 hc (.refl P _) (.refl _) (.refl _) d plain space _ _ acc).ok
          pk (eq1 ▸ hc) (eq1 ▸ .refl P _) (eq1 ▸ .refl _) (eq1 ▸ .refl _) ran
        exact ⟨res.1, res.2.2.1, res.2.2.2⟩
  · unfold Write.execute at ran
    have ran := run_get_bind_error ran; dsimp only at ran
    obtain ⟨table, space, d, mid, found, same, ran⟩ := front_error ran
    cases d with
    | none => cases ran
    | some d =>
      dsimp only at ran
      have plain := hinv.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
      obtain ⟨checked, c1, hchk, ran⟩ := check_no_grew (Transfers.checkedWrite _ _ _ _) (checkWrite_no_grew _ _ _ _) ran
      have eq1 : c1.kernel = ctx.kernel := hchk.trans same
      cases checked with
      | error _ => cases ran
      | ok acc =>
        dsimp only at ran
        exact (writeTarget_cur hinv.1 hc (.refl P _) (.refl _) (.refl _) d plain space _ _ acc).grew
          pk (eq1 ▸ hc) (eq1 ▸ .refl P _) (eq1 ▸ .refl _) (eq1 ▸ .refl _) ran

private theorem readvBody_peer (P : Nat → Prop) (cur : Option Tid) (hpeer : cur ≠ some pid1)
    (args : Readv.Arguments) : AtStart P cur TransferInv (Readv.execute args) := by
  refine ⟨fun {ctx next out} pk hc hinv ran => ?_, fun {ctx sp start count rem} pk hc hinv ran => ?_⟩
  · unfold Readv.execute at ran
    have ran := Transfers.run_get_bind ran; dsimp only at ran
    obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
    cases d with
    | none => cases ran; rw [same]; exact ⟨.refl P _, .refl _, fun _ _ => nofun, fun _ _ => nofun⟩
    | some d =>
      dsimp only at ran
      obtain ⟨checked, c1, hchk, ran⟩ := run_bind_ok ran
      have eq1 : c1.kernel = ctx.kernel := (Transfers.checkedReadVector _ _ hchk).trans same
      cases checked with
      | error _ => cases ran; rw [eq1]; exact ⟨.refl P _, .refl _, fun _ _ => nofun, fun _ _ => nofun⟩
      | ok _ =>
        dsimp only at ran
        have res := (readvTarget_peer hinv.1 hpeer hc (.refl P _) (.refl _) (.refl _) d space _ _).ok
          pk (eq1 ▸ hc) (eq1 ▸ .refl P _) (eq1 ▸ .refl _) (eq1 ▸ .refl _) ran
        exact ⟨res.1, res.2.2.1, res.2.2.2⟩
  · unfold Readv.execute at ran
    have ran := run_get_bind_error ran; dsimp only at ran
    obtain ⟨table, space, d, mid, found, same, ran⟩ := front_error ran
    cases d with
    | none => cases ran
    | some d =>
      dsimp only at ran
      obtain ⟨checked, c1, hchk, ran⟩ := check_no_grew (Transfers.checkedReadVector _ _) (checkReadVector_no_grew _ _) ran
      have eq1 : c1.kernel = ctx.kernel := hchk.trans same
      cases checked with
      | error _ => cases ran
      | ok _ =>
        dsimp only at ran
        exact (readvTarget_peer hinv.1 hpeer hc (.refl P _) (.refl _) (.refl _) d space _ _).grew
          pk (eq1 ▸ hc) (eq1 ▸ .refl P _) (eq1 ▸ .refl _) (eq1 ▸ .refl _) ran

private theorem writevBody_start (P : Nat → Prop) (cur : Option Tid) (args : Writev.Arguments) :
    AtStart P cur TransferInv (Writev.execute args) := by
  refine ⟨fun {ctx next out} pk hc hinv ran => ?_, fun {ctx sp start count rem} pk hc hinv ran => ?_⟩
  · unfold Writev.execute at ran
    have ran := Transfers.run_get_bind ran; dsimp only at ran
    obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
    cases d with
    | none => cases ran; rw [same]; exact ⟨.refl P _, .refl _, fun _ _ => nofun, fun _ _ => nofun⟩
    | some d =>
      dsimp only at ran
      have plain := hinv.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
      obtain ⟨checked, c1, hchk, ran⟩ := run_bind_ok ran
      have eq1 : c1.kernel = ctx.kernel := (Transfers.checkedWriteVector _ _ hchk).trans same
      cases checked with
      | error _ => cases ran; rw [eq1]; exact ⟨.refl P _, .refl _, fun _ _ => nofun, fun _ _ => nofun⟩
      | ok acc =>
        dsimp only at ran
        have res := (writevTarget_cur hinv.1 hc (.refl P _) (.refl _) (.refl _) d plain space _ _ acc).ok
          pk (eq1 ▸ hc) (eq1 ▸ .refl P _) (eq1 ▸ .refl _) (eq1 ▸ .refl _) ran
        exact ⟨res.1, res.2.2.1, res.2.2.2⟩
  · unfold Writev.execute at ran
    have ran := run_get_bind_error ran; dsimp only at ran
    obtain ⟨table, space, d, mid, found, same, ran⟩ := front_error ran
    cases d with
    | none => cases ran
    | some d =>
      dsimp only at ran
      have plain := hinv.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
      obtain ⟨checked, c1, hchk, ran⟩ := check_no_grew (Transfers.checkedWriteVector _ _) (checkWriteVector_no_grew _ _) ran
      have eq1 : c1.kernel = ctx.kernel := hchk.trans same
      cases checked with
      | error _ => cases ran
      | ok acc =>
        dsimp only at ran
        exact (writevTarget_cur hinv.1 hc (.refl P _) (.refl _) (.refl _) d plain space _ _ acc).grew
          pk (eq1 ▸ hc) (eq1 ▸ .refl P _) (eq1 ▸ .refl _) (eq1 ▸ .refl _) ran

end Targets

/-! ## Exported transfer syscall theorems (`read`, `write`, `readv`, `writev`) -/

theorem read {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ready : Files.DeliveryReady k) (targets : Transfers.CallerTargets k)
    (ok : k.current ≠ some pid1 ∨ (raw.arg2.toNat + min raw.arg3.toNat Files.maxRwCount ≤ 2 ^ 64 ∧
      ∀ i < raw.arg3.toNat, ¬ P (raw.arg2.toNat + i)))
    (ran : Syscalls.execute k 0 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := fun raw => growingStacks
      (Files.Read.execute (Files.Read.Arguments.decode raw))) rfl
    (fun body => growing_with (fun _ _ _ _ _ _ _ h _ => h.grow)
      (readBody_start P k.current _ ok) pk rfl ⟨ready, targets⟩ body) ran

theorem write {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ready : Files.DeliveryReady k) (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := fun raw => growingStacks
      (Files.Write.execute (Files.Write.Arguments.decode raw))) rfl
    (fun body => growing_with (fun _ _ _ _ _ _ _ h _ => h.grow)
      (writeBody_start P k.current _) pk rfl ⟨ready, targets⟩ body) ran

theorem readv {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ready : Files.DeliveryReady k) (targets : Transfers.CallerTargets k)
    (hpeer : k.current ≠ some pid1)
    (ran : Syscalls.execute k 19 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := fun raw => growingStacks
      (Files.Readv.execute (Files.Readv.Arguments.decode raw))) rfl
    (fun body => growing_with (fun _ _ _ _ _ _ _ h _ => h.grow)
      (readvBody_peer P k.current hpeer _) pk rfl ⟨ready, targets⟩ body) ran

theorem writev {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ready : Files.DeliveryReady k) (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 20 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := fun raw => growingStacks
      (Files.Writev.execute (Files.Writev.Arguments.decode raw))) rfl
    (fun body => growing_with (fun _ _ _ _ _ _ _ h _ => h.grow)
      (writevBody_start P k.current _) pk rfl ⟨ready, targets⟩ body) ran

/-! ## `ioctl` (16): NSM device and pipe ends -/

/-- Two-region disjointness for PID 1's `Nsm.ioctl`: both the 32-byte `nsm_raw` struct at `address`
(in PID 1's BSS) and the response buffer `[resp_addr, resp_addr + min responseMax resp_len)`
named inside `nsm_raw` are disjoint from `P`. -/
def NsmWriteDisjoint (P : Nat → Prop) (k : KernelData) (address : BitVec 64) : Prop :=
  (∀ i < 32, Pid1BssAddress (address.toNat + i) ∧ ¬ P (address.toNat + i)) ∧
  ∀ sp, k.space? ⟨0⟩ = some sp →
    let raw := (List.range 32).map fun i => sp.readByte k.backing (address.toNat + i)
    ∀ i < min Nsm.responseMax (littleEndianAt raw 24 8),
      ¬ P ((BitVec.ofNat 64 (littleEndianAt raw 16 8)).toNat + i)

theorem NsmWriteDisjoint.of_bss {P : Nat → Prop} {k u : KernelData} {address : BitVec 64}
    (pk : PrefixData k) (hbss : BssStep k u) (h : NsmWriteDisjoint P k address) :
    NsmWriteDisjoint P u address := by
  refine ⟨h.1, fun spU hspU => ?_⟩
  have frame := hbss pk.peerPages.2
  have hspK : ∃ spK, k.space? ⟨0⟩ = some spK := by
    obtain ⟨sp0, _, _, h0, _⟩ := pk.bssValid.bssMapping (address.toNat + 0) (h.1 0 (by decide)).1
    exact ⟨sp0, h0⟩
  obtain ⟨spK, hspK⟩ := hspK
  have hraw : ((List.range 32).map fun i => spU.readByte u.backing (address.toNat + i)) =
      ((List.range 32).map fun i => spK.readByte k.backing (address.toNat + i)) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hrange := (h.1 i hi).1
    obtain ⟨sp0, pm0, pb0, hsp0, hmap0, hback0, hkind0, hwr0, _, _⟩ := pk.bssValid.bssMapping _ hrange
    cases Option.some.inj (hsp0.symm.trans hspK)
    obtain ⟨homit, hlow⟩ := pk.peerPages.1 spK _ pm0 pb0 hspK hmap0 hkind0 hwr0 hback0
    have hnotFile := pk.peerPages.2.apart _ pb0 ⟨spK, pm0, hspK, hmap0, hback0, hkind0, hwr0⟩
    have prot : ProtectedPage k pb0 := ⟨homit, hlow, hnotFile, address.toNat + i, pm0, hrange, by simp [hspK, hmap0], hback0⟩
    have hmapU : spU.mappingAt? (address.toNat + i) = some pm0 := by
      have eq := frame.bssMap (address.toNat + i) hrange
      rw [hspU, hspK, Option.bind_some, Option.bind_some, hmap0] at eq
      exact eq
    unfold AddressSpace.readByte AddressSpace.resolve
    simp only [hmapU, hmap0, hback0, Option.bind_some, Option.map_some]
    exact frame.pages pb0 prot _ (Nat.mod_lt _ (by decide))
  simpa only [hraw] using h.2 spK hspK

private theorem readUserBytes_raw {ctx mid : Context} {address : BitVec 64} {raw : List UInt8}
    (pk : PrefixData ctx.kernel) (hpid1 : ctx.kernel.current = some pid1)
    (ran : (readUserBytes address 32).run ctx = .ok (some raw, mid)) :
    mid.kernel = ctx.kernel ∧ raw.length = 32 ∧
    ∃ sp, ctx.kernel.space? ⟨0⟩ = some sp ∧
      raw = (List.range 32).map fun i => sp.readByte ctx.kernel.backing (address.toNat + i) := by
  have hsame := Walk.Reads.readBytes address 32 ran
  refine ⟨hsame, ?_⟩
  unfold readUserBytes at ran
  obtain ⟨_, c1, r1, ran⟩ := run_bind_ok ran
  have eq1 := Walk.Reads.access .read address.toNat 32 r1
  simp only [show (32 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at ran
  have ran := Transfers.run_get_bind ran
  obtain ⟨sp, c2, r2, ran⟩ := run_bind_ok ran
  have hsp : c1.kernel.currentSpace? = some sp := by
    unfold getAddressSpace at r2
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at r2
    split at r2 <;> cases r2; assumption
  have hsp0 : ctx.kernel.space? ⟨0⟩ = some sp := by
    rw [eq1] at hsp
    unfold KernelData.currentSpace? KernelData.currentTask? at hsp
    rw [hpid1, Option.bind_some] at hsp
    cases ht : ctx.kernel.task? pid1 with
    | none => rw [ht] at hsp; cases hsp
    | some t =>
      rw [ht, Option.bind_some, pk.bssValid.pid1Space t ht] at hsp
      exact hsp
  have eq2 := (Walk.Reads.space r2).trans eq1
  by_cases hr : AddressSpace.isUserRange address.toNat 32 = true
  · simp only [hr, ite_true] at ran
    cases hbytes : sp.readBytes c1.kernel.backing address.toNat 32 with
    | none => rw [hbytes] at ran; cases ran
    | some bytes =>
      rw [hbytes] at ran
      rw [eq1] at hbytes
      unfold AddressSpace.readBytes at hbytes
      simp only [Option.bind_eq_bind, guard, Option.pure_def] at hbytes
      split at hbytes
      · simp only [Option.bind_some, Option.some.injEq] at hbytes
        obtain ⟨ok, c3, r3, ran⟩ := run_bind_ok ran
        split at ran
        · cases ran
        · cases ran
          rw [← hbytes]
          exact ⟨by simp, sp, hsp0, rfl⟩
      · cases hbytes
  · simp only [hr] at ran; cases ran

/-- The device's answer to an NSM request (lean-x86's `Nsm.Choice.read`). -/
private theorem nsmChoice_cur (P : Nat → Prop) (cur : Option Tid) (capacity : Nat) :
    Action P cur (Nsm.Choice.read capacity) := by
  unfold Nsm.Choice.read; repeat' kcur_step

private theorem nsmIoctl_start (P : Nat → Prop) (cur : Option Tid) (command address : BitVec 64) :
    ∀ {ctx : Context}
      (pk : PrefixData ctx.kernel) (hc : ctx.kernel.current = cur)
      (ok : cur ≠ some pid1 ∨ NsmWriteDisjoint P ctx.kernel address),
      (∀ {next v}, (Nsm.ioctl command address).run ctx = .ok (v, next) →
        next.kernel.current = cur ∧ AvoidRel P ctx.kernel next.kernel ∧
        Space0Layout ctx.kernel next.kernel ∧ SideKept ctx.kernel next.kernel) ∧
      (∀ {sp start count rem}, (Nsm.ioctl command address).run ctx = .error (.input (.grewStack sp start count rem)) →
        ValidGrowthTarget ctx.kernel sp start count) := by
  intro ctx pk hc ok
  have hbrAct {α : Type} {c : Prop} [Decidable c] {yes no : SysM α}
      (hl : c → Action P cur yes) (hr : ¬ c → Action P cur no) :
      Action P cur (if c then yes else no) := by split; exact hl ‹_›; exact hr ‹_›
  have hthrowBind {α β : Type} {e : Stop} (h : ∀ sp s c r, e ≠ .input (.grewStack sp s c r))
      (f : α → SysM β) : Action P cur ((throw e : SysM α) >>= f) := by
    refine ⟨fun _ _ ran => ?_, fun _ _ ran => ?_⟩
    · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad
    · rcases KWalk.run_bind_error ran with h1 | ⟨_, _, bad, _⟩
      · cases h1; exact (h _ _ _ _ rfl).elim
      · cases bad
  have htail (raw : List UInt8)
      (hok : cur ≠ some pid1 ∨
        (raw.length = 32 ∧ (∀ i < 32, ¬ P (address.toNat + i)) ∧
          ∀ i < min Nsm.responseMax (littleEndianAt raw 24 8),
            ¬ P ((BitVec.ofNat 64 (littleEndianAt raw 16 8)).toNat + i))) :
      Action P cur
        (let word := fun (i : Nat) => littleEndianAt raw (i * wordSize) wordSize
         let requestLength := word 1
         if requestLength > Nsm.requestMax then return Errno.EMSGSIZE.result
         else do
           let some request ← readUserBytes (BitVec.ofNat 64 (word 0)) requestLength
             | return Errno.EFAULT.result
           modifyKernel fun k => { k with drivers.nsmRequests := k.drivers.nsmRequests.push request }
           match ← Nsm.Choice.read (word 3) with
           | .failed error _ => return error.result
           | .response response _ =>
             unless response.isEmpty do
               unless ← writeUserBytes (BitVec.ofNat 64 (word 2)) response (checkFullRange := true) do
                 return Errno.EFAULT.result
             let result := raw.take (3 * wordSize) ++ littleEndianBytes response.length wordSize
             return if ← writeUserBytes address result then 0 else Errno.EFAULT.result) := by
    dsimp only
    repeat' first
      | exact Action.stop P cur _ (fun _ _ _ _ h => by cases h)
      | (apply hthrowBind; intro _ _ _ _ h; cases h)
      | with_reducible apply Action.readBytes
      | (apply Action.update; intro _; rfl
         · intro _ _ _; exact AvoidRel.of_same
         · intro _ _ _; exact Space0Layout.of_sameSpace0 rfl
         · intro _; exact SideKept.of_same)
      | (apply Action.write
         rcases hok with hne | ⟨hlen, haddr, hresp⟩
         · exact .inl hne
         · right; intro i hi
           first
             | (change ¬ P ((BitVec.ofNat 64 (littleEndianAt raw 16 8)).toNat + i)
                have fits : _ ≤ min Nsm.responseMax (littleEndianAt raw 24 8) :=
                  ‹_ ≤ min Nsm.responseMax _›
                exact hresp i (by omega))
             | (exact haddr i (by simp only [List.length_append, List.length_take, wordSize,
                  littleEndianBytes, List.length_map, List.length_range] at hi; omega)))
      | with_reducible refine hbrAct (fun _ => ?_) (fun _ => ?_)
      | with_reducible apply nsmChoice_cur
      | kcur_step
  have hrawOk {mid : Context} {raw : List UInt8}
      (r1 : (readUserBytes address Nsm.rawSize).run ctx = .ok (some raw, mid)) :
      mid.kernel = ctx.kernel ∧
      (cur ≠ some pid1 ∨
        (raw.length = 32 ∧ (∀ i < 32, ¬ P (address.toNat + i)) ∧
          ∀ i < min Nsm.responseMax (littleEndianAt raw 24 8),
            ¬ P ((BitVec.ofNat 64 (littleEndianAt raw 16 8)).toNat + i))) := by
    have hsame := Walk.Reads.readBytes address Nsm.rawSize r1
    refine ⟨hsame, ?_⟩
    rcases ok with hne | hdisj
    · exact .inl hne
    · by_cases h1 : cur = some pid1
      · right
        obtain ⟨_, hlen, sp, hsp0, hrawEq⟩ := readUserBytes_raw pk (hc.trans h1) r1
        refine ⟨hlen, fun i hi => (hdisj.1 i hi).2, ?_⟩
        rw [hrawEq]
        exact hdisj.2 sp hsp0
      · exact .inl h1
  unfold Nsm.ioctl
  dsimp only
  split
  · constructor
    · intro _ _ ran; obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad
    · intro _ _ _ _ ran
      rcases KWalk.run_bind_error ran with h1 | ⟨_, _, bad, _⟩
      · cases h1
      · cases bad
  · split
    · exact ⟨fun ran => by cases ran; exact ⟨hc, .refl P _, .refl _, .refl _⟩, fun ran => by cases ran⟩
    · constructor
      · intro next v ran
        obtain ⟨opt, mid, r1, r2⟩ := run_bind_ok ran
        cases opt with
        | none =>
          cases r2
          have hsame := Walk.Reads.readBytes address Nsm.rawSize r1
          rw [hsame]; exact ⟨hc, .refl P _, .refl _, .refl _⟩
        | some raw =>
          obtain ⟨hsame, hok⟩ := hrawOk r1
          have res := (htail raw hok).ok (hsame ▸ pk) (hsame ▸ hc) r2
          rw [hsame] at res
          exact res
      · intro sp start count rem ran
        rcases KWalk.run_bind_error ran with h1 | ⟨opt, mid, r1, r2⟩
        · exact (Action.readBytes P cur address Nsm.rawSize).grew pk hc h1
        · cases opt with
          | none => cases r2
          | some raw =>
            obtain ⟨hsame, hok⟩ := hrawOk r1
            have res := (htail raw hok).grew (hsame ▸ pk) (hsame ▸ hc) r2
            rw [hsame] at res
            exact res

private def IoctlInv (P : Nat → Prop) (cur : Option Tid) (fd : DescriptorNumber) (addr : BitVec 64)
    (k : KernelData) : Prop :=
  Transfers.IoctlSite fd k ∧ (cur ≠ some pid1 ∨ NsmWriteDisjoint P k addr)

private theorem IoctlInv.grow {P : Nat → Prop} {cur : Option Tid} {fd : DescriptorNumber}
    {addr : BitVec 64} {k : KernelData} {id : AddressSpaceId} {start count perm kind}
    (pk : PrefixData k) (h : IoctlInv P cur fd addr k)
    (hgrowAll : AvoidRel (fun _ => True) k (StackGrowth.grow k id start count perm kind)) :
    IoctlInv P cur fd addr (StackGrowth.grow k id start count perm kind) :=
  ⟨h.1.grow id start count perm kind,
   h.2.imp _root_.id fun hd => hd.of_bss pk (hgrowAll.bssAll (fun _ => trivial) pk)⟩

private theorem ioctlBody_start (P : Nat → Prop) (cur : Option Tid) (args : Ioctl.Arguments) :
    AtStart P cur (IoctlInv P cur args.descriptor.toNat args.argument) (Ioctl.execute args) := by
  refine ⟨fun {ctx next out} pk hc hinv ran => ?_, fun {ctx sp start count rem} pk hc hinv ran => ?_⟩
  · unfold Ioctl.execute at ran
    have ran := Transfers.run_get_bind ran; dsimp only at ran
    obtain ⟨table, c1, r1, ran⟩ := run_bind_ok ran
    obtain ⟨rfl, hft⟩ := Transfers.run_getFileTable r1
    obtain ⟨d, c2, r2, ran⟩ := run_bind_ok ran
    have eq2 := Walk.Reads.descriptor _ _ _ r2
    cases d with
    | none => cases ran; rw [eq2]; exact ⟨.refl P _, .refl _, fun _ _ => nofun, fun _ _ => nofun⟩
    | some d =>
      have num := Transfers.run_descriptorContext r2
      have kind := hinv.1 table d.entry d.openFile hft (num ▸ d.descriptorPresent) d.openFilePresent
      dsimp only at ran
      unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at ran
      rcases kind with ⟨node, eq⟩ | ⟨pipe, eq⟩
      · simp only [eq] at ran
        split at ran
        · cases ran; rw [eq2]; exact ⟨.refl P _, .refl _, fun _ _ => nofun, fun _ _ => nofun⟩
        · unfold DriverFile.ioctl at ran
          rw [StateT.run_map] at ran
          cases hnsm : (Nsm.ioctl (BitVec.setWidth 64 args.request) args.argument).run c2 with
          | error _ => rw [hnsm] at ran; cases ran
          | ok pair =>
            rw [hnsm] at ran; cases ran
            have res := (nsmIoctl_start P cur (BitVec.setWidth 64 args.request) args.argument (eq2 ▸ pk) (eq2 ▸ hc) (eq2 ▸ hinv.2)).1 hnsm
            rw [eq2] at res
            exact ⟨res.2.1, res.2.2.2, fun _ _ => nofun, fun _ _ => nofun⟩
      · simp only [eq] at ran
        split at ran <;> cases ran
        rw [eq2]; exact ⟨.refl P _, .refl _, fun _ _ => nofun, fun _ _ => nofun⟩
  · unfold Ioctl.execute at ran
    have ran := run_get_bind_error ran; dsimp only at ran
    rcases KWalk.run_bind_error ran with h1 | ⟨table, c1, r1, ran⟩
    · unfold getFileTable at h1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
      split at h1 <;> cases h1
    · obtain ⟨rfl, hft⟩ := Transfers.run_getFileTable r1
      rcases KWalk.run_bind_error ran with h2 | ⟨d, c2, r2, ran⟩
      · unfold LinuxUser.Syscalls.Files.descriptorContext? at h2
        repeat' first | cases h2 | split at h2
      · have eq2 := Walk.Reads.descriptor _ _ _ r2
        cases d with
        | none => cases ran
        | some d =>
          have num := Transfers.run_descriptorContext r2
          have kind := hinv.1 table d.entry d.openFile hft (num ▸ d.descriptorPresent) d.openFilePresent
          dsimp only at ran
          unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at ran
          rcases kind with ⟨node, eq⟩ | ⟨pipe, eq⟩
          · simp only [eq] at ran
            split at ran
            · cases ran
            · unfold DriverFile.ioctl at ran
              rw [StateT.run_map] at ran
              cases hnsm : (Nsm.ioctl (BitVec.setWidth 64 args.request) args.argument).run c2 with
              | ok _ => rw [hnsm] at ran; cases ran
              | error e =>
                rw [hnsm] at ran; cases ran
                have res := (nsmIoctl_start P cur (BitVec.setWidth 64 args.request) args.argument (eq2 ▸ pk) (eq2 ▸ hc) (eq2 ▸ hinv.2)).2 hnsm
                rw [eq2] at res; exact res
          · simp only [eq] at ran
            split at ran <;> cases ran

theorem ioctl {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (site : Transfers.IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ok : k.current ≠ some pid1 ∨ NsmWriteDisjoint P k raw.arg3)
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := fun raw => growingStacks (Ioctl.execute (Ioctl.Arguments.decode raw))) rfl
    (fun body => growing_with (fun _ _ _ _ _ _ pk' h hgrow => h.grow pk' hgrow)
      (ioctlBody_start P k.current _) pk rfl ⟨site, ok⟩ body) ran

end PrefixTransfers

end ProvableZdr.Gate.Proof
