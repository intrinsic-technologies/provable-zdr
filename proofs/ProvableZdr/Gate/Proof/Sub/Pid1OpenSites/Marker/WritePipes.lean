import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
import ProvableZdr.Gate.Proof.Machine.ProcessHandlers
import ProvableZdr.Gate.Proof.Machine.ChildTransfers
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Files.WriteActions

/-! # The input write keeps every other pipe

The reply to the preparation's input `write(fd0, 0x447bb0, count)` (`PendingPipeWrite id0 fd0`)
changes no pipe but `id0`: the call runs `Pipe.write` on `id0` (the reduction is a copy of the
private `pipe_write_bss_outcome`'s `hexecEq`), whose only pipe edit is `setPipe id0`, and the
reply chain around it is a copy of the start of `Launch.pipe_write_reply_step`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge LinuxUser.Syscalls
open LinuxUser.Syscalls.Files CallSetup

/-- The pipes other than `id0` are those of `origin`. -/
def Others (origin : KernelData) (id0 : PipeId) (k : KernelData) : Prop :=
  ∀ other, other ≠ id0 → k.pipes.get? other = origin.pipes.get? other

abbrev OKeeps (origin : KernelData) (id0 : PipeId) {α : Type} (op : SysM α) :=
  ProvableZdr.Gate.Proof.Files.WriteActions.KernelKeeps (Others origin id0) op

section
variable {origin : KernelData} {id0 : PipeId}

theorem okeeps_loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, OKeeps origin id0 (f x a)) : OKeeps origin id0 (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ProvableZdr.Gate.Proof.Files.WriteActions.KernelKeeps.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply ProvableZdr.Gate.Proof.Files.WriteActions.KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact ProvableZdr.Gate.Proof.Files.WriteActions.KernelKeeps.ret _ | exact ih _

local macro "others_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Procs.action_read Walk.Reads.getState
  | with_reducible exact Procs.action_read Walk.Reads.task
  | with_reducible exact Procs.action_read Walk.Reads.answer
  | with_reducible apply ProvableZdr.Gate.Proof.Files.WriteActions.KernelKeeps.ret
  | with_reducible apply ProvableZdr.Gate.Proof.Files.WriteActions.KernelKeeps.stop
  | with_reducible apply ProvableZdr.Gate.Proof.Files.WriteActions.KernelKeeps.branch
  | with_reducible refine ProvableZdr.Gate.Proof.Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine okeeps_loop _ _ _ (fun _ _ => ?_)
  | split)

theorem setPipe_others (p : LinuxUser.Pipe) : OKeeps origin id0
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id0 p) := by
  rintro _ _ _ h ⟨⟩ other ne
  have hcmp : compare id0 other ≠ .eq := fun eq => ne (Nat.compare_eq_eq.mp eq).symm
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, hcmp, ↓reduceIte]
  simpa only [Std.TreeMap.get?_eq_getElem?] using h other ne

theorem notifyReaders_others (id : PipeId) : OKeeps origin id0
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩; exact h

theorem notifyWriters_others (id : PipeId) : OKeeps origin id0
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩; exact h

theorem notifyAfter_others (id : PipeId) (first : Bool) : OKeeps origin id0
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first
    | with_reducible apply notifyReaders_others
    | with_reducible apply notifyWriters_others
    | others_step

theorem readBuffers_others (bs : List UserBuffer) (n : Nat) (fault : Option Nat) :
    OKeeps origin id0 (LinuxUser.Syscalls.Files.readBuffers bs n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first
    | with_reducible apply Procs.action_read (Walk.Reads.access ..)
    | with_reducible exact Procs.action_read Walk.Reads.space
    | others_step

theorem block_others (w : Wait) : OKeeps origin id0 (block w) := by
  intro ctx next value h ran other ne
  obtain ⟨_, _, _, _, _, _, _, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact h other ne

theorem discardAnswer_others : OKeeps origin id0 (discard readAnswer) := by
  rintro ⟨k, ans, events, failed, cpu⟩ _ _ h ran
  cases ans <;> cases ran; exact h

theorem pipeOf_reads (id : PipeId) : Walk.Reads
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

/-- lean-x86: a write pass reads its copy outcome (`WriteChoice.read`) from the answers. -/
theorem writeChoice_others (chunks : Nat) : OKeeps origin id0 (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read peekAnswers
  repeat' first
    | with_reducible exact discardAnswer_others
    | others_step

theorem run_get_bind' {α : Type} {f : Context → SysM α} {ctx last : Context} {v : α}
    (ran : ((get : SysM Context) >>= f).run ctx = .ok (v, last)) : (f ctx).run ctx = .ok (v, last) := by
  simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
/-- A write pass on `id0`, which has a reader, changes no other pipe. -/
theorem writePass_others (file : OpenFileId) (opened : OpenFile) (bs : List UserBuffer) (n written : Nat)
    (first : Bool) {c last : Context} {out : Outcome}
    (h : Others origin id0 c.kernel) (reader : c.kernel.pipeHasReader id0 = true)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id0 bs n written first).run c = .ok (out, last)) : Others origin id0 last.kernel := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass)) at $(Lean.mkIdent `ran):ident))
  obtain ⟨pipe, mid, got, rest⟩ := run_bind_ok ran
  have same : mid.kernel = c.kernel := pipeOf_reads id0 got
  have tail := run_get_bind' rest
  change (ite ((!mid.kernel.pipeHasReader id0) = true) _ _ : SysM Outcome).run mid = .ok (out, last) at tail
  have present : ¬ (!mid.kernel.pipeHasReader id0) = true := by rw [same, reader]; decide
  rw [ite_eq_right present] at tail
  have base : Others origin id0 mid.kernel := same ▸ h
  have keep : ∀ {α} {op : SysM α} {v}, OKeeps origin id0 op → op.run mid = .ok (v, last) →
      Others origin id0 last.kernel := fun kept acted => kept base acted
  apply keep _ tail
  repeat' first
    | with_reducible apply readBuffers_others
    | with_reducible apply writeChoice_others
    | with_reducible apply setPipe_others
    | with_reducible apply notifyAfter_others
    | with_reducible apply notifyReaders_others
    | with_reducible apply block_others
    | with_reducible exact discardAnswer_others
    | others_step

/-- A pipe write on `id0`, which has a reader, changes no other pipe. -/
theorem write_others (file : OpenFileId) (opened : OpenFile) (buf count : BitVec 64)
    {c last : Context} {out : Outcome}
    (h : Others origin id0 c.kernel) (reader : c.kernel.pipeHasReader id0 = true)
    (ran : (Pipe.write file opened id0 buf count).run c = .ok (out, last)) : Others origin id0 last.kernel := by
  unfold Pipe.write at ran
  dsimp +zetaHave only at ran
  split at ran
  · cases ran; exact h
  · exact writePass_others _ _ _ _ _ _ h reader ran

end

/-- Copy of the reduction `hexecEq` in the private `pipe_write_bss_outcome`: the input write
runs `Pipe.write` on `id0`. -/
theorem write_exec_eq {h s w} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1} {id0 : PipeId} {fd0 : Nat} {count : BitVec 64}
    (hc : 1 ≤ count.toNat ∧ count.toNat ≤ 0x3fe) (p0 : ProvableZdr.Gate.Proof.Launch.Pipe0Slot s id0 fd0)
    (ctx : Context) (hk : ctx.kernel = s.external) :
    ∃ file wrFile, (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩).run ctx =
      (Pipe.write file wrFile id0 0x447bb0 count).run ctx := by
  have hlo : 0x408000 ≤ 0x447bb0 := by decide
  have hhi : 0x447bb0 + count.toNat ≤ 0x554728 := by omega
  have hsp : 0x447bb0 + count.toNat ≤ (0x447bb0 / BackingStore.pageSize + 1) * BackingStore.pageSize := by
    unfold BackingStore.pageSize; omega
  obtain ⟨space, mp, bp, vm, page, back, wPerm, rPerm, alloc, kind, accR, _, noPastR, _⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.bss_page_props)
      inv 0x447bb0 count.toNat hlo hhi (by omega) hsp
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
  refine ⟨entry.openFileId, wrFile, ?_⟩
  cases ctx with | mk k ans ev fg cpu =>
  dsimp only at hk; subst hk
  unfold Files.Write.execute
  have hdc : (descriptorContext? s.external table fd0).run ⟨s.external, ans, ev, fg, cpu⟩ =
      .ok (some ⟨fd0, entry, wrFile, entAt, ofAt⟩, ⟨s.external, ans, ev, fg, cpu⟩) := by
    simpa [Pure.pure, Except.pure] using
      VM.descriptorContext_run s.external table fd0 entry wrFile ⟨s.external, ans, ev, fg, cpu⟩ entAt ofAt
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, getFileTable, getAddressSpace,
    pure_bind, (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.except_bind_ok),
    curTbl, curSp, hfdNat, hdc, Files.checkWrite, hwrSome,
    Files.transferSupport, wrTarget, OpenTarget.properties,
    show (0x447bb0 : BitVec 64).toNat = 0x447bb0 by decide, huserRange, ↓reduceDIte,
    Files.FileOperations.write]
  split <;> try (rw [wrTarget] at *; contradiction)
  rename_i id ht
  rw [wrTarget] at ht; cases ht; rfl

/-- The reply to the input write changes no pipe but `id0`. The reply chain is a copy of the
start of `Launch.pipe_write_reply_step`. -/
theorem write_reply_others {h s w u es answers id0 fd0 count}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (pend : ProvableZdr.Gate.Proof.Launch.PendingPipeWrite id0 fd0 count s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Others s.external id0 u.external := by
  obtain ⟨c, hpend, hnr, ha1, ha2, ha3, _, _, _, _, _, _⟩ := pend.call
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
    have hbody := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
      ProvableZdr.Gate.Proof.Launch.pipe_write_bss_outcome) inv (call := c) pend.countPos pend.pipe0
      {ctx0 with failedGrowths := some []} rfl rfl
    have hgs := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
      ProvableZdr.Gate.Proof.Launch.growingStacks_single_prep)
      (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩) ctx0 hbody.1
    cases hrun : (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩).run
        {ctx0 with failedGrowths := some []} with
    | error e =>
      exact ((privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
        ProvableZdr.Gate.Proof.Launch.runOutcome_err) ((privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
        ProvableZdr.Gate.Proof.Launch.withDriverRelease_err) (hgs.1 e hrun)) hexec).elim
    | ok pair =>
      obtain ⟨out, mid⟩ := pair
      have hgok := hgs.2 out mid hrun
      obtain ⟨hev, hcur, htasks, _, _, _, _, _, hno, _, v, rfl, _⟩ := hbody.2 out mid hrun
      have oldTask : s.external.task? pid1 = some c.task := Option.get_mem c.present
      have hcurMid : mid.kernel.current = some pid1 := hcur.trans c.selected
      have htaskMid : mid.kernel.task? pid1 = some c.task := by
        simpa only [KernelData.task?, htasks] using oldTask
      have hrun2 : (Syscalls.withDriverReleaseOnReturn
          (growingStacks (Files.Write.execute ⟨BitVec.ofNat 32 fd0, 0x447bb0, count⟩))).run ctx0 =
          .ok (.returns v, {mid with failedGrowths := none}) :=
        (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
          ProvableZdr.Gate.Proof.Launch.withDriverRelease_noop_returns) hgok hno.allKvmReferenced
          ⟨c.task, by simp [KernelData.currentTask?, hcurMid, htaskMid]⟩
      have hrEq : r = ⟨.returns v, mid.kernel, mid.events⟩ :=
        (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
          ProvableZdr.Gate.Proof.Launch.runOutcome_returns) (mid := {mid with failedGrowths := none}) hrun2 hexec
      subst r
      dsimp only at step'
      rw [hev] at step'
      obtain ⟨uEq, rfl⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
        ProvableZdr.Gate.Proof.Launch.completeSyscall_return_prep) inv mi hcurMid htaskMid step'
      have uExt : u.external = mid.kernel.setTask pid1 {c.task with phase := .user} := by rw [uEq]; rfl
      obtain ⟨file, wrFile, eq⟩ := write_exec_eq inv (call := c) pend.countPos pend.pipe0
        {ctx0 with failedGrowths := some []} rfl
      rw [eq] at hrun
      have kept := write_others (origin := s.external) file wrFile 0x447bb0 count
        (c := {ctx0 with failedGrowths := some []}) (fun _ _ => rfl) pend.pipe0.pipeHasReader hrun
      intro other ne
      rw [uExt]
      exact kept other ne

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
