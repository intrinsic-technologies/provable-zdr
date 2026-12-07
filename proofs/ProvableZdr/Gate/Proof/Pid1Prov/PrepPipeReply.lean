import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup
open LinuxUser.Syscalls LinuxUser.Syscalls.Files X86

local macro "prepLemma%" n:ident : term =>
  `(privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall $n)

/-- The handler may copy a partial descriptor pair on failure. In either outcome it
preserves every other user byte and PID 1's task row. -/
private theorem prepPipeHandler {h s w raw answers cpu r} (inv : Invariant installed h s w)
    (call : KernelData.PendingSyscall s.external pid1)
    (buf : raw.arg1.toNat ∈ [0x451080,0x451088,0x451090]) (flags : raw.arg2.setWidth 32 = 0x80000)
    (ran : Syscalls.execute s.external 293 raw answers cpu = .ok r) :
    (∃ v, r.outcome = .returns v) ∧ r.kernel.tasks = s.external.tasks ∧
      ∀ a, (∀ j < 8, a ≠ raw.arg1.toNat+j) → Control.gateByte {s with external := r.kernel} a = Control.gateByte s a := by
  have bounds : 0x408000 ≤ raw.arg1.toNat ∧ raw.arg1.toNat + 8 ≤ 0x554728 ∧
      raw.arg1.toNat + 8 ≤ (raw.arg1.toNat / BackingStore.pageSize + 1) * BackingStore.pageSize :=
    (by decide : ∀ n ∈ [0x451080,0x451088,0x451090], 0x408000 ≤ n ∧ n+8 ≤ 0x554728 ∧
      n+8 ≤ (n / BackingStore.pageSize + 1) * BackingStore.pageSize) _ buf
  let ctx : Context := ⟨s.external,answers,[],none,cpu⟩
  have result (failed) := (prepLemma% ProvableZdr.Gate.Proof.Launch.pipe_create_bss_outcome)
    inv (call := call) raw.arg1 bounds.1 bounds.2.1 bounds.2.2 {ctx with failedGrowths := some failed} rfl rfl
  have which : catalog.lookup 293 = some (Handler.returning fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) := rfl
  obtain ⟨v,last,sid,post,body,out,sweep,eq⟩ := Files.dispatch_return which ran
  rw [flags] at body
  obtain ⟨mid,run,midLast⟩ := ForkHistory.growing_direct
    (fun failed sp st n rem bad => (result failed).1 _ bad sp st n rem rfl) body
  obtain ⟨_,res⟩ := (result []).2 v mid run
  have noKvm : VM.NoKvm mid.kernel := by
    rcases res with ⟨_,_,_,_,_,_,_,files,_,_,kv,_⟩ |
      ⟨_,_,_,_,rd,wr,_,back,read,write,id,_,_,_,_,_,rdFile,wrFile,_,state⟩
    · exact ⟨fun i f hf => inv.endpoint.noKvm.files i f (files ▸ hf),kv ▸ inv.endpoint.noKvm.vms⟩
    · refine ⟨?_,by rw [state]; exact inv.endpoint.noKvm.vms⟩
      intro i f hit obj
      rw [state] at hit
      let k : KernelData := {s.external with backing := back}
      change ((k.installOpenFile call.task.fileTable rd read true).installOpenFile call.task.fileTable wr write true).openFiles.openFiles.get? i = some f at hit
      rw [openFiles_installOpenFile] at hit
      split at hit
      · cases hit; rw [wrFile]; intro h; cases h
      · rw [openFiles_installOpenFile] at hit
        split at hit
        · cases hit; rw [rdFile]; intro h; cases h
        · exact inv.endpoint.noKvm.files i f hit obj
  change Kvm.releaseUnheld sid last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (midLast ▸ noKvm.allKvmReferenced)] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [eq,← midLast]
  have frame {space bytes back} (vm : s.external.space? ⟨0⟩ = some space)
      (size : bytes.length ≤ 8) (write : space.writeBytes s.external.backing raw.arg1.toNat bytes = some back)
      (tasks : mid.kernel.tasks = s.external.tasks) (spaces : mid.kernel.spaces = s.external.spaces)
      (backing : mid.kernel.backing = back) :
      ∀ a, (∀ j < 8, a ≠ raw.arg1.toNat+j) → Control.gateByte {s with external := mid.kernel} a = Control.gateByte s a := by
    intro a away
    have old : s.external.task? pid1 = some call.task := Option.get_mem call.present
    have home := inv.endpoint.refined.machine.images.taskSpace call.task old
    have rb := (prepLemma% ProvableZdr.Gate.Proof.Launch.writeBytes_readByte_away)
      (inv.endpoint.refined.machine.separateBacking space vm) write (fun j hj => away j (by omega))
    simp only [Control.gateByte,KernelData.task?,KernelData.space?,tasks,spaces,backing,
      show s.external.tasks.get? pid1 = some call.task from old,Option.bind_eq_bind,Option.bind_some,home,
      show s.external.spaces.get? ⟨0⟩ = some space from vm,rb]
  refine ⟨⟨v,out⟩,?_⟩
  rcases res with ⟨_,_,_,tasks,_,spaces,_,_,_,_,_,vm,bytes,back,found,size,write,backing⟩ |
    ⟨_,vm,_,_,rd,wr,_,back,_,_,_,found,_,_,_,_,_,_,write,state⟩
  · exact ⟨tasks,frame found size write tasks spaces backing⟩
  · exact ⟨by rw [state]; rfl,frame found (by simp [littleEndianBytes]) write
      (by rw [state]; rfl) (by rw [state]; rfl) (by rw [state]; rfl)⟩

/-- A completed preparation pipe2 preserves the caller's R13 and all user bytes
outside its eight-byte output, including CONFIG and the request's spilled pointer. -/
theorem prepPipeReply_of_table {h s w answers u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 293)
    (buf : (Engine.syscallArguments call.entry.context).arg1.toNat ∈ [0x451080,0x451088,0x451090])
    (flags : (Engine.syscallArguments call.entry.context).arg2.setWidth 32 = 0x80000)
    (step : Engine.step P s (.reply answers) = .next u es) :
    u.regValue .r13 = call.entry.context.get .r13 ∧ ∀ a, (∀ j < 8, a ≠ (Engine.syscallArguments call.entry.context).arg1.toNat+j) →
      Control.gateByte u a = Control.gateByte s a := by
  have allow := inv.endpoint.pid1Process.seccomp call
  simp only [Engine.step,call.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
    pending,Engine.replySyscall,allow] at step
  cases executed : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
  | error err => rw [executed] at step; cases err <;> contradiction
  | ok r =>
    rw [executed] at step
    obtain ⟨⟨v,out⟩,tasks,bytes⟩ := prepPipeHandler inv call buf flags (nr ▸ executed)
    have old : s.external.task? pid1 = some call.task := Option.get_mem call.present
    have found : r.kernel.task? pid1 = some call.task := by simpa only [KernelData.task?,tasks] using old
    obtain ⟨ref,returned⟩ := Contracts.Attempt.complete_returns out (fun t hit => by
      obtain rfl := Option.some.inj (hit.symm.trans found)
      exact ⟨(Cleanup.pid1_signals_quiet inv).not_pending old,
        Launch.noNotify_of_machineInv mi old⟩) step
    have sameTask : ref.task = call.task := Option.some.inj ((Option.get_mem ref.present).symm.trans found)
    have sameEntry : ref.entry = call.entry := Task.Phase.syscall.inj
      ((Cleanup.phase_of_pending ref).symm.trans (sameTask.symm ▸ Cleanup.phase_of_pending call))
    constructor
    · rw [returned]
      change (ref.entry.complete v).get .r13 = _
      rw [sameEntry]
      exact (prepLemma% ProvableZdr.Gate.Proof.Launch.returned_reg_eq) s call.entry v r.kernel .r13 (by decide)
    · exact fun a away => (KernelFrame.handler_completion_gateByte mi call pending executed step a).trans (bytes a away)

end ProvableZdr.Gate.Proof.Pid1Prov
