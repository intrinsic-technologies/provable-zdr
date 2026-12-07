import ProvableZdr.Gate.Proof.Machine.Extra.ChildDup
import ProvableZdr.Gate.Proof.Files.ReleaseTables
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth
import ProvableZdr.Gate.Contracts.Launch.ForkCallOrigin

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The identities attached to a setup row, independent of the child's PC.
These name the very same pipes as the fork, including the status writer. -/
structure SetupChannels (s : KernelState) (t : Tid) (p : AttemptChannels) (j : Nat) : Prop where
  cwd : RootCwd s t
  input : descriptorFile? s t (if j = 0 then 2 else 0) = some (Llama2c.pipeFile p.input 0)
  output : descriptorFile? s t 5 = some (Llama2c.pipeFile p.output 1)
  status : descriptorFile? s t p.statusFd = some (Llama2c.pipeFile p.status 1)
  flag : descriptorCloexec s t p.statusFd = some true

theorem SetupChannels.of_row {s t p j r} (row : SetupRow s t p j) (saved : taskResume? s t = some r) :
    SetupChannels s t p j.val := by
  obtain ⟨_,_,cwd,input,output,status,flag⟩ := row r saved
  exact ⟨cwd,input,output,status,flag⟩

private theorem released_file {s : KernelState} {tid u fd pipe mode closing es}
    (old : descriptorFile? s tid fd = some (Llama2c.pipeFile pipe mode))
    (clean : VM.NoKvm s.external) (sockets : OnlyVsockSockets s.external)
    (released : s.external.releaseOpenFileCheckedE closing = .ok (u,es)) :
    descriptorFile? {s with external := u} tid fd = some (Llama2c.pipeFile pipe mode) := by
  have same := Quiet.releaseChecked sockets released
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at old ⊢
  obtain ⟨t,found,table,tab,e,slot,opened⟩ := old
  exact ⟨t,by simpa only [KernelData.task?,same.tasks] using found,
    table,by simpa only [KernelData.fileTable?,same.tables] using tab,
    e,slot,releaseChecked_pipe clean sockets released tab slot opened rfl⟩

private theorem SetupChannels.release {s : KernelState} {tid p j u closing es}
    (old : SetupChannels s tid p j) (clean : VM.NoKvm s.external) (sockets : OnlyVsockSockets s.external)
    (released : s.external.releaseOpenFileCheckedE closing = .ok (u,es)) :
    SetupChannels {s with external := u} tid p j := by
  have keep := Quiet.releaseChecked sockets released
  have fs : u.fsContexts = s.external.fsContexts := congrArg (fun pair => pair.2.2) (Files.release_checked_tables sockets released)
  obtain ⟨task,ctx,hit,found,root⟩ := old.cwd
  refine ⟨⟨task,ctx,?_,?_,root⟩,released_file old.input clean sockets released,
    released_file old.output clean sockets released,released_file old.status clean sockets released,?_⟩
  · simpa only [KernelData.task?,keep.tasks] using hit
  · simpa only [KernelData.fsContext?,fs] using found
  · simpa only [descriptorCloexec,KernelData.task?,KernelData.fileTable?,keep.tasks,keep.tables] using old.flag

/-- Installing 2→0, 5→1 or 5→2 preserves the named input, output and
status pipes. When slot 2 is replaced, slot 0 retains the input pipe. -/
theorem SetupChannels.replaced {s : KernelState} {tid p j u} (old : SetupChannels s tid p j)
    (more : j < 3) (high : 3 ≤ p.statusFd) (current : s.external.current = some tid)
    (clean : VM.NoKvm s.external) (sockets : OnlyVsockSockets s.external)
    (placed : Installs.Replaced s.external u (dup2Src j) j false) :
    SetupChannels {s with external := u} tid p (j+1) := by
  obtain ⟨tab,task,d,table,caller,src,change⟩ := placed
  have found : s.external.task? tid = some task := by simpa [KernelData.currentTask?,current] using caller
  have atTab : s.external.fileTable? task.fileTable = some tab := by simpa [KernelData.currentFileTable?,caller] using table
  let mid := s.external.modifyFileTable task.fileTable (·.insert j ⟨d.entry.openFileId,false⟩)
  have atMid : mid.fileTable? task.fileTable = some (tab.insert j ⟨d.entry.openFileId,false⟩) := by
    simp [mid,fileTable?_modifyFileTable,atTab]
  have taskAt : mid.task? tid = some task := found
  have openFiles : mid.openFiles = s.external.openFiles := rfl
  have files (fd pipe mode) (before : descriptorFile? s tid (if fd = j then dup2Src j else fd) =
      some (Llama2c.pipeFile pipe mode)) :
      descriptorFile? {s with external := mid} tid fd = some (Llama2c.pipeFile pipe mode) := by
    have atSrc : tab.descriptors.get? (dup2Src j) = some d.entry := src ▸ d.descriptorPresent
    simp only [descriptorFile?,found,taskAt,atTab,atMid,openFiles,Option.bind_eq_bind,Option.bind_some,descriptors_insert] at before ⊢
    by_cases equal : fd = j
    · simpa only [equal,↓reduceIte,atSrc,Option.bind_eq_bind,Option.bind_some] using before
    · simpa only [equal,↓reduceIte] using before
  have statusOther : p.statusFd ≠ j := by omega
  have outOther : (5 : Nat) ≠ j := by omega
  have next : SetupChannels {s with external := mid} tid p (j+1) := by
    refine ⟨old.cwd,?_,files 5 p.output 1 (by simpa only [outOther,↓reduceIte] using old.output),
      files p.statusFd p.status 1 (by simpa only [statusOther,↓reduceIte] using old.status),?_⟩
    · change descriptorFile? {s with external := mid} tid 0 = _
      apply files
      by_cases zero : j = 0
      · simpa [zero,dup2Src] using old.input
      · simpa [zero,Ne.symm zero] using old.input
    · simpa only [descriptorCloexec,taskAt,found,atMid,atTab,Option.bind_eq_bind,Option.bind_some,descriptors_insert,statusOther,
        ↓reduceIte] using old.flag
  rcases change with rfl | ⟨id,es,released⟩
  · exact next
  · exact next.release ⟨clean.files,clean.vms⟩ sockets released

/-- Recover the bounds of the saved status descriptor at any later setup
stage from this incarnation's fork and the pre-fork PID-1 descriptor table. -/
theorem Birth.statusFd_bounds {pre} {f : Edge} {tid p w} (birth : Birth pre f tid p)
    (inv : Invariant installed pre f.before w) (mi : MachineInv f.before)
    (step : Engine.step P f.before f.decision = .next f.after f.events) :
    3 ≤ p.statusFd ∧ p.statusFd < 8 := by
  obtain ⟨_,_,⟨args,seen⟩,_,_,_,_,_,_,_,input,_,status,_⟩ := birth
  rcases fork_observation_origin seen rfl rfl with ⟨answers,choice,call,ref,nr⟩ | ⟨_,_,_,_,_,row,wait,num⟩
  · obtain ⟨s,d,u,es⟩ := f
    cases choice
    have copy := forkCopies_of_reply inv mi ref (BitVec.toNat_inj.mp nr) step seen
    exact Extra.ChildTrack.statusFd_bounds mi ((copy.descriptors p.statusFd).1 ▸ status) ((copy.descriptors 2).1 ▸ input)
  · exact (mi.pid1Ctx.blocked_number row wait num).elim

/-- The saved entry in the fork/dup arm selects the matching table index.
Neither the post-dup wrappers nor an ordinary instruction can supply a
pending syscall numbered 33. -/
theorem pending_dup_stage {s tid p j} (old : Holds rules tid p (.setup j) s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 33) :
    j.val < 3 ∧ ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = dup2Src j.val ∧
    ((Engine.syscallArguments call.entry.context).arg2.setWidth 32).toNat = j.val ∧
    SetupTable s tid j.val ∧ SetupChannels s tid p j.val := by
  let r : Extra.Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have saved : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have pos := old.1.1 r saved
  rcases pos with ⟨impossible,_⟩ | ⟨_,k,lt,_,regs⟩ | ⟨_,later⟩
  · cases impossible
  · obtain ⟨_,_,_,_,_,rdi,rsi,_,_,stage⟩ := regs
    have src := rdi _ rfl
    have dst := rsi _ rfl
    have idx : j.val = k := stage
    have smallSrc : dup2Src k < 2^32 := by unfold dup2Src; split <;> decide
    have smallDst : k < 2^32 := Nat.lt_trans lt (by decide)
    refine ⟨idx ▸ lt,?_,?_,(old.2 r saved).1,SetupChannels.of_row old.2 saved⟩
    · change ((r.ctx.get .rdi).setWidth 32).toNat = dup2Src j.val
      simp only [BitVec.toNat_setWidth,src,idx,Nat.mod_eq_of_lt smallSrc]
    · change ((r.ctx.get .rsi).setWidth 32).toNat = j.val
      simp only [BitVec.toNat_setWidth,dst,idx,Nat.mod_eq_of_lt smallDst]
  · rcases later with ⟨bad,_⟩ | ⟨wrapper,mem,_,_,_,⟨bad,_⟩ | ⟨_,_,number⟩⟩
    · cases bad
    · cases bad
    · have low := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.low32_of_number)
          (n := 33) (by decide) nr
      have other : ∀ w ∈ postWrappers, w.nr ≠ 33 := by decide
      exact (other _ mem (number.symm.trans low)).elim

end ProvableZdr.Gate.Proof.Extra.ChildTrack
