import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvHandler
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedWrite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.GrowRetry
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.GrowRead
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.GrowFile
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.GrowReadv
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadPair
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TokenizerAllocated

/-! # The copying replies at a reached site

`read`, `readv`, `write` and `writev` copy through user memory. Each copy first runs the model's
access check. A check that reaches the stack growth window reads an answer, and on success both
machines extend the stack and run the call again.

The engine's pointers are not constrained by the rules, so no access fact (`AccessOk`) holds at
every reached site. This file asks for none, on either machine: every check is paired by the
page relation, through every stack growth and restart.

* `write` and `writev` (`writeReplyAtReached`): `writeReplyGrowing`, `Src.GrowRetry`.
* `read` and `readv` of the input pipe: `stdinReplyGrowing`, `Src.GrowRead`.
* `read` and `readv` of the model or the tokenizer (`readReplyAtReached`, `readvReplyAtReached`):
  `fileReadGrowing`, `Src.GrowFile`, and `fileReadvGrowing`, `Src.GrowReadv`. A growth hands out
  pages from the cursor of the backing store, so the file read after it holds the same bytes only
  if its pages lie below that cursor. The relation carries this for the model (`TrackedFile`).
  For the tokenizer it is the named input `TokenizerAllocatedAt` (`Src.TokenizerAllocated`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection

/-! ## `read` -/

/-- The pages of the model and of the tokenizer are allocated on both machines. -/
theorem siteFilesAllocated {run loaded j s jt st e} (tokenizer : TokenizerAllocatedAt run loaded)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) {inode : FileId}
    (which : inode = soloPorts.model ∨ inode = soloPorts.tokenizer) :
    InodeAllocated j.external inode ∧ InodeAllocated s.external inode := by
  rcases which with rfl | rfl
  · exact ⟨site.related.ext.extra.inode.jointAllocated,site.related.ext.extra.inode.soloAllocated⟩
  · exact tokenizer site

/-- The `read` handler at a reached site, with no memory input. A read of the input pipe and a read of the model
or the tokenizer are paired through every copy check and every stack growth. The other cases
return early on both machines. -/
theorem readReplyAtReached {b req weights} {run : ChildRun} {loaded j s jt st e past answers finish events}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (ready : Sub.GenModel.EngineUserReady) (tokenizer : TokenizerAllocatedAt run loaded)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (extra : LiveSiteExtra run loaded j s)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_read)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  have bare := site.toChildSyscallSite
  have prefixSafe := safe _ _ _ _ _ _ _ _ launch.2.1
  let raw := Engine.syscallArguments e.context
  let fd := (raw.arg1.setWidth 32).toNat
  have args := bare.call.args
  rw [nr] at args
  change Llama2c.fdIn raw.arg1 [0,3,4] = true at args
  have supported : fd = 0 ∨ fd = 3 ∨ fd = 4 := by
    simp [Llama2c.fdIn] at args
    rcases args with h | h | h <;> simp [fd,h]
  cases hit : descriptorFile? s run.tid fd with
  | none => exact readMissingReply launch ready site nr hist live hit actual
  | some f =>
    by_cases readable : f.Readable
    case neg => exact readRejectedReply launch ready site nr hist live hit (.badFd readable) actual
    have cut := (extend_solo_prefix hist live []).1
    simp only [Ladder.trace,List.append_nil] at cut
    have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state prefixSafe (past.map Edge.decision)).opened
    rw [cut] at opened
    rcases opened fd f hit with ⟨zero,target⟩ | ⟨stdout,_⟩ | ⟨regular,_⟩
    · cases range : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat with
      | false => exact readEarlyReply launch ready site nr hist live hit target readable (.inl range) actual
      | true =>
        obtain ⟨⟨jl⟩,⟨sl⟩⟩ := readPipeFiles site nr hit target readable
        exact stdinReplyGrowing .scalar launch ready prefixSafe hist live site extra
          ((maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)) jl sl (recordedPipesDistinct extra.origin)
          (fun _ => range) (by nofun) actual
    · rcases stdout with one | two <;> rcases supported with h | h | h <;> simp_all
    · cases range : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat with
      | false =>
        rcases regular with model | tokenizer
        · exact readRejectedReply launch ready site nr hist live hit (.badRange readable model range) actual
        · exact readRejectedReply launch ready site nr hist live hit (.badRange readable tokenizer range) actual
      | true =>
        obtain ⟨inode,target,which⟩ : ∃ inode, f.target = .file inode ∧
            (inode = soloPorts.model ∨ inode = soloPorts.tokenizer) := by
          rcases regular with model | tokenizer
          · exact ⟨_,model,.inl rfl⟩
          · exact ⟨_,tokenizer,.inr rfl⟩
        obtain ⟨bytes,jh,sh⟩ := modelFilesAgreeAt launch safe site hist live inode which
        obtain ⟨jlow,slow⟩ := siteFilesAllocated tokenizer site which
        obtain ⟨⟨jl,jfile⟩,⟨sl,sfile⟩⟩ := readReaders site nr hit target readable
        rw [← jfile] at jh jlow
        rw [← sfile] at sh slow
        by_cases valid : TransferRangeValid jl.desc.openFile.offset raw.arg3.toNat
        · obtain ⟨next,step,same,sem,_⟩ := fileReadGrowing launch ready prefixSafe hist live bare nr jl sl jh sh
            jlow slow range valid actual
          exact ⟨next,step,same,sem⟩
        · exact readOffsetPair launch ready bare nr hist live jl sl jh sh range valid actual

/-! ## `readv` -/

/-- The `readv` handler at a reached site, with no memory input. A `readv` of the input pipe and a `readv` of the
model or the tokenizer are paired through the import of the array, every copy check and every
stack growth. The other cases return early on both machines. -/
theorem readvReplyAtReached {b req weights} {run : ChildRun} {loaded j s jt st e past answers finish events}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (ready : Sub.GenModel.EngineUserReady) (tokenizer : TokenizerAllocatedAt run loaded)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (extra : LiveSiteExtra run loaded j s)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_readv)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  have prefixSafe := safe _ _ _ _ _ _ _ _ launch.2.1
  let raw := Engine.syscallArguments e.context
  let fd := (raw.arg1.setWidth 32).toNat
  have mask : e.context.get .rax &&& 0xffffffff = Readv.number :=
    (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)
  obtain ⟨supported,count⟩ := readvArguments site.toChildSyscallSite nr
  have used : fd ∈ ([0,1,2,3,4] : List Nat) := by
    have subset : ∀ n ∈ ([0,3,4] : List Nat), n ∈ ([0,1,2,3,4] : List Nat) := by decide
    exact subset _ supported
  cases hit : descriptorFile? s run.tid fd with
  | none =>
    exact missingReplyPairOfReturn site
      (eventOfReturn launch ready site.toChildSyscallSite hist live site.solo.current) .readv mask used hit actual
  | some f =>
    by_cases readable : f.Readable
    case neg => exact readvRejectedReply launch ready site nr hist live hit readable actual
    have cut := (extend_solo_prefix hist live []).1
    simp only [Ladder.trace,List.append_nil] at cut
    have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state prefixSafe (past.map Edge.decision)).opened
    rw [cut] at opened
    have small : (raw.arg3.setWidth 32).toNat ≤ fastIovCount := by rw [count]; decide
    rcases opened fd f hit with ⟨zero,target⟩ | ⟨stdout,_⟩ | ⟨regular,_⟩
    · obtain ⟨⟨jl⟩,⟨sl⟩⟩ := readvStdinFiles site nr hit target readable
      exact stdinReplyGrowing .vector launch ready prefixSafe hist live site extra mask jl sl
        (recordedPipesDistinct extra.origin) (by nofun) (fun _ => small) actual
    · have unused : fd ∉ ([0,3,4] : List Nat) := by rcases stdout with h | h <;> rw [h] <;> decide
      exact absurd supported unused
    · obtain ⟨inode,kind,which⟩ : ∃ inode, f.target = .file inode ∧
          (inode = soloPorts.model ∨ inode = soloPorts.tokenizer) := by
        rcases regular with model | tokenizer
        · exact ⟨_,model,.inl rfl⟩
        · exact ⟨_,tokenizer,.inr rfl⟩
      obtain ⟨bytes,jh,sh⟩ := modelFilesAgreeAt launch safe site hist live inode which
      obtain ⟨jlow,slow⟩ := siteFilesAllocated tokenizer site which
      obtain ⟨⟨jl,jfile⟩,⟨sl,sfile⟩⟩ := readvReaders site nr hit kind readable
      rw [← jfile] at jh jlow
      rw [← sfile] at sh slow
      obtain ⟨next,step,same,sem,_⟩ := fileReadvGrowing launch ready prefixSafe hist live
        site.toChildSyscallSite nr jl sl jh sh jlow slow small actual
      exact ⟨next,step,same,sem⟩

/-! ## `write` and `writev` -/

/-- The `write` handler at a reached site, with no memory input. A write that reaches the output pipe is paired
through every copy check and every stack growth (`writeReplyGrowing`). The other cases return
early on both machines. -/
theorem writeReplyAtReached {b req weights} {run : ChildRun} {loaded j s jt st e past answers finish events}
    (call : WriteCall)
    (launch : runqLaunch gateElf b req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = call.number.toNat)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (output : SinkLayoutAgree run j s)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  apply Classical.byContradiction
  intro no
  have number := (privconst% ProvableZdr.Gate.TraceProofs.ChildReplyHandlers ProvableZdr.Gate.FrameProofs.number_mask)
    (m := call.number) rfl nr
  refine no (writeReplyAtSite call launch ready safe site nr hist live output (fun a c => ?_) actual)
  have flags : a.desc.openFile.hasFlag OpenFlags.O_NONBLOCK = c.desc.openFile.hasFlag OpenFlags.O_NONBLOCK := by
    have jtbl := a.selectedTable
    have stbl := c.selectedTable
    simp only [KernelData.currentFileTable?,KernelData.currentTask?,site.joint.current,site.joint.found,
      Option.bind_some] at jtbl
    simp only [KernelData.currentFileTable?,KernelData.currentTask?,site.solo.current,site.solo.found,
      Option.bind_some] at stbl
    have h := (site.files.agree site.joint.found site.solo.found jtbl stbl
      (a.number ▸ a.desc.descriptorPresent) (c.number ▸ c.desc.descriptorPresent)
      a.desc.openFilePresent c.desc.openFilePresent).2
    simp only [OpenFile.hasFlag,h]
  cases call with
  | scalar =>
    change AddressSpace.isUserRange _ _ = true → PipePass.Readable j.external _ ∧ PipePass.Readable s.external _
    intro range
    exact (no (writeReplyGrowing .scalar launch ready safe hist live site.toChildSyscallSite number a c output
      flags (fun _ => range) (by nofun) actual)).elim
  | vector =>
    have args := site.call.args
    rw [nr] at args
    have few : (Engine.syscallArguments e.context).arg3.toNat ≤ 2 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp args).2
    have small : ((Engine.syscallArguments e.context).arg3.setWidth 32).toNat ≤ fastIovCount := by
      rw [BitVec.toNat_setWidth]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans few (by decide))
    exact (no (writeReplyGrowing .vector launch ready safe hist live site.toChildSyscallSite number a c output
      flags (by nofun) (fun _ => small) actual)).elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
