import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.LinuxLemmas.PipeRead
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Contracts.Cleanup.ReleaseTurn
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Contracts.Coverage.KernelWalk
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Sink.ResumeEdge
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Contracts.Wire.ReadReply
import ProvableZdr.Gate.Contracts.Wire.ReadWaitChildFrame
import ProvableZdr.Gate.Contracts.Wire.WrapperReturn
import ProvableZdr.Gate.Contracts.Wire.WritePendingDelay
import ProvableZdr.Gate.Contracts.Wire.WriteReplySelection
import ProvableZdr.Gate.Proof.FaithfulPrefix
import ProvableZdr.Gate.Proof.Machine.BlockedSend
import ProvableZdr.Gate.Proof.Machine.EngineOccupied
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.Extra.BlockPause
import ProvableZdr.Gate.Proof.Machine.Extra.BlockedOperands
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecStdio
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPrefix
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRunProgress
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackTrap
import ProvableZdr.Gate.Proof.Machine.Extra.ExitNotify
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReply
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadFinish
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteStop
import ProvableZdr.Gate.Proof.Machine.Extra.ReceiveStop
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Machine.Extra.ResumeSafe
import ProvableZdr.Gate.Proof.Machine.Extra.ScheduleSafe
import ProvableZdr.Gate.Proof.Machine.Extra.SendStop
import ProvableZdr.Gate.Proof.Machine.Extra.StartupReplies
import ProvableZdr.Gate.Proof.Machine.Fields.ChildCallSteps
import ProvableZdr.Gate.Proof.Machine.Fields.ChildFds
import ProvableZdr.Gate.Proof.Machine.Fields.DefaultActions
import ProvableZdr.Gate.Proof.Machine.Fields.EngineSockets
import ProvableZdr.Gate.Proof.Machine.Fields.Fds.Steps
import ProvableZdr.Gate.Proof.Machine.Fields.File7.Steps
import ProvableZdr.Gate.Proof.Machine.Fields.IoctlPending
import ProvableZdr.Gate.Proof.Machine.Fields.Masks
import ProvableZdr.Gate.Proof.Machine.Fields.PeerPages
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1Ctx
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1Stack
import ProvableZdr.Gate.Proof.Machine.Fields.Procs
import ProvableZdr.Gate.Proof.Machine.Fields.Seccomp
import ProvableZdr.Gate.Proof.Machine.Fields.Sockets
import ProvableZdr.Gate.Proof.Machine.Fields.Timers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkDescriptors
import ProvableZdr.Gate.Proof.Machine.ModelFiles
import ProvableZdr.Gate.Proof.Machine.Pid1Calls
import ProvableZdr.Gate.Proof.Machine.Quiet.RestAttempt
import ProvableZdr.Gate.Proof.Machine.Quiet.RestKill
import ProvableZdr.Gate.Proof.Machine.Quiet.RestLifetime
import ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
import ProvableZdr.Gate.Proof.Machine.Quiet.RestNetwork
import ProvableZdr.Gate.Proof.Machine.Quiet.RestOverflow
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Clock
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Pipes
import ProvableZdr.Gate.Proof.Machine.Quiet.RestWire
import ProvableZdr.Gate.Proof.Machine.Quiet.RunSafe
import ProvableZdr.Gate.Proof.Machine.Quiet.UnixStreamWait
import ProvableZdr.Gate.Proof.Machine.QuietCount
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.TransferCoverage
import ProvableZdr.Gate.Proof.Pid1Prov.CleanupReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.ForkIssue
import ProvableZdr.Gate.Proof.Pid1Prov.IncomingChild
import ProvableZdr.Gate.Proof.Pid1Prov.KillReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.MemsetReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransferSource
import ProvableZdr.Gate.Proof.Pid1Prov.ReadReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector
import ProvableZdr.Gate.Proof.QuietCore
import ProvableZdr.Gate.Proof.ReadOutcome
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull
import ProvableZdr.Gate.Proof.Sub.ChildEngineCalls.FileReply
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsRetry
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationAt
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationClosed
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.OtherFileRows
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOtherPermitted
import ProvableZdr.Gate.Proof.Sub.ChildSetup.Step
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplyHistory
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntrySource
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeCopy
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WrapperStorage
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignals
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunHistory
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.ReadParts.BlockedSession
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadEntryFacts
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameAt
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameLayout
import ProvableZdr.Gate.Proof.WriteHistory
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Ext
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeRaw` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Contracts
set_option quotPrecheck false in
local notation "ReadPass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
set_option quotPrecheck false in
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
/-- The exact user copy and queue update for a nonempty scalar pipe pass. -/
def NonemptyCopy (k u : KernelData) (id : PipeId) (q : LinuxUser.Pipe)
    (addr len : Nat) (out : Syscalls.Outcome) : Prop :=
  let bytes := q.buffers.flatMap Pipe.Buffer.bytes
  ∃ copied used mid, copied ≤ len ∧ copied ≤ bytes.length ∧ used ≤ copied ∧
    ((copied = 0 ∧ mid = k) ∨ k.copyToUser addr (bytes.take copied) = some mid) ∧
    u.tasks = mid.tasks ∧ u.spaces = mid.spaces ∧ u.backing = mid.backing ∧
    u.pipe? id = some (q.consume used) ∧
    (q.consume used).buffers.flatMap Pipe.Buffer.bytes = bytes.drop used ∧
    out = .returns (if used = 0 then Errno.EFAULT.result else BitVec.ofNat 64 used)

private theorem pure_bind_ok {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- Both the first pass and a resumed pass copy the leading bytes, including an
unreported partial buffer. Waking readers or writers only changes poll bookkeeping. -/
theorem nonemptyCopy_pass {ctx final : Context} {out : Syscalls.Outcome} {id : PipeId}
    {q : LinuxUser.Pipe} (found : ctx.kernel.pipe? id = some q)
    (nonempty : q.isEmpty = false) (file : OpenFileId) (opened : OpenFile)
    (addr len : Nat) (first : Bool) (range : addr + len ≤ AddressSpace.userAddressLimit)
    (ran : (ReadPass file opened id [⟨addr,len⟩] len first).run ctx = .ok (out, final)) :
    NonemptyCopy ctx.kernel final.kernel id q addr len out := by
  rw [LinuxLemmas.PipeRead.readPass_eq] at ran
  change (PipeOf id >>= _).run ctx = _ at ran
  rw [StateT.run_bind, (privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_found) ctx found, pure_bind_ok] at ran
  simp only [nonempty, Bool.false_eq_true, ite_false, StateT.run_bind] at ran
  cases sc : (Contracts.Sink.scatterRead [⟨addr,len⟩] (q.peek len)).run ctx with
  | error err => rw [sc] at ran; contradiction
  | ok pair =>
    obtain ⟨copied, after⟩ := pair
    rw [sc, pure_bind_ok] at ran
    let bytes := q.buffers.flatMap Pipe.Buffer.bytes
    let used := q.consumedLength len copied
    let newPipe := q.consume used
    let saved := {after with kernel.pipes := after.kernel.pipes.insert id newPipe}
    have fits : (q.peek len).length ≤ len := by simp [Pipe.peek, Nat.min_le_left]
    have measured : copied ≤ (q.peek len).length ∧
        ((copied = 0 ∧ after.kernel = ctx.kernel) ∨
          ctx.kernel.copyToUser addr (bytes.take copied) = some after.kernel) := by
      rcases HandlerWalks.scalar_copy_count fits range sc with ⟨_,zero,same⟩ | ⟨bound,copy⟩
      · exact ⟨zero ▸ Nat.zero_le _, Or.inl ⟨zero,same⟩⟩
      · have small : copied ≤ len := Nat.le_trans bound fits
        exact ⟨bound, Or.inr (by simpa [Pipe.peek, List.take_take, Nat.min_eq_left small, bytes] using copy)⟩
    have leBytes : copied ≤ bytes.length :=
      Nat.le_trans measured.1 (by simp [Pipe.peek,bytes,Nat.min_le_right])
    have leUsed : used ≤ copied := Nat.le_trans (Sink.consumedLength_bounds q len copied) (Nat.min_le_right _ _)
    change ((if q.isFull && decide (newPipe.buffers.length < q.buffers.length)
      then _ else _ : SysM Syscalls.Outcome).run saved) = _ at ran
    split at ran
    all_goals
      change ((if !first && !newPipe.isEmpty then _ else _ : SysM Syscalls.Outcome).run _) = _ at ran
      split at ran
      all_goals
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
        refine ⟨copied, used, after.kernel, Nat.le_trans measured.1 fits, leBytes, leUsed,
          measured.2, rfl, rfl, rfl, ?_, Sink.consume_bytes q used, ?_⟩
        · change (after.kernel.pipes.insert id newPipe).get? id = some newPipe
          simp
        · simp only [beq_iff_eq, used]

/-- A nonempty first pass cannot take the empty-pipe early return. -/
theorem nonemptyCopy_issue {ctx final : Context} {out : Syscalls.Outcome} {id : PipeId}
    {q : LinuxUser.Pipe} (found : ctx.kernel.pipe? id = some q)
    (nonempty : q.isEmpty = false) (file : OpenFileId) (opened : OpenFile)
    (addr count : BitVec 64) (positive : min count.toNat maxRwCount ≠ 0)
    (range : addr.toNat + min count.toNat maxRwCount ≤ AddressSpace.userAddressLimit)
    (ran : (Syscalls.Pipe.read file opened id addr count).run ctx = .ok (out,final)) :
    NonemptyCopy ctx.kernel final.kernel id q addr.toNat (min count.toNat maxRwCount) out := by
  let len := min count.toNat maxRwCount
  change (if len == 0 then pure (Syscalls.Outcome.returns 0) else (PipeOf id >>= _)).run ctx = _ at ran
  simp only [beq_iff_eq, show len ≠ 0 from positive, ite_false, StateT.run_bind,
    Extra.KernelStop.pipe_lookup_run found, pure_bind_ok, StateT.run_get, pure_bind,
    nonempty, Bool.false_and, Bool.false_eq_true] at ran
  exact nonemptyCopy_pass found nonempty file opened addr.toNat len true range ran

/-- Blocked scalar reads use the retained open file and the same queue/copy law. -/
theorem nonemptyCopy_retry {ctx final : Context} {out : Syscalls.Outcome} {file opened id}
    (atFile : ctx.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    {q : LinuxUser.Pipe} (found : ctx.kernel.pipe? id = some q) (nonempty : q.isEmpty = false)
    (addr len : Nat) (range : addr + len ≤ AddressSpace.userAddressLimit)
    (ran : (Syscalls.Pipe.resumeRead file [⟨addr,len⟩] len).run ctx = .ok (out,final)) :
    NonemptyCopy ctx.kernel final.kernel id q addr len out := by
  unfold Syscalls.Pipe.resumeRead at ran
  rw [StateT.run_bind, Extra.KernelStop.held_pipe_run atFile target, pure_bind_ok] at ran
  exact nonemptyCopy_pass found nonempty file opened addr len false range ran

/-- Both issue and retry use PID 1's measured mapping; their active task entries may differ.
All copied bytes can span pages, and every address beyond the copy keeps its observed byte. -/
theorem bssCopy_bytes {h s w} (inv : InvSrc h s w)
    {k mid : KernelData} (ready : Receive.BssSpaceReady k) (spaces : k.spaces = s.external.spaces)
    {addr : Nat} {bytes : List UInt8} (inside : ∀ j < bytes.length, Pid1BssAddress (addr+j))
    (copy : k.copyToUser addr bytes = some mid) :
    (∀ j (hj : j < bytes.length), gateByteData mid (addr+j) = some bytes[j]) ∧
    (∀ a, addr + bytes.length ≤ a → gateByteData mid a = gateByteData k a) := by
  obtain ⟨t,found,home⟩ := ready.task
  obtain ⟨sp,atSpace,pages,_⟩ := ready.space
  have live : k.currentTask? = some t := by simp [KernelData.currentTask?, ready.cur, found]
  have active : k.currentSpace? = some sp := by simp [KernelData.currentSpace?,live,home,atSpace]
  have direct := (privconst% ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel ProvableZdr.Gate.Proof.ReadParts.bss_copyFilePages_id) ready inside
  unfold KernelData.copyToUser at copy
  simp only [live, Option.bind_eq_bind, Option.bind_some, home, direct, active, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at copy
  obtain ⟨written,stored,rfl⟩ := copy
  have measured : s.external.space? ⟨0⟩ = some sp := by simpa only [KernelData.space?,spaces] using atSpace
  have sep := inv.endpoint.refined.machine.separateBacking sp measured
  have located (j : Nat) (lt : j < bytes.length) :
      ∃ page offset, LinuxUserProofs.Memory.location sp (addr+j) = some (page,offset) ∧ page < k.backing.nextPage := by
    obtain ⟨m,bp,row,back,_,_,alloc⟩ := pages _ (inside j lt)
    exact ⟨bp, (addr+j)%BackingStore.pageSize, by simp [LinuxUserProofs.Memory.location,AddressSpace.resolve,row,back], alloc⟩
  have homeRead (a : Nat) (range : Pid1BssAddress a) :
      ∃ mp bp, sp.mappingAt? a = some mp ∧ mp.backing = some bp ∧ mp.permissions.allows .read = true := by
    let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
    have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    obtain ⟨sp0,mp,bp,actual,row,back,perms,_,_⟩ := inv.endpoint.refined.machine.images.segment member range.2
    cases Option.some.inj (actual.symm.trans measured)
    rw [show bss.vaddr + (a - 0x408000) = a from Nat.add_sub_of_le range.1] at row
    exact ⟨mp,bp,row,back,by rw [perms]; decide⟩
  have afterTask : ({k with backing := written} : KernelData).task? pid1 = some t := found
  have afterSpace : ({k with backing := written} : KernelData).space? ⟨0⟩ = some sp := atSpace
  constructor
  · intro j hj
    have byte := LinuxUserProofs.VM.byte_writeBytes_self stored located
      (fun a _ b _ ne cell fa fb => ne (by have eq := sep (addr+a) (addr+b) cell fa fb; omega)) j hj
    obtain ⟨mp,bp,row,back,ok⟩ := homeRead (addr+j) (inside j hj)
    have resolved : sp.resolve (addr+j) = some (mp,bp,(addr+j)%BackingStore.pageSize) := by
      simp [AddressSpace.resolve,row,back]
    have user : AddressSpace.isUserAddress (addr+j) = true :=
      decide_eq_true (show addr+j < 2^47 - 4096 by have range := inside j hj; unfold Pid1BssAddress at range; omega)
    simp only [gateByteData,afterTask,Option.bind_eq_bind,Option.bind_some,home,afterSpace,user,ite_true,
      AddressSpace.readByte?,resolved,ok]
    simpa [LinuxUserProofs.Memory.byte,LinuxUserProofs.Memory.location,resolved] using byte
  · intro a bound
    have away := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.writeBytes_readByte_away)
      sep stored (x := a) (fun j hj => by omega)
    simp only [gateByteData,afterTask,found,Option.bind_eq_bind,Option.bind_some,home,atSpace,afterSpace]
    split <;> first | exact away | rfl

/-- The nonempty branch of the two pipe-read facts for the BSS buffers of the measured scalar reads.
A fault may have written more bytes than the handler consumed. -/
theorem NonemptyCopy.observed {h s w} (inv : InvSrc h s w)
    {k u : KernelData} (ready : Receive.BssSpaceReady k) (spaces : k.spaces = s.external.spaces)
    {id q addr len out} (inside : ∀ j < len, Pid1BssAddress (addr+j))
    (copy : NonemptyCopy k u id q addr len out) :
    let bytes := q.buffers.flatMap Pipe.Buffer.bytes
    ∃ copied used, copied ≤ len ∧ copied ≤ bytes.length ∧ used ≤ copied ∧
      (∀ j, j < copied → gateByteData u (addr+j) = bytes[j]?) ∧
      (∀ a, addr+copied ≤ a → gateByteData u a = gateByteData k a) ∧
      u.pipe? id = some (q.consume used) ∧
      (q.consume used).buffers.flatMap Pipe.Buffer.bytes = bytes.drop used ∧
      out = .returns (if used = 0 then Errno.EFAULT.result else BitVec.ofNat 64 used) := by
  intro bytes
  obtain ⟨copied,used,mid,cap,bound,usedCap,effect,tasks,sp,b,pipe,suffix,val⟩ := copy
  change copied ≤ bytes.length at bound
  have frame (a : Nat) : gateByteData u a = gateByteData mid a := by
    simp only [gateByteData,KernelData.task?,KernelData.space?,tasks,sp,b]
  refine ⟨copied,used,cap,bound,usedCap,?_,?_,pipe,suffix,val⟩
  · intro j hj
    rw [frame]
    rcases effect with ⟨rfl,_⟩ | write
    · omega
    · have size : (bytes.take copied).length = copied := by simp [Nat.min_eq_left bound]
      have within : ∀ j < (bytes.take copied).length, Pid1BssAddress (addr+j) := fun j hj =>
        inside j (by omega)
      have atByte := (bssCopy_bytes inv ready spaces within write).1 j (by omega)
      rw [atByte, List.getElem?_eq_getElem (by omega)]
      simp
  · intro a ge
    rw [frame]
    rcases effect with ⟨_,rfl⟩ | write
    · rfl
    · have size : (bytes.take copied).length = copied := by simp [Nat.min_eq_left bound]
      have within : ∀ j < (bytes.take copied).length, Pid1BssAddress (addr+j) := fun j hj =>
        inside j (by omega)
      exact (bssCopy_bytes inv ready spaces within write).2 a (by omega)

/-- A nonempty pipe pass returns either EFAULT with zero consumed bytes or the positive
count of bytes consumed. In particular it cannot report EOF. -/
theorem nonemptyCopy_result {used len : Nat} (small : len < 2^63) (bound : used ≤ len) :
    let v := if used = 0 then Errno.EFAULT.result else BitVec.ofNat 64 used
    (0 ≤ v.toInt → v.toInt.toNat = used) ∧ (v.toInt < 0 → used = 0) ∧ v.toInt ≠ 0 := by
  dsimp only
  by_cases zero : used = 0
  · rw [ite_eq_left zero]
    have fault : Errno.EFAULT.result.toInt = -14 := by decide
    rw [fault]
    omega
  · rw [ite_eq_right zero]
    have nat : (BitVec.ofNat 64 used).toNat = used := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [nat]; omega),nat]
    omega

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
