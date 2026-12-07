import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvFileReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvFileSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ModelFileJoint
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvStdin
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.LiveSiteExtra
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadHandler

/-! # The engine's `readv`

The engine's `readv` names descriptor 0, 3 or 4 with two iovecs (`Llama2c.argsOk`). By the
live prefix's `Safe.opened`, descriptor 0 is the input pipe, and 3 and 4 are the model or the
tokenizer. The handler splits as follows.

- A missing descriptor fails alike on both machines (`missingReplyPairOfReturn`), and so does an
  unreadable one (`readvRejectedReply`, `checkReadVector`'s `EBADF`).
- At the model or tokenizer, the joint call accepts, so both machines parse the same iovec
  result (`readv_imports_of_accept`). An empty or failed array returns early
  (`earlyReadvPair`). An imported array whose transfer range overflows returns `EINVAL` alike
  (`rangeInvalidPair`). Otherwise it reaches the regular-file scatter (`readvFileReply`) over the
  sites `readvFileInputs` builds from the shared file fact (`modelFilesAgreeAt`) and the
  destination memory `fileMemory`.
- At the input pipe (`readvStdinReply`), a failed or empty import, an empty request and a drained
  pipe reply alike and unchanged. The copy out of a nonempty pipe replays its scatter
  (`readvDataReply`) from the named memory input `stdinMemory`.

The named inputs are collected in `ReadvInputsAt`, as `ReadInputsAt` does for `read`. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection

private theorem acceptBind {α β : Type} (x : α) (g : α → Except Stop β) :
    (Except.ok x >>= g) = g x := rfl

/-- `readv` on a resolved descriptor that is not readable returns `EBADF` (`checkReadVector`)
before it touches memory. Compare `Src.ReadReject`'s `rejectedReadOn`. -/
private theorem rejectedReadvOn {k : KernelState} {tid t e f raw}
    (pending : StartupCall.Pending k tid t e) (mapped : k.external.currentSpace?.isSome = true)
    (found : descriptorFile? k tid (raw.arg1.setWidth 32).toNat = some f) (denied : ¬ f.Readable)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute k.external Readv.number raw answers cpu =
      if answers = [] then .ok ⟨.returns Errno.EBADF.result,k.external,[]⟩ else .error (.input .extra) := by
  simp only [descriptorFile?,pending.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨table,tab,entry,slot,file⟩ := found
  obtain ⟨space,spaceAt⟩ := Option.isSome_iff_exists.mp mapped
  have tableAt : k.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?,KernelData.currentTask?,pending.current,pending.found,tab]
  let ctx : Context := ⟨k.external,answers,[],some [],cpu⟩
  have ran : (Readv.execute (Readv.Arguments.decode raw)).run ctx = .ok (.returns Errno.EBADF.result,ctx) := by
    let d : DescriptorContext k.external table := ⟨_,entry,f,slot,file⟩
    let args := Readv.Arguments.decode raw
    have check : (checkReadVector "readv" d).run ctx = .ok (.error Errno.EBADF.result,ctx) := by
      simp [checkReadVector,OpenFile.readable?,d,denied] <;> rfl
    have lookup := descriptorContext_run _ table _ entry f ctx slot file
    change (descriptorContext? ctx.kernel table (raw.arg1.setWidth 32).toNat).run ctx = .ok (some d,ctx) at lookup
    have tabRun : getFileTable.run ctx = .ok (table,ctx) := by
      simp [getFileTable,StateT.run_bind,ctx,tableAt]; rfl
    have spaceRun : getAddressSpace.run ctx = .ok (space,ctx) := by
      simp [getAddressSpace,StateT.run_bind,ctx,spaceAt]; rfl
    change (Readv.execute args).run ctx = _
    simp only [Readv.execute,StateT.run_bind,StateT.run_get,pure_bind,tabRun,
      show args.descriptor.toNat = (raw.arg1.setWidth 32).toNat from rfl,
      acceptBind,spaceRun,lookup,check] <;> rfl
  have active : k.external.currentTask?.isSome = true := by
    simp [KernelData.currentTask?,pending.current,pending.found]
  exact runOutcome_release_rest _ _ answers answers _ _
    (growingStacks_run_ok _ ⟨k.external,answers,[],none,cpu⟩ ctx _ ran) pending.kvm.allKvmReferenced active

/-- An unreadable descriptor fails alike on both machines: the open descriptions agree on
their status flags. -/
theorem readvRejectedReply {b req weights run loaded j s jt st e past answers finish events sf}
    (launch : runqLaunch gateElf b req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_readv)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (found : descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some sf)
    (denied : ¬ sf.Readable) (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  let raw := Engine.syscallArguments e.context
  let fd := (raw.arg1.setWidth 32).toNat
  have used : fd ∈ ([0,1,2,3,4] : List Nat) := by
    have subset : ∀ n ∈ ([0,3,4] : List Nat), n ∈ ([0,1,2,3,4] : List Nat) := by decide
    exact subset _ (readvArguments site.toChildSyscallSite nr).1
  have both := site.targets fd used
  rw [show descriptorFile? s run.tid fd = some sf from found,Option.map_some] at both
  obtain ⟨jf,jfound,_⟩ := Option.map_eq_some_iff.mp both
  have same : jf.Readable ↔ sf.Readable := by
    have left := jfound
    have right := found
    simp only [descriptorFile?,site.joint.found,site.solo.found,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff] at left right
    obtain ⟨ja,atA,je,slotJ,fileJ⟩ := left
    obtain ⟨sb,atB,se,slotS,fileS⟩ := right
    have flags := (site.files.agree site.joint.found site.solo.found atA atB slotJ slotS fileJ fileS).2
    simp only [OpenFile.Readable,OpenFile.hasFlag,flags]
  obtain ⟨_,_,_,atJ,atS,_⟩ := site.related.ext.pages
  exact readUnchangedPair site.toChildSyscallSite Readv.number Errno.EBADF.result answers
    ((maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr))
    (eventOfReturn launch ready site.toChildSyscallSite hist live site.solo.current)
    (rejectedReadvOn site.joint (Option.isSome_of_eq_some atJ) jfound (fun read => denied (same.mp read)) _ _)
    (rejectedReadvOn site.solo (Option.isSome_of_eq_some atS) found denied _ _) actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
