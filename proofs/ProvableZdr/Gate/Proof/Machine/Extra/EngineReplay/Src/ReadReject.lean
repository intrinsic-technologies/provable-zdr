import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadHandler

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-- Two ways the scalar VFS rejects a resolved descriptor before it reads a file or pipe. -/
inductive ReadRejected (f : OpenFile) (raw : RawArguments) : Errno → Prop where
  | badFd : ¬ f.Readable → ReadRejected f raw Errno.EBADF
  | badRange {id} : f.Readable → f.target = .file id →
      AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = false → ReadRejected f raw Errno.EFAULT

private theorem acceptBind {α β : Type} (x : α) (g : α → Except Stop β) :
    (Except.ok x >>= g) = g x := rfl

private theorem rejectedReadOn {k : KernelState} {tid t e f raw error}
    (pending : StartupCall.Pending k tid t e) (mapped : k.external.currentSpace?.isSome = true)
    (found : descriptorFile? k tid (raw.arg1.setWidth 32).toNat = some f) (reject : ReadRejected f raw error)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute k.external Read.number raw answers cpu =
      if answers = [] then .ok ⟨.returns error.result,k.external,[]⟩ else .error (.input .extra) := by
  simp only [descriptorFile?,pending.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨table,tab,entry,slot,file⟩ := found
  obtain ⟨space,spaceAt⟩ := Option.isSome_iff_exists.mp mapped
  have tableAt : k.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?,KernelData.currentTask?,pending.current,pending.found,tab]
  let ctx : Context := ⟨k.external,answers,[],some [],cpu⟩
  have ran : (Read.execute (Read.Arguments.decode raw)).run ctx = .ok (.returns error.result,ctx) := by
    cases reject with
    | badFd denied =>
      apply read_execute_run_badf _ _ _ _ _ tableAt spaceAt
      intro other hit
      cases Option.some.inj (slot.symm.trans hit)
      exact ⟨f,file,by simp [OpenFile.readable?,denied]⟩
    | badRange readable target outside =>
      let d : DescriptorContext k.external table := ⟨_,entry,f,slot,file⟩
      let args := Read.Arguments.decode raw
      have check : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
          .ok (.error Errno.EFAULT.result,ctx) := by
        simp [checkRead, OpenFile.readable?, d, readable, transferSupport, target,
          show AddressSpace.isUserRange args.buffer.toNat args.count.toNat = false from outside]
        rfl
      have lookup := descriptorContext_run _ table _ entry f ctx slot file
      change (descriptorContext? ctx.kernel table (raw.arg1.setWidth 32).toNat).run ctx = .ok (some d,ctx) at lookup
      have tabRun : getFileTable.run ctx = .ok (table,ctx) := by
        simp [getFileTable,StateT.run_bind,ctx,tableAt]; rfl
      have spaceRun : getAddressSpace.run ctx = .ok (space,ctx) := by
        simp [getAddressSpace,StateT.run_bind,ctx,spaceAt]; rfl
      change (Read.execute args).run ctx = _
      simp only [Read.execute, StateT.run_bind, StateT.run_get, pure_bind, tabRun,
        show args.descriptor.toNat = (raw.arg1.setWidth 32).toNat from rfl,
        acceptBind,
        spaceRun,lookup,check] <;> rfl
  have active : k.external.currentTask?.isSome = true := by simp [KernelData.currentTask?,pending.current,pending.found]
  exact runOutcome_release_rest _ _ answers answers _ _
    (growingStacks_run_ok _ ⟨k.external,answers,[],none,cpu⟩ ctx _ ran) pending.kvm.allKvmReferenced active

theorem readRejectedReply {b req weights run loaded j s jt st e past answers finish events sf error}
    (launch : runqLaunch gateElf b req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_read)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (found : descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some sf)
    (reject : ReadRejected sf (Engine.syscallArguments e.context) error)
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events := by
  let raw := Engine.syscallArguments e.context
  let fd := (raw.arg1.setWidth 32).toNat
  have both := site.targets fd (readFdSet site.toChildSyscallSite nr)
  rw [show descriptorFile? s run.tid fd = some sf from found,Option.map_some] at both
  obtain ⟨jf,jfound,target⟩ := Option.map_eq_some_iff.mp both
  have same : jf.Readable ↔ sf.Readable := by
    have left := jfound
    have right := found
    simp only [descriptorFile?,site.joint.found,site.solo.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at left right
    obtain ⟨ja,atA,je,slotJ,fileJ⟩ := left
    obtain ⟨sb,atB,se,slotS,fileS⟩ := right
    have flags := (site.files.agree site.joint.found site.solo.found atA atB slotJ slotS fileJ fileS).2
    simp only [OpenFile.Readable,OpenFile.hasFlag,flags]
  have joint : ReadRejected jf raw error := by
    cases reject with
    | badFd denied => exact .badFd (fun read => denied (same.mp read))
    | badRange read kind outside => exact .badRange (same.mpr read) (by simpa [kind,jointTarget] using target) outside
  obtain ⟨_,_,_,atJ,atS,_⟩ := site.related.ext.pages
  exact readUnchangedPair site.toChildSyscallSite Read.number error.result answers ((maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr))
    (eventOfReturn launch ready site.toChildSyscallSite hist live site.solo.current)
    (rejectedReadOn site.joint (Option.isSome_of_eq_some atJ) jfound joint _ _)
    (rejectedReadOn site.solo (Option.isSome_of_eq_some atS) found reject _ _) actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
