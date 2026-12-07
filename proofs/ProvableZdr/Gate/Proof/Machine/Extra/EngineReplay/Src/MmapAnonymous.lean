import ProvableZdr.Gate.LinuxLemmas.Mmap
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.VmReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.VmFileEdit

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs.EngineProjection

local macro "anonDispatch" : term => `(privconst% ProvableZdr.Gate.TraceProofs.MmapReply ProvableZdr.Gate.FrameProofs.map_dispatch)
local macro "anonApic" : term => `(privconst% ProvableZdr.Gate.TraceProofs.MmapReply ProvableZdr.Gate.FrameProofs.map_apic)

private theorem anonymousEdit {run j s jt st e rho args}
    (site : ChildSyscallSite run j s jt st e)
    (pages : ChildSpace rho (LinuxUserProofs.Memory.space j.external) (LinuxUserProofs.Memory.space s.external)
      j.external.backing s.external.backing)
    (low : j.external.placementFloor = s.external.placementFloor)
    (cap : j.external.capMmapFloor = s.external.capMmapFloor)
    (ch : Mmap.Choice (LinuxUserProofs.Memory.space j.external) j.external.placementFloor args (Mmap.Form.ofAnonymous args)) :
    let left := Mmap.effect j.external jt.space (LinuxUserProofs.Memory.space j.external) args ch
    let right := Mmap.effect s.external st.space (LinuxUserProofs.Memory.space s.external) args (pages.mmapChoice low ch)
    left.value = right.value ∧ VmFileEdit run.tid jt st j.external s.external left.kernel right.kernel := by
  have old : VmFileEdit run.tid jt st j.external s.external j.external s.external :=
    ⟨vmIdentity site,site.related.ext.extra.inode⟩
  have checks (addr : Nat) :
      Mmap.validate (LinuxUserProofs.Memory.space j.external) j.external.capMmapFloor args addr =
        Mmap.validate (LinuxUserProofs.Memory.space s.external) s.external.capMmapFloor args addr := by
    rw [pages.mmap_validate, cap]
  cases off : args.offset.toNat % BackingStore.pageSize != 0 with
  | true => simp only [Mmap.effect,off,↓reduceIte]; exact ⟨rfl,old⟩
  | false =>
    simp only [Mmap.effect,off,Bool.false_eq_true,↓reduceIte]
    cases ch with
    | allocated addr =>
      cases check : Mmap.validate (LinuxUserProofs.Memory.space s.external) s.external.capMmapFloor args addr.val <;>
        simp only [Mmap.Choice.resolve,ChildSpace.mmapChoice,checks,check,Mmap.install,Effect.returning]
      · exact ⟨True.intro,old.fresh site.joint.found site.solo.found _ _ _ _ _⟩
      · exact ⟨True.intro,old⟩
    | failed errno ok =>
      cases early : args.replaces && (Mmap.validate (LinuxUserProofs.Memory.space s.external) s.external.capMmapFloor args args.addressHint.toNat).isNone <;>
        simp only [Mmap.Choice.resolve,ChildSpace.mmapChoice,checks,early,Bool.false_eq_true,↓reduceIte,Effect.returning]
      · exact ⟨True.intro,old⟩
      · exact ⟨True.intro,old.splitRange site.joint.found site.solo.found _ _⟩
    | failedAfterUnmap errno fixed ok =>
      cases check : Mmap.validate (LinuxUserProofs.Memory.space s.external) s.external.capMmapFloor args args.addressHint.toNat <;>
        simp only [Mmap.Choice.resolve,ChildSpace.mmapChoice,checks,check,Effect.returning]
      · exact ⟨True.intro,old.unmap site.joint.found site.solo.found _ _⟩
      · exact ⟨True.intro,old⟩

/-- Replay the anonymous decoder while retaining the inode alias relation at its concrete edits. -/
theorem anonymousMmapReply {b req weights run loaded j s jt st e answers finish events past}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (ready : Sub.GenModel.EngineUserReady) (site : ChildSyscallSite run j s jt st e)
    (nr : e.context.get .rax &&& 0xffffffff = Mmap.number)
    (supported : Mmap.supported (.decode (Engine.syscallArguments e.context)) = true)
    (cap : j.external.capMmapFloor = s.external.capMmapFloor)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events := by
  let args := Mmap.Arguments.decode (Engine.syscallArguments e.context)
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  obtain ⟨result,accepted,_⟩ := je.accepted actual
  rw [nr,anonDispatch site.joint _ supported] at accepted
  obtain ⟨ch,packet⟩ := LinuxUserProofs.Syscalls.mmap_run_success j.external args answers supported
    (anonApic site.joint.kvm args) result accepted
  obtain ⟨rho,ja,sb,pages⟩ := vmRows site
  have low := ProvableZdr.Gate.LinuxLemmas.placementFloor_congr site.related.ext.extra.repair.minimum
  obtain ⟨value,frame,tracked⟩ := anonymousEdit site pages low cap ch
  have jrun := LinuxUserProofs.Syscalls.mmap_run_answers (cpu := profileCpu) j.external args ch
    supported (anonApic site.joint.kvm args) ja
  have srun := LinuxUserProofs.Syscalls.mmap_run_answers (cpu := profileCpu) s.external args
    (pages.mmapChoice low ch) supported (anonApic site.solo.kvm args) sb
  simp only [LinuxUserProofs.Memory.spaceId,pendingTask site.joint,pendingTask site.solo,Option.map_some,Option.getD_some] at jrun srun
  refine vmReply (value := (Mmap.effect j.external jt.space (LinuxUserProofs.Memory.space j.external) args ch).value)
    launch safe ready site hist live ?_ ?_ frame tracked actual
  · rw [nr,anonDispatch site.joint _ supported,packet]; exact jrun
  · rw [nr,anonDispatch site.solo _ supported,packet,(pages.mmap_answers low ch).symm,value]; exact srun

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
