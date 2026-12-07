import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.VmReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.VmFileEdit
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkPackets

/-! # `munmap` and `mprotect` at a pending site

The main-proof lemmas (`paired_profile_munmap_tracked`, `paired_profile_mprotect_tracked`) take the
event latch, and `munmap` also takes a standalone rseq fact at every site. Here both calls go
through `vmReply`: the two handler runs and the paired edit of the selected spaces give the
standalone return, the latch comes from that return, and the rseq areas come from the prefix
theorem. No site fact beyond the paired pending contexts is read. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs.EngineProjection LinuxUserProofs.Generated

local macro "unmapDispatch" : term =>
  `(privconst% ProvableZdr.Gate.TraceProofs.MunmapReply ProvableZdr.Gate.FrameProofs.unmap_dispatch)
local macro "unmapApic" : term => `(privconst% ProvableZdr.Gate.TraceProofs.MunmapReply ProvableZdr.Gate.FrameProofs.unmap_apic)
local macro "unmapUntagged" : term =>
  `(privconst% ProvableZdr.Gate.TraceProofs.MunmapReply ProvableZdr.Gate.FrameProofs.unmap_untagged)
local macro "protectTables" : term =>
  `(privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.protect_tables)
local macro "protectSelected" : term =>
  `(privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.protect_selected)
local macro "protectValue" : term =>
  `(privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.protect_value)
local macro "protectBody" : term =>
  `(privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.protect_body)
local macro "protectDispatch" : term =>
  `(privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.protect_dispatch)
local macro "protectAccepts" : term =>
  `(privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.protect_accepts)
local macro "noExecGap" : term =>
  `(privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.noExecGap)
local macro "gapReason" : term =>
  `(privconst% ProvableZdr.Gate.TraceProofs.MprotectReply ProvableZdr.Gate.FrameProofs.gapReason)
local macro "editTransport" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.VmFileEdit
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.VmFileEdit.transport)

/-- The paired `munmap` edit: the same value, and the selected spaces stay related. -/
private theorem unmapEdit {run j s jt st e rho args}
    (site : ChildSyscallSite run j s jt st e)
    (pages : ChildSpace rho (LinuxUserProofs.Memory.space j.external) (LinuxUserProofs.Memory.space s.external)
      j.external.backing s.external.backing)
    (ch : Munmap.Choice (LinuxUserProofs.Memory.space j.external) args) :
    let left := Munmap.effect j.external jt.space args ch
    let right := Munmap.effect s.external st.space args (pages.munmapChoice ch)
    left.value = right.value ∧ VmFileEdit run.tid jt st j.external s.external left.kernel right.kernel := by
  have old : VmFileEdit run.tid jt st j.external s.external j.external s.external :=
    ⟨vmIdentity site,site.related.ext.extra.inode⟩
  cases ch <;> cases valid : Munmap.valid args <;>
    simp only [Munmap.effect,ChildSpace.munmapChoice,valid,Bool.false_eq_true,↓reduceIte,Effect.returning]
  · exact ⟨True.intro,old⟩
  · exact ⟨True.intro,old.unmap site.joint.found site.solo.found _ _⟩
  · exact ⟨True.intro,old⟩
  · exact ⟨True.intro,old.splitRange site.joint.found site.solo.found _ _⟩

/-- `munmap` at a pending site of a launch. -/
theorem munmapReply {b req weights run loaded j s jt st e answers finish events past}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (ready : Sub.GenModel.EngineUserReady) (site : ChildSyscallSite run j s jt st e)
    (nr : e.context.get .rax &&& 0xffffffff = Munmap.number)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events := by
  let args := Munmap.Arguments.decode (Engine.syscallArguments e.context)
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  obtain ⟨result,accepted,_⟩ := je.accepted actual
  rw [nr,unmapDispatch site.joint] at accepted
  -- The munmap lemmas take the tagged-address gap as a premise; an accepted run excludes it
  have untagged : Munmap.validOnlyUntagged args = false := unmapUntagged accepted
  obtain ⟨ch,packet⟩ := LinuxUserProofs.Syscalls.munmap_run_success j.external args answers
    (unmapApic site.joint.kvm args) untagged result accepted
  obtain ⟨rho,ja,sb,pages⟩ := vmRows site
  obtain ⟨value,frame,tracked⟩ := unmapEdit (args := args) site pages ch
  have jrun := LinuxUserProofs.Syscalls.munmap_run_answers (cpu := profileCpu) j.external args ch
    (unmapApic site.joint.kvm args) untagged ja
  have srun := LinuxUserProofs.Syscalls.munmap_run_answers (cpu := profileCpu) s.external args
    (pages.munmapChoice ch) (unmapApic site.solo.kvm args) untagged sb
  simp only [LinuxUserProofs.Memory.spaceId,pendingTask site.joint,pendingTask site.solo,Option.map_some,Option.getD_some] at jrun srun
  refine vmReply (value := (Munmap.effect j.external jt.space args ch).value)
    launch safe ready site hist live ?_ ?_ frame tracked actual
  · rw [nr,unmapDispatch site.joint,packet]; exact jrun
  · rw [nr,unmapDispatch site.solo,packet,(pages.munmap_answers ch).symm,value]; exact srun

/-- `mprotect` at a pending site of a launch. The prefix theorem excludes the `noexec` gap on the
standalone machine, so the standalone handler accepts the paired packet. -/
theorem mprotectReply {b req weights run loaded j s jt st e answers finish events past}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (ready : Sub.GenModel.EngineUserReady) (site : ChildSyscallSite run j s jt st e)
    (nr : e.context.get .rax &&& 0xffffffff = Mprotect.number)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events := by
  let args := Mprotect.Arguments.decode (Engine.syscallArguments e.context)
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  obtain ⟨a,b,rho,jsp,ssp,pages⟩ := site.related.ext.pages
  obtain ⟨result,ran,_⟩ := je.accepted actual
  rw [nr] at ran
  rcases protectDispatch (answers := answers) site.joint jsp with ⟨err,wrong⟩ | ⟨ch,packet,supported,executed⟩
  · rw [wrong] at ran
    contradiction
  let stand := pages.mprotectChoice ch
  have jC := pendingTask site.joint
  have sC := pendingTask site.solo
  have clear : noExecGap s.external b args = false := by
    cases refused : noExecGap s.external b args with
    | false => rfl
    | true =>
      have stop := protectBody sC ssp site.solo.kvm args answers
      simp only [refused,↓reduceIte] at stop
      have failure : Syscalls.execute s.external Mprotect.number (Engine.syscallArguments e.context) answers profileCpu =
          .error (.gap gapReason) := runOutcome_release_error _ _ _ _ stop
      obtain ⟨ref,pending,task,entry⟩ := pendingSyscall?_of site.solo.current site.solo.found site.solo.phase
      apply False.elim (no_gap_after_prefix safe hist live (.reply answers) (.feature gapReason) ?_)
      simp only [Engine.step,site.solo.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
        Engine.replySyscall,Engine.seccompVerdict,task,site.solo.filters,entry,syscallNumber_eq,nr,failure,
        Step.Result.ofStop]
  have sa := protectAccepts site.solo ssp clear ((pages.mprotect_supported args) ▸ supported) stand
  have packetS : answers = stand.toAnswers := packet.trans (pages.mprotect_answers ch).symm
  rw [← packetS] at sa
  have tj := protectTables j.external jt.space ch
  have ts := protectTables s.external st.space stand
  have jp := protectSelected ch jC jsp
  have sp := protectSelected stand sC ssp
  have ja := selectedSpaceRow jC jsp
  have sb := selectedSpaceRow sC ssp
  have source := site.related.ext.extra.repair.selected jt st a b site.joint.found site.solo.found ja sb
  have jcur : (Mprotect.effect j.external jt.space a args ch).kernel.currentTask? = some jt := by
    rw [tj]; exact jC
  have scur : (Mprotect.effect s.external st.space b args stand).kernel.currentTask? = some st := by
    rw [ts]; exact sC
  have ju := selectedSpaceRow jcur jp
  have sv := selectedSpaceRow scur sp
  have eqJ : (Mprotect.effect j.external jt.space a args ch).kernel.backing = j.external.backing := by rw [tj]
  have eqS : (Mprotect.effect s.external st.space b args stand).kernel.backing = s.external.backing := by rw [ts]
  have frame : SpaceUpdatePair j.external s.external jt.space st.space
      (Mprotect.effect j.external jt.space a args ch).kernel (Mprotect.effect s.external st.space b args stand).kernel :=
    ⟨by rw [tj],by rw [ts],_,_,rho,ju,sv,by rw [eqJ,eqS]; exact pages.protectedSpace ch,
      by rw [eqJ]; exact source.2.1.protectedSpace ch,by rw [eqS]; exact source.2.2.1.protectedSpace stand⟩
  have old : VmFileEdit run.tid jt st j.external s.external j.external s.external :=
    ⟨vmIdentity site,site.related.ext.extra.inode⟩
  have edit : VmFileEdit run.tid jt st j.external s.external
      (Mprotect.effect j.external jt.space a args ch).kernel (Mprotect.effect s.external st.space b args stand).kernel := by
    refine editTransport old site.joint.found site.solo.found frame (by rw [eqJ]; exact Nat.le_refl _)
      (by rw [eqS]; exact Nat.le_refl _) ?_
    intro a' b' x y size lp rp ua vb ux vy _ _ aliases
    cases Option.some.inj (ua.symm.trans ja)
    cases Option.some.inj (vb.symm.trans sb)
    cases Option.some.inj (ux.symm.trans ju)
    cases Option.some.inj (vy.symm.trans sv)
    exact aliases.mprotect ch stand
  have value := protectValue pages ch j.external s.external jt.space st.space
  refine vmReply (value := (Mprotect.effect j.external jt.space a args ch).value)
    launch safe ready site hist live ?_ ?_ edit.1 edit.2 actual
  · rw [nr]; exact executed
  · rw [nr,value]; exact sa

/-- `munmap` at every pending site. -/
theorem munmapHandler {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (ready : Sub.GenModel.EngineUserReady) :
    ReplyHandler run loaded Llama2c.SYS_munmap := by
  intro j s jt st e answers finish events past site nr hist live actual
  exact munmapReply launch safe ready site ((maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)) hist live actual

/-- `mprotect` at every pending site. -/
theorem mprotectHandler {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (ready : Sub.GenModel.EngineUserReady) :
    ReplyHandler run loaded Llama2c.SYS_mprotect := by
  intro j s jt st e answers finish events past site nr hist live actual
  exact mprotectReply launch safe ready site ((maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)) hist live actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
