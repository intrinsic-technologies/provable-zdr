import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.BrkPacket
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.VmReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.VmFileEdit
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SiteCap

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs.EngineProjection BreakPlan

private theorem brkEdit {run j s jt st e a b} (site : ChildSyscallSite run j s jt st e)
    (heap : AddressSpace.programBreak a = AddressSpace.programBreak b) (op : BreakPlan.Action)
    (args : Brk.Arguments) :
    VmFileEdit run.tid jt st j.external s.external (op.kernel j.external jt.space a args)
      (op.kernel s.external st.space b args) := by
  have old : VmFileEdit run.tid jt st j.external s.external j.external s.external :=
    ⟨vmIdentity site,site.related.ext.extra.inode⟩
  cases op with
  | keep => exact old
  | splitRange =>
    simp only [BreakPlan.Action.kernel,heap]
    exact old.splitRange site.joint.found site.solo.found _ _
  | move =>
    simp only [BreakPlan.Action.kernel,heap]
    apply VmFileEdit.setBreak _ site.joint.found site.solo.found
    split <;> first | exact old.unmap site.joint.found site.solo.found _ _ |
      (split <;> first | exact old.fresh site.joint.found site.solo.found _ _ _ _ _ | exact old)

/-- Replay every accepted brk packet, including a failed shrink that only splits its VMAs. The
recorded site gives the equal `cap_mmap_addr` floors that growth from below refuses on. -/
theorem brkHandler {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady) :
    ReplyHandlerSrc run loaded Llama2c.SYS_brk := by
  intro j s jt st e answers finish events past src nr hist live actual
  have cap : j.external.capMmapFloor = s.external.capMmapFloor := siteCapFloor launch safe src hist live
  have site := src.toChildSyscallSite
  have prefixSafe := safe _ _ _ _ _ _ _ _ launch.2.1
  have number : e.context.get .rax &&& 0xffffffff = Brk.number :=
    (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)
  let raw := Engine.syscallArguments e.context
  let args := Brk.Arguments.decode raw
  let a := LinuxUserProofs.Memory.space j.external
  let b' := LinuxUserProofs.Memory.space s.external
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  obtain ⟨result,accepted,_⟩ := je.accepted actual
  rw [number] at accepted
  obtain ⟨rho,ja,sb,pages⟩ := vmRows site
  have heap : a.programBreak = b'.programBreak := pages.programBreak
  have left := executePacket (pendingTask site.joint) ja site.joint.kvm raw answers
  have right := executePacket (pendingTask site.solo) sb site.solo.kvm raw answers
  dsimp only at left right
  let limits (k : KernelState) := k.external.currentProcess?.map LinuxUser.Process.limits
  have agree : packet a args j.external.stackGuardGap j.external.capMmapFloor (limits j) answers =
      packet b' args s.external.stackGuardGap s.external.capMmapFloor (limits s) answers := by
    have early : unchanged a args = unchanged b' args := by simp only [unchanged,heap]
    cases query : unchanged b' args with
    | true => simp only [packet,decision,early,query,ite_true,heap]
    | false =>
      have jr := selectedSpaceRow (pendingTask site.joint) ja
      have sr := selectedSpaceRow (pendingTask site.solo) sb
      have resources := site.related.ext.extra.repair.selected jt st _ _ site.joint.found site.solo.found jr sr
      cases jp : j.external.currentProcess? with
      | none =>
        have bad : packet a args j.external.stackGuardGap j.external.capMmapFloor (limits j) answers =
            .error (.invariant "the current task's process is missing") := by
          simp [packet,decision,early,query,limits,jp,bind,Except.bind]
        rw [left,bad] at accepted; contradiction
      | some proc =>
        cases sp : s.external.currentProcess? with
        | none =>
          have bad : packet b' args s.external.stackGuardGap s.external.capMmapFloor (limits s) answers =
              .error (.invariant "the current task's process is missing") := by
            simp [packet,decision,query,limits,sp,bind,Except.bind]
          rw [bad] at right
          change Syscalls.execute s.external Brk.number (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
            .error (.invariant "the current task's process is missing") at right
          obtain ⟨ref,pending,task,entry⟩ := pendingSyscall?_of site.solo.current site.solo.found site.solo.phase
          exfalso
          apply (no_stop_after_prefix prefixSafe hist live (.reply answers)).2 _
          simp only [Engine.step,site.solo.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
            pending,Engine.replySyscall,Engine.seccompVerdict,task,site.solo.filters,entry,syscallNumber_eq,number,right]
          rfl
        | some stand =>
          have jprow : j.external.process? jt.process = some proc := by
            simpa only [KernelData.currentProcess?,pendingTask site.joint,Option.bind_some] using jp
          have sprow : s.external.process? st.process = some stand := by
            simpa only [KernelData.currentProcess?,pendingTask site.solo,Option.bind_some] using sp
          have eq : proc.limits = stand.limits := by
            simpa only [KernelData.limits?,jprow,sprow,Option.map_some,Option.getD_some] using resources.2.2.2
          simp only [packet,decision,early,query,Bool.false_eq_true,ite_false,limits,jp,sp,Option.map_some,eq,
            site.related.ext.extra.repair.guardGap,cap,heap,
            classify_eq (a := a) (b := b') pages stand.limits s.external.stackGuardGap s.external.capMmapFloor args]
  cases decoded : packet a args j.external.stackGuardGap j.external.capMmapFloor (limits j) answers with
  | error err => rw [left,decoded] at accepted; contradiction
  | ok selected =>
    obtain ⟨op,rest⟩ := selected
    rw [decoded] at left
    rw [← agree,decoded] at right
    by_cases empty : rest = []
    · simp only [empty,ite_true] at left right
      obtain ⟨frame,inode⟩ := brkEdit site heap op args
      have value : op.value a args = op.value b' args := by cases op <;> simp only [BreakPlan.Action.value,heap]
      rw [← value] at right
      exact vmReply launch prefixSafe ready site hist live (number ▸ left) (number ▸ right) frame inode actual
    · rw [left] at accepted
      dsimp only at accepted
      rw [ite_eq_right empty] at accepted
      contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
