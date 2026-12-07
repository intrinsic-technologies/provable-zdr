import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ThreadRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ArgumentFrames
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkStack

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack

/-- Rewinding the saved syscall changes RAX and RIP. Its user controls can
be installed on any processor satisfying the same readiness conditions. -/
theorem restorable_rewind {ctx} (ready : RestorableContext ctx) (n code) :
    RestorableContext (rewindContext ctx n code) := by
  letI : Machine.Bindings := Platform.Profile.bindings 0
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := true)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel 0 true
  intro s k cpu
  have r := ready s k cpu
  exact ⟨⟨r.cpu.cs,cpu.efer,cpu.cr4,cpu.debug,cpu.aet⟩,
    ⟨cpu.event,cpu.active,r.ready.sti,r.ready.movss,r.ready.singleStep,r.ready.taskSwitch,
      r.ready.breakpoint,r.ready.busLock,r.ready.tf,r.ready.rf,r.ready.repeatClear,cpu.msr⟩,
    @DecoderFeatures.of_sameControls (Platform.Profile.bindings 0) KernelData s _
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ cpu.features,
    ⟨r.model.valid,cpu.efer.lma,cpu.efer.lme,r.model.ac,cpu.cr0Value,cpu.cr4Value,rfl,cpu.debug.value,cpu.supported⟩⟩

theorem ContextRow.rewind {s tid p j entry} (held : Holds rules tid p (.setup j) s)
    (shown : taskResume? s tid = some (entryView entry)) (row : ContextRow s tid (entryView entry))
    (value n code) : ContextRow s tid (contextView (rewindContext (entry.complete value) n code)) := by
  let pcs := 0x400192 :: postWrappers.map (fun w => w.sys + 2)
  have member : entry.returnPoint.rip.toNat ∈ pcs := by
    rcases setup_pending_site held shown rfl with dup | ⟨w,mem,pc,_⟩
    · exact List.mem_cons.mpr (.inl dup)
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨w,mem,pc.symm⟩))
  have bounds : ∀ a ∈ pcs, let ip := (BitVec.ofNat 64 a - (2 : BitVec 64)).toNat
    a < 0x401000 ∧ ip < 0x401000 ∧ ip ∉ configUses ∧ (ip ∈ pathUses → a = 0x400257) ∧
      ip ∉ limitSourcePcs ∧ (ip ∈ limitPairPcs → a = 0x400138) ∧ (ip ∈ limitOutputPcs → a = 0x400138) := by decide +kernel
  obtain ⟨lo,next,off,path,noSource,pair,output⟩ := bounds _ member
  have repr : BitVec.ofNat 64 entry.returnPoint.rip.toNat = entry.returnPoint.rip :=
    BitVec.toNat_inj.mp (Nat.mod_eq_of_lt entry.returnPoint.rip.isLt)
  simp only [repr] at next off path noSource pair output
  let r := rewindContext (entry.complete value) n code
  have rsp : r.get .rsp = entry.context.get .rsp := by
    unfold r rewindContext
    simp only [Machine.ThreadContext.get,Machine.ThreadContext.set,Vector.getElem_set_ne _ _ (by decide :
      Syntax.Reg.rax.fin.val ≠ Syntax.Reg.rsp.fin.val)]
    exact Census.syscallComplete_rsp entry value
  have di : r.get .rdi = entry.context.get .rdi := by
    unfold r rewindContext SyscallEntry.complete
    simp only [Machine.ThreadContext.get,Machine.ThreadContext.set,Vector.getElem_set_ne _ _ (by decide :
      Syntax.Reg.rax.fin.val ≠ Syntax.Reg.rdi.fin.val)]
  have slot : setupSp entry.returnPoint.rip.toNat = setupSp r.RIP.toNat := by
    simp only [setupSp,ite_eq_left lo,ite_eq_left next,r,rewindContext,Census.syscallComplete_rip]
  have stable (reg : X86.Syntax.Reg) (apart : X86.Syntax.Reg.rax.fin.val ≠ reg.fin.val) :
      r.get reg = entry.context.get reg := by
    unfold r rewindContext SyscallEntry.complete
    simp only [Machine.ThreadContext.get,Machine.ThreadContext.set,Vector.getElem_set_ne _ _ apart]
  refine ⟨rsp.trans (row.sp.trans slot),fun _ => row.slot lo,fun use => (off use).elim,?_,?_,?_⟩
  · rintro (use | bad)
    · exact di.trans (row.path (.inr ⟨rfl,path use⟩))
    · cases bad.1
  · refine ⟨fun h => (noSource h).elim,?_,?_⟩
    · rintro (hit | bad)
      · exact (stable .rdx (by decide)).trans (row.limits.pair (.inr ⟨rfl,pair hit⟩))
      · cases bad.1
    · rintro (hit | bad)
      · exact (stable .r10 (by decide)).trans (row.limits.output (.inr ⟨rfl,output hit⟩))
      · cases bad.1

  · have facts : ∀ a ∈ pcs, let ip := (BitVec.ofNat 64 a - (2 : BitVec 64)).toNat
        argvDepth ip ≤ argvDepth a ∧ (ip ∈ argvUses → a ∈ argvUses) ∧ (ip ∈ envUses → a ∈ envUses) := by decide +kernel
    obtain ⟨depth,argv,env⟩ := facts _ member
    simp only [repr] at depth argv env
    exact row.args.frame depth (fun _ _ => rfl)
      (fun h => ⟨argv h,stable .rsi (by decide)⟩) (fun h => .inr ⟨env h,stable .rdx (by decide)⟩)

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
