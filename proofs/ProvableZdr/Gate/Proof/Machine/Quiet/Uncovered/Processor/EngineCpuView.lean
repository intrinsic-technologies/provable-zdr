import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.CpuKept
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsCtl

namespace ProvableZdr.Gate.Proof.EngineCpu
open LinuxUser LinuxUserProofs Census.KeepsCtl X86Proofs

/-- Equal control views transport each engine invariant from its own source hypothesis. -/
theorem cpuKept_of_ctlView {s u : KernelState} (view : ctlView u = ctlView s) : CpuKept s u := by
  have efer : u.IA32_EFER = s.IA32_EFER := congrArg CtlView.efer view
  have cr0 : u.CR0 = s.CR0 := congrArg CtlView.cr0 view
  have cr4 : u.CR4 = s.CR4 := congrArg CtlView.cr4 view
  have dr7 : u.DR7 = s.DR7 := congrArg CtlView.dr7 view
  have vmx : u.VMX_Operation_Mode = s.VMX_Operation_Mode := congrArg CtlView.vmx view
  have smm : u.«SMM::In_SMM» = s.«SMM::In_SMM» := congrArg CtlView.smm view
  have aet : u.AET_EVENT_CTRL = s.AET_EVENT_CTRL := congrArg CtlView.aet view
  constructor
  · intro h
    have controls : SameControls s u :=
      ⟨congrArg CtlView.xcr0 view, cr0, cr4, congrArg CtlView.pat view,
       congrArg CtlView.mtrrDefType view, congrArg CtlView.mtrrFixed view,
       congrArg CtlView.mtrrBase view, congrArg CtlView.mtrrMask view,
       congrArg CtlView.smrrBase view, congrArg CtlView.smrrMask view, smm⟩
    exact ⟨by rw [efer]; exact h.efer, by rw [cr4]; exact h.cr4, by rw [dr7]; exact h.debug, by rw [aet]; exact h.aet,
      (congrArg CtlView.currentEvent view).trans h.event,
      (congrArg CtlView.thread view).trans h.active,
      (congrArg CtlView.msr view).trans h.msr,
      @DecoderFeatures.of_sameControls (Platform.Profile.bindings 0) KernelData s u controls h.features,
      cr0.trans h.cr0Value, cr4.trans h.cr4Value, by
        simpa only [Machine.Platform.supported, cr0, cr4, efer, vmx, smm] using h.supported⟩
  · intro h
    exact ⟨(congrArg CtlView.lstar view).trans h.lstar, by rw [efer]; exact h.sce⟩

end ProvableZdr.Gate.Proof.EngineCpu
