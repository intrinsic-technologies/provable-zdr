import ProvableZdr.Gate.Contracts.Receive.AttestDrawRet
import ProvableZdr.Gate.Contracts.Receive.AttestDrawOrder
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup

/-- RAX, RBP and every gate byte survive the actual return suffix, including
the measured RET and each interleaved decision on either side. -/
theorem attest_draw_ret_window {pre : List Edge} {draw ret : Edge} {rest idle s w}
    (inv : Invariant installed ((pre ++ draw :: rest) ++ ret :: idle) s w)
    (solo : Solo pid1 draw.after) (quiet : ∀ e ∈ rest, parentInstruction e = none)
    (pc : parentInstruction ret = some 0x400157) (after : ∀ e ∈ idle, parentInstruction e = none) :
    s.regValue .rax = draw.after.regValue .rax ∧ s.regValue .rbp = draw.after.regValue .rbp ∧
      ∀ e ∈ rest ++ ret :: idle, ∀ a, Control.gateByte e.after a = Control.gateByte e.before a := by
  let beforeRet := pre ++ draw :: rest
  obtain ⟨v,snapshot⟩ := inv.prefix beforeRet.length ret (by change (beforeRet ++ ret :: idle)[beforeRet.length]? = _; simp)
  have arch : Invariant installed beforeRet ret.before v := by
    change Invariant installed ((beforeRet ++ ret :: idle).take beforeRet.length) ret.before v at snapshot
    simpa using snapshot
  obtain ⟨_,steps⟩ := last_segment (e := draw) arch.reached
  obtain ⟨ran,path⟩ := last_segment (e := ret) inv.reached
  obtain ⟨i,run,sel,rip⟩ := parentInstruction_source pc
  rw [run] at ran
  obtain ⟨ext,ax,bp⟩ := attest_draw_ret arch.endpoint.refined.machine sel rip ran
  obtain ⟨left,eachL⟩ := attest_draw_idle steps solo quiet
  have one := left.solo solo
  obtain ⟨right,eachR⟩ := attest_draw_idle path (one.of_tables (by unfold KernelTables; rw [ext])) after
  have reg {a z : KernelState} (v : SameProcessView a z) (r : X86.Syntax.Reg) : z.regValue r = a.regValue r := by
    rw [v.cpu]; rfl
  refine ⟨(reg right _).trans (ax.trans (reg left _)),(reg right _).trans (bp.trans (reg left _)),?_⟩
  intro e mem a
  rcases List.mem_append.mp mem with early | late
  · have kept := eachL e early
    simp only [Control.gateByte,KernelData.task?,KernelData.space?,kept.tasks,kept.spaces,kept.backing]
  rcases List.mem_cons.mp late with rfl | last
  · simp only [Control.gateByte,ext]
  have kept := eachR e last
  simp only [Control.gateByte,KernelData.task?,KernelData.space?,kept.tasks,kept.spaces,kept.backing]

end ProvableZdr.Gate.Proof.Receive
