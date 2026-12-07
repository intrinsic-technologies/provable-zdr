import ProvableZdr.Llama2c.Main.Exit.StreamArea
import LinuxUserProofs.VM.LoadStack

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Llama2c.Calls

/-- The loader's stack choice bounds the registered foreign area by the
    kernel's iovec address limit, which excludes the top guard page. -/
theorem foreignUserEnd (l : Composition.Launch) {p n} (h : Musl.Stdio.FileHeap.Foreign (Concrete.heapEnv l) p n) :
    p.toNat+n ≤ AddressSpace.userAddressLimit := by
  obtain ⟨r,hr,_,hi⟩ := h
  apply Nat.le_trans hi
  let prog := l.ok.loaded.choose
  let choice := l.ok.loaded.choose_spec.choose
  let layout_ := Loader.layout prog Llama2c.input l.launch choice
  change r ∈ ([(0x400000,0x190),(0x401000,0x11056),(0x413000,0x2de8),
    (0x416fa0,0x1220),(0x418060,0x150),(BitVec.ofNat 64 layout_.bottom,layout_.top-layout_.bottom)] : List Range) at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | skip
  have possible : choice.Possible prog := l.ok.loaded.choose_spec.choose_spec.2.1
  have end_ : layout_.top ≤ AddressSpace.userAddressLimit := possible.stackBelow
  have bottom : layout_.bottom ≤ layout_.top := (layout_bottom_le prog Llama2c.input l.launch choice).2.2
  have addr := Nat.mod_le layout_.bottom (2^64)
  change layout_.bottom%(2^64)+(layout_.top-layout_.bottom) ≤ _
  omega

theorem writerUserAtCut {l : Composition.Launch} {s c} (h : Here Concrete.carry l .exit s) (site : HookAdmission s c) :
    c.rsp.toNat ≤ AddressSpace.userAddressLimit := by
  obtain ⟨ds,H,_,rfl,cut⟩ := h.2.1
  let s := Concrete.atPrefix l ds
  have res : Cleanup.Resources l s (reg s .rsp-968) := cut.extra
  have bound := foreignUserEnd l res.foreignStack
  have window := res.window
  simp only [BitVec.sub_add_cancel] at bound window
  have rsp : c.rsp = reg s .rsp := by change word c.args 4 = _; rw [site.args]; unfold activation word; rw [argsOf_get]; rfl
  rw [rsp]
  have base : (reg s .rsp-32712).toNat = (reg s .rsp).toNat-32712 := window.base
  rw [base] at bound
  have := window.low
  omega

end ProvableZdr.Llama2c.Main.Exit
