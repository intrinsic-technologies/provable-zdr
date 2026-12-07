import ProvableZdr.Llama2c.Main.Cleanup.Resources

namespace ProvableZdr.Llama2c.Main.Cleanup

open LinuxUser LinuxUserProofs Spec Composition Composition.Concrete

/-- The foreign range containing the whole 32 KiB main window is bounded
by the Linux task-size limit used by the cut's physical word predicate. -/
theorem Resources.userTop {l s base} (h : Resources l s base) :
    (base+968).toNat + 56 ≤ AddressSpace.userAddressLimit := by
  let p := l.ok.loaded.choose
  let choice := l.ok.loaded.choose_spec.choose
  let stk := Loader.layout p Spec.Llama2c.input l.launch choice
  have possible : choice.Possible p := l.ok.loaded.choose_spec.choose_spec.2.1
  have top : stk.top ≤ AddressSpace.userAddressLimit := possible.stackBelow
  have lo := h.window.low
  have addr : (base+968-32712).toNat = (base+968).toNat-32712 := h.window.base
  obtain ⟨r,member,rlo,rhi⟩ := h.foreignStack
  rw [addr] at rlo rhi
  change r ∈ ([(0x400000,0x190),(0x401000,0x11056),(0x413000,0x2de8),(0x416fa0,0x1220),
    (0x418060,0x150),(BitVec.ofNat 64 stk.bottom,stk.top-stk.bottom)] : List Range) at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  have limit : r.1.toNat + r.2 ≤ AddressSpace.userAddressLimit := by
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | skip
    dsimp only at rlo rhi ⊢
    rw [BitVec.toNat_ofNat] at rlo rhi ⊢
    have := Nat.mod_le stk.bottom (2^64)
    omega
  omega

end ProvableZdr.Llama2c.Main.Cleanup
