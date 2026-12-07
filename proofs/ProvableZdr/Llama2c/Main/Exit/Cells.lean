import ProvableZdr.Llama2c.Main.Exit.Ready
import ProvableZdr.Llama2c.ReadCheckpoint.ExitLayout
import ProvableZdr.Llama2c.Calls.Code

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete
open Llama2c.Calls

/-- The exit lock and destructor flag lie on the writable page containing
musl's open-FILE list head, above the executable image. -/
private theorem writableCell {m : KernelData} (injective : AllInjective m)
    (head : Writable Img.code m 0x4177c0 8) (a : BitVec 64) (n : Nat)
    (low : 0x417000 ≤ a.toNat) (high : a.toNat + n ≤ 0x418000) :
    Writable Img.code m a n := by
  have user : a.toNat + n ≤ Memory.userLimit := Nat.le_trans high (by decide)
  obtain ⟨page, mapped, perm⟩ := head.2.1 0 (by decide)
  refine ⟨user, ?_, ?_⟩
  · intro i hi
    refine ⟨page, ?_, perm⟩
    change (Memory.space m).mapping? ((a.toNat + i) / 4096) = some page
    change (Memory.space m).mapping? 0x417 = some page at mapped
    have idx : (a.toNat + i) / 4096 = 0x417 := by omega
    rwa [idx]
  · intro x hx
    have codeEnd := (code_bounds x hx).2
    apply injective.apart (Nat.succ_le_of_lt (code_low x hx)) user
    left
    change x.1.toNat + 1 ≤ a.toNat
    omega

/-- Native shutdown admission from the reached words and the writable FILE
list page, also when the list still contains a short-read FILE. -/
theorem cellsOfWords {l : Launch} {m : KernelData} (reads : Composition.CallLegs.ExitReads m)
    (tidValue : memLoad m 0x4180a8 32 = BitVec.ofNat 32 l.tid.val) (current : m.current=some l.tid)
    (injective : AllInjective m) (head : Writable Img.code m 0x4177c0 8)
    (ready : LinuxUserProofs.VM.ExitReady m l.tid) : Llama2c.ReadCheckpoint.ExitCells m := by
  have edit := writableCell injective head
  have lock := Llama2c.ReadCheckpoint.exitLockAddress
  have limit : l.tid.val < 2^32 := by
    have bound := l.ok.child.2.1
    unfold pidMaxLimit at bound
    omega
  refine ⟨⟨⟨reads.fini.1, ?_⟩, reads.weak, reads.flag, ?_⟩, ?_, ⟨reads.tid, ?_⟩, ?_⟩
  · exact reads.fini.2.trans (by decide +kernel)
  · exact edit 0x417320 1 (by decide) (by decide)
  · rw [lock]
    exact ⟨reads.lock.1, edit _ 4 (by decide) (by decide), reads.lock.2⟩
  · intro zero
    have tidZero := congrArg BitVec.toNat (tidValue.symm.trans zero)
    change l.tid.val % (2^32) = 0 at tidZero
    rw [Nat.mod_eq_of_lt limit] at tidZero
    have child := l.ok.child.1
    omega
  · intro t selected
    exact Option.some.inj (selected.1.symm.trans current) ▸ ready

/-- The five physical shutdown observations and the reached permissions give
the entry cells used by the native exit implementation. -/
theorem cellsAtCut {l : Launch} {s : KernelState}
    (here : Here Concrete.carry l .exit s) : Llama2c.ReadCheckpoint.ExitCells s.external := by
  obtain ⟨ds, H, _, rfl, cut⟩ := here.2.1
  let s := atPrefix l ds
  have resources : Llama2c.Main.Cleanup.Resources l s (reg s .rsp - 968) := cut.extra
  have reads := cut.shutdown
  exact cellsOfWords (l:=l) reads (cut.tid (by decide)) here.1.1.current resources.window.injective
    cut.files.listHead.2 (kernelReady cut.kernel)

end ProvableZdr.Llama2c.Main.Exit
