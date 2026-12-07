import ProvableZdr.Mallocng.ScratchDepth.Interior.DeferredExpiry
import ProvableZdr.Mallocng.ScratchDepth.Interior.KernelEdge

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

variable {img : Image KernelData} {G : Image.Instrs engineMachine img} {source actual : Thread KernelData}

theorem Shifted.boundary (h : Shifted source actual) {root s}
    (here : ThreadAt G root actual s) : ThreadAt G root source s := by
  obtain ⟨_,_,rfl⟩ := h
  exact here

theorem Shifted.member {layout : AllocatorLayout G} (h : Shifted source actual)
    (mem : layout.member actual.fn) : layout.member source.fn := by
  obtain ⟨_,_,rfl⟩ := h
  exact mem

theorem Shifted.reach {layout : AllocatorLayout G} (h : Shifted source actual)
    (reach : layout.reach actual.fn actual.label) : layout.reach source.fn source.label := by
  obtain ⟨_,_,rfl⟩ := h
  exact reach

theorem Shifted.permits {layout : AllocatorLayout G} (h : Shifted source actual)
    (live : Permits layout source) : Permits layout actual := by
  obtain ⟨_,_,rfl⟩ := h
  exact live

private theorem returns_after {a b} (hist : TimersExpired a b)
    {n cm} {body : Body KernelData n} (loc : ExpiryLocal cm body) {v : Values Value n} :
    ∀ o, body.eval (dialect cm) v a = .returned o → ∃ o', body.eval (dialect cm) v b = .returned o' := by
  induction hist with
  | refl => exact fun o ret => ⟨o,ret⟩
  | expire tm _ _ _ _ ih =>
    intro o ret
    exact ih _ (returned_expired loc ret _ _ _ tm)

/-- Expiring a timer before the outer RET preserves that RET's identity. -/
theorem Shifted.returned (h : Shifted source actual) {outer o}
    (loc : ExpiryLocal img.code source.cursor.body) (ret : ReturnThread img outer o source) :
    ∃ o', ReturnThread img outer o' actual := by
  obtain ⟨k,hist,rfl⟩ := h
  obtain ⟨F,fn,last,stack,finish⟩ := ret
  obtain ⟨o',out⟩ := returns_after hist loc o finish
  exact ⟨o',F,fn,last,stack,out⟩

theorem Shifted.syscall (h : Shifted source actual) {root s args k f F site cont stack}
    (atCursor : ThreadAt G root source s)
    (step : source.step img = .kernel args k (.block f site cont stack)) (siteOk : SysCall img f F site cont) :
    actual.step img = .kernel args actual.cursor.store (.block f site cont stack) := by
  obtain ⟨k',_,rfl⟩ := h
  exact syscall_store atCursor step siteOk k'

end ProvableZdr.Mallocng.ScratchDepth.Interior
