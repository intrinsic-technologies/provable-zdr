import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeLinked
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureWalk
import ProvableZdr.Mallocng.Free.Public

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Img

/-- The user PC of free is in its ten-function closure. A pending syscall
    stays at the kernel entry. Both exclude malloc, calloc and exit. -/
def FreeInteriorPC (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData)) : Prop :=
  ∀ {now x}, AllocatorInterior l instrs entry start stack now x →
    FreeReach.certificate.Location l.tid stack x ∧ FreeReach.ordinaryPC (atPrefix l now).RIP = true

theorem free_interiorPC (rule : KernelState × Decision → Prop) :
    AdmittedProperty "free" (freeSpec rule) FreeInteriorPC := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies
  have covered : FreeReach.certificate.InteriorPC l entry start stack :=
    FreeReach.certificate.ofContract (public_free_satisfies rule) (by decide) (by decide)
      (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
      (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
      l entry start stack c args t pre enter ag run only floor sockets zombies
  intro now x inside
  obtain ⟨location,pc⟩ := covered inside
  refine ⟨location,?_⟩
  cases location with
  | user actual _ => exact pc actual
  | pending _ _ _ atKernel => rw [inside.physical.2,atKernel]; exact FreeReach.kernelEntryOrdinary

end ProvableZdr.Mallocng.ScratchDepth.Interior
