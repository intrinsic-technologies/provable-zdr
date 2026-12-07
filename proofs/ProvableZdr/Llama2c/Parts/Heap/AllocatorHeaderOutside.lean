import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Mallocng.ScratchDepth.Interior.DestructiveRequest

namespace ProvableZdr.Llama2c.Parts.Heap

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat ScratchDepth.Interior

private theorem sitePending {l : Launch} {entry : List Decision} {start : State Img.image} {stack c t} (site : ChatCallSite)
    (pre : site.spec.pre (site.ctx c) c.call.args start.machine.external)
    (enter : Thread.enterFn Img.image site.fn c.call.args start.machine.external stack = some t)
    (ag : Agrees Img.instrs.lifting start) (run : Running start l.tid t)
    (phys : Llama2c.ChatLoop.ChatPhysInv l start.machine) (floor : 0x401100 ≤ (reg start.machine .rsp).toNat) :
    PendingRequests c.E l entry start stack := by
  cases site <;> first
    | exact pendingRequests_of_contract (public_malloc_sites_of_impl (Malloc.Public.malloc_satisfies_sites replyRule))
        (by decide) (c := c) (start := start) (selected := c.call.mem.current) (Rule := replyRule) pre enter ag run phys.only floor pre.1.sys.ready.quiet pre.1.sys.ready.kvm
        phys.kernel.socketAbsent phys.noExternalZombie (fun _ _ p => p.1) (fun _ _ h => h.elim)
    | exact pendingRequests_of_contract (public_free_satisfies_sites replyRule)
        (by decide) (c := c) (start := start) (selected := c.call.mem.current) (Rule := replyRule) pre enter ag run phys.only floor pre.1.sys.ready.quiet pre.1.sys.ready.kvm
        phys.kernel.socketAbsent phys.noExternalZombie (fun _ _ p => p.1) (fun _ _ h => h.elim)

/-- The selected unmap region excludes every foreign byte. The
    allocator's fixed guard mapping begins above the ELF header page. -/
theorem allocatorHeaderOutside {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) : AllocatorHeaderOutside l ds := by
  intro r q x task e admitted inside found phase
  obtain ⟨t,enter,run⟩ := admitted.entered
  have safe := sitePending r.site admitted.pre enter admitted.agrees run admitted.phys admitted.floor
    inside found phase
  dsimp only
  intro destructive
  rcases destructive with unmap | ⟨mmap,fixed⟩
  · rw [admitted.env] at safe
    exact safe.unmap unmap (0x400000,0x190) List.mem_cons_self 0x400000 (by decide) (by decide)
  · have lower := safe.fixed mmap fixed
    left
    change 1024 < (Engine.syscallArguments e.context).arg1.toNat / 4096
    omega

end ProvableZdr.Llama2c.Parts.Heap
