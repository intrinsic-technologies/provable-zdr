import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeReach
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureCertificate

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

namespace FreeReach

private structure Linked (f : Sym) (e : Entry KernelData) : Prop where
  blocks : ∀ b body, e.func.blocks b = some body → targets f body = true
  addresses : ∀ i, ordinaryPC (e.place.pc e.fn.code i) = true

local macro "link_free_body" found:ident sym:str fn:ident place:ident blocks:ident addresses:ident : tactic => `(tactic|
  (have lookup : image.entry $sym = some ⟨$fn,$place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn,$place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   cases Option.some.inj (lookup.symm.trans $found)
   exact ⟨fun _ _ h => $blocks h,$addresses⟩))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem linked {f : Sym} (mem : 0 < blockCount f) {e} (found : image.entry f = some e) : Linked f e := by
  by_cases eqn : f = "free"
  · subst f; link_free_body found "free" Fn.free.fn place_free inFree pcFree
  by_cases eqn : f = "__libc_free"
  · subst f; link_free_body found "__libc_free" Fn.__libc_free.fn place___libc_free inLibcFree pcLibcFree
  by_cases eqn : f = "get_meta"
  · subst f; link_free_body found "get_meta" Fn.get_meta.fn place_get_meta inGetMeta pcGetMeta
  by_cases eqn : f = "nontrivial_free"
  · subst f; link_free_body found "nontrivial_free" Fn.nontrivial_free.fn place_nontrivial_free inNontrivialFree pcNontrivialFree
  by_cases eqn : f = "__unlock"
  · subst f; link_free_body found "__unlock" Fn.__unlock.fn place___unlock inUnlock pcUnlock
  by_cases eqn : f = "__errno_location"
  · subst f; link_free_body found "__errno_location" Fn.__errno_location.fn place___errno_location inErrnoLocation pcErrnoLocation
  by_cases eqn : f = "__munmap"
  · subst f; link_free_body found "__munmap" Fn.__munmap.fn place___munmap inMunmap pcMunmap
  by_cases eqn : f = "__vm_wait"
  · subst f; link_free_body found "__vm_wait" Fn.__vm_wait.fn place___vm_wait inVmWait pcVmWait
  by_cases eqn : f = "__syscall_ret"
  · subst f; link_free_body found "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret inSyscallRet pcSyscallRet
  by_cases eqn : f = "__lock"
  · subst f; link_free_body found "__lock" Fn.__lock.fn place___lock inLock pcLock
  simp_all [blockCount]

private theorem sameTargets {f n} (body : Body KernelData n) :
    ClosureCertificate.targets blockCount f body = targets f body := by
  induction body with
  | letOp _ _ _ ih => exact ih
  | terminate term => cases term <;> rfl

def certificate : ClosureCertificate where
  count := blockCount
  userPC _ pc := ordinaryPC pc = true
  blocks member found b body registered := (sameTargets body).trans ((linked member found).blocks b body registered)
  addresses member found := (linked member found).addresses

end FreeReach
end ProvableZdr.Mallocng.ScratchDepth.Interior
