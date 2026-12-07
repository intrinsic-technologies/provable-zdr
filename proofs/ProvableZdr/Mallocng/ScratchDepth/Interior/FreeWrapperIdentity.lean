import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeLinked
import ProvableZdr.Mallocng.ScratchDepth.Interior.WrapperJump
import ProvableZdr.Linux.Decode

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

namespace FreeReach

private def afterCount (f : Sym) := if f = "free" then 0 else blockCount f

private structure After (f : Sym) (e : Entry KernelData) : Prop where
  edges : ∀ b body, e.func.blocks b = some body → ClosureCertificate.targets afterCount f body = true
  pc : ∀ i, e.place.pc e.fn.code i ≠ 0x406127

private theorem afterChecked {f : Sym} (e : Entry KernelData)
    (past : ∀ b, afterCount f ≤ b → e.func.blocks b = none)
    (edges : ∀ b : Fin (afterCount f), (e.func.blocks b.val).all (ClosureCertificate.targets afterCount f) = true)
    (pc : (0 :: ProvableZdr.Linux.Decode.tableVals e.fn.code.offsets).all
        (fun k => e.place.base + BitVec.ofNat 64 k != 0x406127) = true) : After f e := by
  constructor
  · intro b body found
    have lt : b < afterCount f := by
      apply Nat.lt_of_not_ge; intro beyond; rw [past b beyond] at found; contradiction
    simpa only [found,Option.all_some] using edges ⟨b,lt⟩
  · intro i
    exact bne_iff_ne.mp (List.all_eq_true.mp pc _ (List.mem_cons.mpr (ProvableZdr.Linux.Decode.get_mem_vals _ i)))

local macro "after_link" found:ident sym:str fn:ident place:ident past:ident : tactic => `(tactic|
  (have lookup : image.entry $sym = some ⟨$fn,$place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn,$place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   cases Option.some.inj (lookup.symm.trans $found)
   exact afterChecked _ ($past _) (by decide +kernel) (by decide +kernel)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem afterLinked {f e} (mem : 0 < afterCount f) (found : image.entry f = some e) : After f e := by
  by_cases h : f = "__libc_free"
  · subst f; after_link found "__libc_free" Fn.__libc_free.fn place___libc_free Fn.__libc_free.blocks_past
  by_cases h : f = "get_meta"
  · subst f; after_link found "get_meta" Fn.get_meta.fn place_get_meta Fn.get_meta.blocks_past
  by_cases h : f = "nontrivial_free"
  · subst f; after_link found "nontrivial_free" Fn.nontrivial_free.fn place_nontrivial_free Fn.nontrivial_free.blocks_past
  by_cases h : f = "__unlock"
  · subst f; after_link found "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.blocks_past
  by_cases h : f = "__errno_location"
  · subst f; after_link found "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past
  by_cases h : f = "__munmap"
  · subst f; after_link found "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.blocks_past
  by_cases h : f = "__vm_wait"
  · subst f; after_link found "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.blocks_past
  by_cases h : f = "__syscall_ret"
  · subst f; after_link found "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past
  by_cases h : f = "__lock"
  · subst f; after_link found "__lock" Fn.__lock.fn place___lock Fn.__lock.blocks_past
  simp_all [afterCount,blockCount]

def afterWrapper : ClosureCertificate where
  count := afterCount
  userPC _ pc := pc ≠ 0x406127
  blocks mem found := (afterLinked mem found).edges
  addresses mem found := (afterLinked mem found).pc

end FreeReach

theorem free_wrapperIdentity (rule : KernelState × Decision → Prop) :
    AdmittedProperty "free" (freeSpec rule) (WrapperIdentity 0x406127) := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies
  have walked := admitted_walk (public_free_satisfies rule) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
    l entry start stack c args t pre enter ag run only floor sockets zombies
  intro now x inside same
  exact wrapperIdentity_of_walk walked ag run only enter
    (free_wrapperJump (C := FreeReach.afterWrapper) (by decide)) (fun _ h => h) (by decide) inside same

end ProvableZdr.Mallocng.ScratchDepth.Interior
