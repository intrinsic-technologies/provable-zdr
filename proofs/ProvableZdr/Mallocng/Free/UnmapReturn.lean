import ProvableZdr.Mallocng.DestructiveRequest
import ProvableZdr.Mallocng.Free.UnmapPost

/-! Restore errno, pop the saved registers, and return with the observed syscall trace. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Range Regs ExecWithin)
open ProvableZdr.Llama2c.Musl.Mman.Unmap

/-- The selected region gives the rounded request interval even on errno. -/
theorem UnmapSite.siteReplies {c g s mi H v d r o rs} (site : UnmapSite c g s mi H v d r)
    (post : munmapSpec.post d o rs) : ∀ a ∈ rs, SiteReply c.E d.mem.current a := by
  apply munmap_siteReplies _ post
  intro w hw x lo hi
  have p := congrArg LinuxUser.Syscalls.Memory.Munmap.Arguments.address site.args
  have n := congrArg LinuxUser.Syscalls.Memory.Munmap.Arguments.length site.args
  change word d.args 7 = mi.1 at p
  change word d.args 6 = mi.2 at n
  unfold UKeeps
  rw [p,n]
  exact (site.target.outside x).mpr
    (off_of_apart (site.ready.inv.1.regionsForeign r site.member w hw) ⟨lo,hi⟩)

theorem mapped_return_of_site {Rule c g s mi H v d r o rs} (site : UnmapSite c g s mi H v d r)
    (hp : HeapPre c c.call.args c.call.mem freeScratch none) (ptr : s.ptr = word c.call.args 7)
    (rule : ∀ a, SiteReply c.E c.call.mem.current a → Rule a) (post : munmapDFSpec.post d o rs) :
    o.tag = some ⟨64,unmapPC⟩ ∧ ∃ final, ExecWithin image 10 (blk 35 Fn.__libc_free.b35 o.values o.store []) final ∧
      (freeSpec Rule).post c final rs := by
  obtain ⟨real,df⟩ := post
  obtain ⟨W,kb,pure⟩ := site.ready.frame
  have sys := hp.sys.of_kept kb
  obtain ⟨value,eff⟩ := wrapper_effect site.target site.args site.pre sys (hp.inj.of_space kb.space) real
  obtain ⟨J,after⟩ := after_release site.ready.inv.1 site.member site.erased value
  have slot := site_slot site hp
  have keep := eff.ret.2.2
  have err : word o.values 12 = Musl.errnoSlotOf d.args d.mem := (keep.2.2.1.trans site.errno).trans slot.symm
  have wr := (returned_words site hp eff).1.2.2.2
  rw [hp.code,← slot] at wr
  obtain ⟨w,restore,wsp,wregs⟩ := b35_restore o.values o.store [] (err ▸ wr)
  rw [err] at restore
  have actual := restored_effect eff ((word o.values 13).setWidth 32) wr
  have regs : ReturnRegs o.values = ReturnRegs c.call.args := by
    apply Eq.trans _ site.regs
    exact Prod.ext keep.2.2.2.2.1 (Prod.ext keep.2.2.2.2.2.1 (Prod.ext keep.2.2.2.2.2.2 df))
  have sp : word w 4 = c.call.rsp - 40 := by
    change w[4].get 64 = _; rw [wsp]; change word o.values 4 = _; rw [eff.ret.2.1]
    change word d.args 4 + 8 = _; rw [site.sp]; unfold childSP; bv_omega
  obtain ⟨final,epilogue,back,last,flag⟩ := restored_return (returned_words site hp actual).2 hp.ret sp (wregs.trans regs)
  obtain ⟨b,hb⟩ := kb.eq
  have cur : d.mem.current = c.call.mem.current := by rw [hb]
  have sites := cur ▸ site.siteReplies real
  have trace : HeapTrace c.call.mem.current Rule rs :=
    ⟨fun a ha => (sites a ha).1, fun a ha => rule a (sites a ha)⟩
  refine ⟨eff.ret.1.trans (congrArg (fun x => some (⟨64,x⟩ : Value)) site.ret),final,
    (ExecWithin.next func_free restore epilogue).mono (by change max 1 ((Fn.__libc_free.ir place___libc_free).counts 35).length + 6 ≤ 10; decide),?_⟩
  exact mapped_post site hp ptr trace actual after back last flag

theorem mapped_return {Rule c g s mi H v d r o rs} (site : UnmapSite c g s mi H v d r)
    (hp : HeapPre c c.call.args c.call.mem freeScratch none) (ptr : s.ptr = word c.call.args 7)
    (rule : HeapRuleAt c.call.mem.current Rule) (post : munmapDFSpec.post d o rs) :
    o.tag = some ⟨64,unmapPC⟩ ∧ ∃ final, ExecWithin image 10 (blk 35 Fn.__libc_free.b35 o.values o.store []) final ∧
      (freeSpec Rule).post c final rs :=
  mapped_return_of_site site hp ptr (fun a h => rule a h.1) post

end ProvableZdr.Mallocng.Free
