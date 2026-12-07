import ProvableZdr.Mallocng.Free.UnmapReturn
import ProvableZdr.Mallocng.ScratchDepth.FreeRuns

/-! Compose the bounded release with the munmap wrapper and the final errno store. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Range Regs ExecWithin)
open ProvableZdr.Llama2c.Musl.Mman.Unmap

theorem mapped_wrapper_bytes {c g s mi H v d r value o} (site : UnmapSite c g s mi H v d r)
    (hp : HeapPre c c.call.args c.call.mem freeScratch none) (mapped : g.maplen ≠ 0)
    (out : UnmapResult d r o value) : MappedFreeBytes c o.store := by
  obtain ⟨W,kb,small⟩ := site.ready.mappedFrame mapped
  have before := mapped_bytes_of_kept hp kb small
  have member : r ∈ c.H.regions := site.ready.rel.keeps.regions ▸ site.member
  intro x low off outside
  apply Eq.trans _ (before x low off outside)
  apply out.cm.bytes x low
  · intro changed
    exact off r (List.mem_append_left _ member) changed.2
  · intro w hw
    rw [site_writes site hp] at hw
    rcases List.mem_cons.mp hw with rfl | tail
    · have bound := outside (scratchBase c mappedFreeScratch,mappedFreeScratch) (by simp [ownWrites,scratch])
      intro hit
      apply bound
      exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (by change (c.call.rsp-112).toNat + 64 ≤ (c.call.rsp-112).toNat + 112; omega)⟩
    · obtain rfl := List.mem_singleton.mp tail
      exact outside _ (by simp [ownWrites,scratch])

theorem mapped_return_pages {Rule c g s mi H v d r o rs} (site : UnmapSite c g s mi H v d r)
    (hp : HeapPre c c.call.args c.call.mem freeScratch none) (mapped : g.maplen ≠ 0) (ptr : s.ptr = word c.call.args 7)
    (rule : HeapRuleAt c.call.mem.current Rule) (post : munmapDFSpec.post d o rs) :
    o.tag = some ⟨64,unmapPC⟩ ∧ ∃ final, ExecWithin image 10 (blk 35 Fn.__libc_free.b35 o.values o.store []) final ∧
      (mappedFreePagesSpec Rule).post c final rs := by
  obtain ⟨real,df⟩ := post
  obtain ⟨W,kb,pure⟩ := site.ready.frame
  have sys := hp.sys.of_kept kb
  obtain ⟨value,eff,mappings⟩ := wrapper_effect_pages site.target site.args site.pre sys (hp.inj.of_space kb.space) real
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
  have trace := munmap_trace (cur ▸ rule) real
  refine ⟨eff.ret.1.trans (congrArg (fun x => some (⟨64,x⟩ : Value)) site.ret),final,
    (ExecWithin.next func_free restore epilogue).mono (by change max 1 ((Fn.__libc_free.ir place___libc_free).counts 35).length + 6 ≤ 10; decide),?_⟩
  refine ⟨⟨mapped_post site hp ptr (cur ▸ trace) actual after back last flag,last ▸ mapped_wrapper_bytes site hp mapped actual⟩,?_⟩
  intro x
  rw [last]
  have space := (ProvableZdr.Llama2c.KeptBytes.store o.store (Musl.errnoSlotOf d.args d.mem) ((word o.values 13).setWidth 32)).space
  rw [space,← kb.space]
  exact mappings x

theorem mapped_return_small {Rule c g s mi H v d r o rs} (site : UnmapSite c g s mi H v d r)
    (hp : HeapPre c c.call.args c.call.mem freeScratch none) (mapped : g.maplen ≠ 0) (ptr : s.ptr = word c.call.args 7)
    (rule : HeapRuleAt c.call.mem.current Rule) (post : munmapDFSpec.post d o rs) :
    o.tag = some ⟨64,unmapPC⟩ ∧ ∃ final, ExecWithin image 10 (blk 35 Fn.__libc_free.b35 o.values o.store []) final ∧
      (mappedFreeSpec Rule).post c final rs := by
  obtain ⟨tag,final,run,good⟩ := mapped_return_pages site hp mapped ptr rule post
  exact ⟨tag,final,run,good.1⟩

end ProvableZdr.Mallocng.Free
