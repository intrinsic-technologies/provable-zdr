import ProvableZdr.Mallocng.Public.Fresh
import ProvableZdr.Mallocng.AllocSlot.MapResume
import ProvableZdr.Mallocng.Free.UnmapEntry

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.Musl.Mman
open AllocSlot hiding blk

/-- The group-mmap entry predicate discharged by `group_map_input`. -/
def GroupMapInput : Prop := ∀ {c s rs v m}, HeapPre c c.call.args c.call.mem →
  Group65 c s rs (AllocSlot.blk 65 Fn.alloc_slot.b65 v m (slotFrames s)) →
  ∀ u, MmapCallRegs v u → MmapPre ⟨u,mmapCallMem v m⟩ u (mmapCallMem v m)

/-- The three kinds of writes before the group mmap preserve the thread
pointer and the kernel facts needed by the wrapper. -/
theorem group_map_input : GroupMapInput := by
  intro c s rs w z hp cut u entry
  cases cut with
  | @mk sc d v m H w z planned before issued large path regs req state counts plan =>
    have sp : word w 4 = word v 4 := congrArg (Value.get 64) (List.cons.inj regs).1
    have outer : word w 4 = c.call.rsp - 168 := by
      rw [sp,issued.sp,issued.input.rsp,BitVec.sub_sub]; rfl
    have push : word w 4-8 = c.call.rsp-176 := by rw [outer,BitVec.sub_sub]; rfl
    have len : word w 4+16 = c.call.rsp-152 := by rw [outer]; bv_omega
    have frame : Musl.wrapperFrame u mmapDepth = (c.call.rsp-240,64) := by
      refine Prod.ext ?_ rfl
      change word u 4-64=c.call.rsp-240
      rw [entry.rsp,push,BitVec.sub_sub]; rfl
    obtain ⟨f,hf,_,_,_,_,_,ctl⟩ := issued.input.source
    have last : word w 53=word v 53 := by
      simp only [mapCalleeRegs,List.cons.injEq,and_true] at regs
      exact congrArg (Value.get 64) regs.2.2.2.2.2.2.2.2
    have fs : word u 53=c.tp := (congrArg (Value.get 64) (entry.kept 53 (by decide) (by decide))).trans
      (last.trans ((congrArg Prod.fst (issued.control.trans (ctl.trans hf.ctl))).trans hp.fs))
    have rwSite : RecursiveSite H m (word w 4) := sp ▸ issued.site
    have put := (KeptBytes.store z (word w 4+16) (word w 10)).trans
      (KeptBytes.store _ (word w 4-8) (0x407130 : BitVec 64))
    have kept : KeptBytes m (mmapCallMem w z) _ := state.kept.trans put
    have sys := issued.memory.sys.of_kept kept
    have inj := issued.memory.inj.of_space kept.space
    have sub {i n : Nat} (h : n ≤ i) (j : i ≤ stackScratch) :
        Within (c.call.rsp-BitVec.ofNat 64 i,n) (scratchBase c,stackScratch+8) := by
      obtain ⟨a,b⟩ := stack_within hp h j
      exact ⟨a,Nat.le_trans b (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
    have same (p : ProvableZdr.Llama2c.Range) : Within p p := ⟨Nat.le_refl _,Nat.le_refl _⟩
    have apart {p : ProvableZdr.Llama2c.Range} {i n : Nat} (h : n≤i) (j : i≤stackScratch)
        (ht : NumDisjoint p (scratchBase c,stackScratch+8)) :
        NumDisjoint p (c.call.rsp-BitVec.ofNat 64 i,n) := NumDisjoint.within (same _) (sub h j) ht
    have low {i n : Nat} (h : n≤i) (j : i≤stackScratch) :
        (c.call.rsp-BitVec.ofNat 64 i).toNat+n≤Memory.userLimit :=
      Nat.le_trans (stack_within hp h j).2 hp.stack.2.1.1
    have err := issued.memory.errno.of_kept kept issued.memory.inj (by
      intro p mem
      change p ∈ [(ctxAddr,ctxSize),(word w 4+16,8),(word w 4-8,8)] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · exact ⟨issued.memory.inv.2.1.ctxRW.1.1,(hp.scratchApart _ (.head _)).1⟩
      · rw [len]; exact ⟨low (i:=152) (n:=8) (by decide) (by decide),apart (i:=152) (n:=8) (by decide) (by decide) hp.tlsApart.1⟩
      · rw [push]; exact ⟨low (i:=176) (n:=8) (by decide) (by decide),apart (i:=176) (n:=8) (by decide) (by decide) hp.tlsApart.1⟩)
    have slot := Free.slot_at err fs
    have t := err.1.1
    have e := err.2.2.1.1
    have ufs : NumDisjoint (c.tp,8) (errnoAddr c.tp,4) := by
      left; change c.tp.toNat + 8 ≤ (c.tp + BitVec.ofNat 64 52).toNat
      rw [toNat_add_small (by unfold Memory.userLimit at t; omega)]; omega
    have pos := rwSite.access (show (word w 4-8,8)∈recursiveWrites w by simp [recursiveWrites])
    have base : (word w 4-96).toNat=(word w 4).toNat-96 := ProvableZdr.Llama2c.rsp_sub_toNat rwSite.depth
    have addr : c.call.rsp-240=word w 4-72 := by rw [outer,BitVec.sub_sub]; rfl
    have span : (word w 4-72).toNat=(word w 4).toNat-72 :=
      ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by decide : 72≤96) rwSite.depth)
    have window : Within (c.call.rsp-240,64) (word w 4-96,128) := by
      rw [addr]; have depth := rwSite.depth
      change (word w 4-96).toNat≤(word w 4-72).toNat ∧ (word w 4-72).toNat+64≤(word w 4-96).toNat+128
      rw [base,span]; omega
    have ready : Musl.WrapperEntry image.code u (mmapCallMem w z) mmapDepth := by
      refine ⟨sys.ready,AM.code_low,?_,?_,?_,fun x y _ _ ne cell => inj x y trivial trivial ne cell,?_,?_,?_,?_,?_⟩
      · change Readable _ (word u 4) 8
        rw [entry.rsp]; exact kept.readable pos.1
      · change (memLoad _ (word u 4) 64).toNat < _
        rw [entry.rsp,mmapCallMem,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
          ((state.kept.writable pos.2).memStore _ _)]
        decide
      · rw [frame]; exact ⟨kept.writable (rwSite.wr.sub window.1 window.2),kept.readable (rwSite.rd.sub window.1 window.2)⟩
      · change Readable _ (word u 53) 8; rw [fs]; exact err.1
      · change Apart _ (word u 53) 8 _ _; rw [fs,frame]
        exact inj.apart t (low (i:=240) (n:=72) (by decide) (by decide))
          (apart (i:=240) (n:=72) (by decide) (by decide) hp.tlsApart.1)
      · rw [slot,←hp.code]; exact err.2.2.2
      · rw [slot,frame]; exact inj.apart e (low (i:=240) (n:=72) (by decide) (by decide))
          (apart (i:=240) (n:=72) (by decide) (by decide) hp.tlsApart.2)
      · change Apart _ (word u 53) 8 (Musl.errnoSlotOf u _) 4; rw [fs,slot]; exact inj.apart t e ufs
    obtain ⟨space,present,valid⟩ := sys.space
    refine ⟨⟨rfl,rfl⟩,ready,⟨space,present⟩,fun sp h => (Option.some.inj (h.symm.trans present)) ▸ valid,
      sys.allocated.mapped,Or.inl (congrArg _ entry.args),?_,?_,?_⟩
    · have off : word u 9=0 := congrArg LinuxUser.Syscalls.Memory.Mmap.Arguments.offset entry.args
      rw [off]; decide
    · rw [entry.args]; intro h; exact False.elim ((by decide : (0x22 : BitVec 64) ≠ 0x32) h)
    · rw [entry.args]; intro h; exact False.elim ((by decide : (0x22 : BitVec 64) ≠ 0x32) h)

end ProvableZdr.Mallocng.Malloc.Public
