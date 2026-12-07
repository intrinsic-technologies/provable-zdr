import ProvableZdr.Mallocng.Public.DedicatedRelease
import ProvableZdr.Mallocng.Free.UnmapFrame
import ProvableZdr.Llama2c.Img.Evals199

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs Range word NumDisjoint savedControls StepsLe)
open ProvableZdr.Llama2c.Musl.Mman ProvableZdr.Llama2c.Musl.Mman.Unmap
open ProvableZdr.Llama2c.StackWords (slot)
open Free (changed off_range out_byte)

theorem dedicated_released_memory_at_depth {c H v d o zs} (hp : HeapPre c c.call.args c.call.mem)
    (h : PendingReturn c v d.mem H) (regs : UnmapRegs v d.args) (pre : MunmapPre d d.args d.mem)
    (post : munmapDFSpec.post d o zs) : ∃ J, ReturnState c o.values o.store J ∧ HeapFrameW c.H (ownWrites c ScratchDepth.dedicatedDepth) c.call.mem o.store J := by
  let r := pendingRegion c (word v 3)
  let mi := (word v 3,word v 12)
  have target (x) : ProvableZdr.Llama2c.Basic.Space.Outside (mi.1.toNat/4096) (LinuxUser.Syscalls.Memory.Range.pageCount mi.2) x ↔ ¬Free.InRegion r x := by
    change ProvableZdr.Llama2c.Basic.Space.Outside ((word v 3).toNat/4096) (LinuxUser.Syscalls.Memory.Range.pageCount (word v 12)) x ↔ _
    rw [h.len,dedicated_length_pages h.bounded]
    constructor
    · intro outside hit;exact ((h.placement.inside x).mpr hit) outside
    · intro miss;exact Classical.byContradiction fun inside => miss ((h.placement.inside x).mp inside)
  have args : munmapArgs d.args=⟨mi.1,mi.2⟩ := by unfold munmapArgs;rw [regs.ptr,regs.len]
  have old := h.caller
  obtain ⟨value,out,removed⟩ := rounded_wrapper_effect target args pre old.sys old.inj post.1
  obtain ⟨J,after,cover⟩ := release_choice old.inv.1 h.member rfl value
  have sp : word d.args 4=c.call.rsp-80 := by rw [regs.sp,h.rsp,BitVec.sub_sub];rfl
  have fs : word d.args 53=c.tp := (congrArg Prod.fst (regs.ctl.trans h.control)).trans hp.fs
  have writes : Free.wrapperWrites d=[(c.call.rsp-144,64),(errnoAddr c.tp,4)] := by
    rw [Free.wrapperWrites,Free.slot_at old.errno fs]
    have base : Musl.wrapperFrame d.args munmapDepth=(c.call.rsp-144,64) := by
      refine Prod.ext ?_ rfl;change word d.args 4-64=_;rw [sp,BitVec.sub_sub];rfl
    rw [base]
  have sub := stack_within (i:=144) (n:=64) hp (by decide) (by decide)
  have extend {w : Range} (sub : Within w (scratchBase c,stackScratch)) : Within w (scratchBase c,stackScratch+8) :=
    ⟨sub.1,Nat.le_trans sub.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  have same (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have stack := hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])
  have errno := hp.scratchApart (errnoAddr c.tp,4) (by simp [scratch])
  have inv := release_inv old.inv h.member out after pre.space (by
    intro f hf w hw; rw [writes] at hw
    rcases List.mem_cons.mp hw with rfl|rest
    · exact old.inv.1.layout.apart_fields (fun q hq => NumDisjoint.within (same _) sub (stack.2.2 q hq))
        (NumDisjoint.within (same _) sub stack.1.symm)
        (fun q hq => NumDisjoint.within (same _) (extend sub) (old.stackRegions q hq)) _ (after.fields ▸ hf)
    · obtain rfl := List.mem_singleton.mp rest
      exact old.inv.1.layout.apart_fields errno.2.2 errno.1.symm (fun q hq => (old.errnoRegions q hq).symm) _ (after.fields ▸ hf))
  have narrow := ScratchDepth.pre_at_depth hp (by decide : ScratchDepth.dedicatedDepth ≤ stackScratch)
  have tightSub := stack_within (i:=144) (n:=64) narrow (by decide) (by decide)
  have tight := ScratchDepth.released_frame h.frame out h.member cover (by
    intro x hit; exact Classical.byContradiction fun mapped => ((h.placement.inside x).mpr hit) (h.placement.outsideMapped mapped)) removed (by
    intro w hw;rw [writes] at hw;rcases List.mem_cons.mp hw with rfl|rest
    · exact ⟨_,by simp [ownWrites,scratch],tightSub⟩
    · obtain rfl := List.mem_singleton.mp rest;exact ⟨_,by simp [ownWrites,scratch],same _⟩)
  have frame := ScratchDepth.widen_frame tight hp.stack.1 (by decide)
  have fields {a : Range} (stackOff : NumDisjoint a (c.call.rsp-144,64)) (errnoOff : NumDisjoint a (errnoAddr c.tp,4)) :
      ∀ i<a.2,OutsideAll (Free.wrapperWrites d) (a.1.toNat+i) := by
    apply out_byte; rw [writes];intro b hb
    rcases List.mem_cons.mp hb with rfl|rest
    · exact stackOff
    · obtain rfl := List.mem_singleton.mp rest;exact errnoOff
  have safe {a : Range} (off : NumDisjoint r.range a) := off_range (v:=value) (fun _ => off)
  have oldErr := old.errno
  have tlsSafe := safe ((old.tlsRegions r h.member).symm)
  have errSafe := safe ((old.errnoRegions r h.member).symm)
  have err : ErrnoOk c.E o.store c.tp := ⟨AM.cm_readable out.cm oldErr.1 tlsSafe,
    (AM.cm_load out.cm oldErr.1.1 tlsSafe
      (fields (NumDisjoint.within (same _) (extend sub) hp.tlsApart.1) (Free.self_apart oldErr))).trans oldErr.2.1,
    AM.cm_readable out.cm oldErr.2.2.1 errSafe, AM.writable_through out.cm oldErr.2.2.2 errSafe
      (fun b hb ch => old.inv.1.regionsCode r h.member b hb ch.2)⟩
  have depth := hp.stack.1
  have saves : AllocSlot.SavedWords c.call o.store := by
    have extra (i : Fin 7) := NumDisjoint.within (same _) (saved_within hp i) (old.stackRegions r h.member)
    refine ⟨fun i => AM.cm_readable out.cm (old.saves.rd i) (safe (extra i)),?_⟩
    intro i
    apply Eq.trans _ (old.saves.val i)
    apply AM.cm_load out.cm (old.saves.rd i).1 (safe (extra i))
    apply fields _ (NumDisjoint.within (saved_within hp i) (same _) hp.tlsApart.2.symm)
    right
    change (c.call.rsp-144).toNat+64≤(slot c.call i).toNat
    have a : (c.call.rsp-144).toNat=c.call.rsp.toNat-144 := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by decide : 144≤stackScratch) depth)
    have n := i.isLt
    rw [a,slot,ProvableZdr.Llama2c.rsp_sub_toNat (by unfold stackScratch at depth;omega : 8*i.val≤c.call.rsp.toNat)]
    unfold stackScratch at depth; omega
  have byte {a : Range} (low : a.1.toNat+a.2≤Memory.userLimit) (off : value=0 → NumDisjoint r.range a)
      (stk : NumDisjoint a (c.call.rsp-144,64)) (er : NumDisjoint a (errnoAddr c.tp,4)) {i} (hi : i<a.2) :
      memByte o.store (a.1+BitVec.ofNat 64 i)=memByte d.mem (a.1+BitVec.ofNat 64 i) := by
    have pos := ProvableZdr.Llama2c.Basic.Space.offset_toNat low hi
    exact out.cm.bytes _ (by rw [pos];omega) (pos ▸ off_range off i hi) (pos ▸ fields stk er i hi)
  have keep : BytesKept c.call.mem o.store c.keep := by
    intro a ha i hi;apply Eq.trans _ (old.keep a ha i hi)
    apply byte (hp.keepMapped a ha).1 (fun _ => (keepRange_apart ((old.anchors a ha).1 r h.member)).symm) _ _ hi
    · exact NumDisjoint.within (same _) sub ((hp.keepApart a ha).2.2 _ (by simp [scratch]))
    · exact (hp.keepApart a ha).2.2 _ (by simp [scratch])
  have users : BytesKept c.call.mem o.store c.H.allocs := by
    intro a ha i hi;apply Eq.trans _ (old.users a ha i hi)
    have member : a∈J.allocs := after.allocs.trans old.allocs ▸ ha
    obtain ⟨q,hq,_,lo,high⟩ := after.wf.allocsGroup a member
    have inside : Within a q.range := ⟨lo,high⟩
    apply byte (Nat.le_trans high (after.wf.regionsLow q hq))
      (fun z => NumDisjoint.within (same _) inside (after.off q hq z)) _ _ hi
    · exact NumDisjoint.within inside (extend sub) (old.stackRegions q (after.subset q hq))
    · exact NumDisjoint.within inside (same _) (old.errnoRegions q (after.subset q hq)).symm
  have rsp := out.ret.2.1
  change word o.values 4=word d.args 4+8 at rsp
  refine ⟨J,⟨⟨inv,out.inj,err,out.inv,frame,keep,users,after.allocs.trans old.allocs,after.base.trans old.base,?_,saves⟩,
    by rw [rsp,sp];bv_omega,out.ret.2.2.2.2.2.2.2.2.trans (regs.ctl.trans h.control),?_,⟨after.charge ▸ h.pages,?_⟩⟩,tight⟩
  · intro a ha;exact ⟨fun q hq => (old.anchors a ha).1 q (after.subset q hq),
      AM.cm_readable out.cm (old.anchors a ha).2 (safe ((old.anchors a ha).1 r h.member).symm)⟩
  · rw [post.2,regs.df,h.df]
  · intro zero;rw [after.ctx,h.init] at zero;contradiction

theorem dedicated_released_memory {c H v d o zs} (hp : HeapPre c c.call.args c.call.mem)
    (h : PendingReturn c v d.mem H) (regs : UnmapRegs v d.args) (pre : MunmapPre d d.args d.mem)
    (post : munmapDFSpec.post d o zs) : ∃ J, ReturnState c o.values o.store J := by
  obtain ⟨J,state,_⟩ := dedicated_released_memory_at_depth hp h regs pre post
  exact ⟨J,state⟩

theorem dedicated_unmapped_at_depth : PureEdge Ready39 (FooterAt ScratchDepth.dedicatedDepth) 4 := by
  intro c s rs t hp h
  cases h with
  | @mk before after t d args m o start call ctx pre post trace =>
    obtain ⟨rfl,v,J,state,regs⟩ := ctx
    obtain ⟨J,returned,tight⟩ := dedicated_released_memory_at_depth hp state regs pre post
    have tail : ∃ w, (blk 39 Fn.__libc_malloc_impl.b39 o.values o.store s).blockStep image =
      .next (blk 23 Fn.__libc_malloc_impl.b23 w o.store s) ∧ word w 4=word o.values 4 ∧
      savedControls w=savedControls o.values ∧ w[22]=o.values[22] := by
      rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b39_eval]
      refine ⟨?_,?jump,?_,?_,?_⟩
      case jump => malloc_jump
      all_goals rfl
    obtain ⟨w,step,sp,ctl,df⟩ := tail
    exact ⟨_,StepsLe.blockAt func_malloc step (by decide),
      .failed ⟨returned.toMemoryState,sp.trans returned.rsp,ctl.trans returned.controls,df ▸ returned.df,returned.budget⟩ tight trace⟩

theorem dedicated_unmapped : PureEdge Ready39 Footer 4 :=
  ScratchDepth.pure_footer_forget dedicated_unmapped_at_depth

end ProvableZdr.Mallocng.Malloc.Public
