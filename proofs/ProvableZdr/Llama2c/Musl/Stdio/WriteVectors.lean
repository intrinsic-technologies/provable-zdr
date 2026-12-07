import ProvableZdr.Llama2c.Musl.Stdio.WriteFrame
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img StackWords

noncomputable abbrev select (c : Call) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  if pos c=base c then block 4 Fn.__stdio_write.b4 v m s else block 2 Fn.__stdio_write.b2 v m s

structure Packed (c : Call) (v : Regs) : Prop where
  sp : word v 4=c.rsp-104
  remaining : word v 14=buffered c+count c
  owner : word v 15=file c
  controls : savedControls v=savedControls c.args

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem arrange {c fd v} (h : Input c fd) (reg : Start c v) (s : List (Frame KernelData)) :
    ∃ w, (block 1 Fn.__stdio_write.b1 v (save c (saved c) c.mem) s).blockStep image=
      .next (select c w (prepared c) s) ∧ Packed c w := by
  obtain ⟨wpos,c1,c2,source,stream,owner,sp,controls⟩ := reg
  have off (i j : Nat) (num : i+8*j=104) :
      c.rsp-104+BitVec.ofNat 64 i=c.rsp-BitVec.ofNat 64 (8*j) := by
    have eq := congrArg (BitVec.ofNat 64) num
    rw [BitVec.ofNat_add] at eq; bv_omega
  have a := off 8 12 (by decide)
  have b := off 32 9 (by decide)
  have d := off 16 11 (by decide)
  have e := off 24 10 (by decide)
  have f := off 40 8 (by decide)
  change c.rsp-104+8=c.rsp-96 at a
  change c.rsp-104+32=c.rsp-72 at b
  change c.rsp-104+16=c.rsp-88 at d
  change c.rsp-104+24=c.rsp-80 at e
  change c.rsp-104+40=c.rsp-64 at f
  have baseVal := h.fieldKept (saved c++[(12,count c)]) 56 64 (by decide) (by decide)
  rw [save_append] at baseVal
  change memLoad (memStore (save c (saved c) c.mem) (c.rsp-96) (count c)) (file c+56) 64=base c at baseVal
  have rd := (save_kept c (saved c) c.mem).readable (h.access.readAt 56 8 (by decide) (by decide))
  have wr (i : Slot) (nz : i≠0) := (save_kept c (saved c) c.mem).writable (h.room.write i nz)
  rw [prepared,spills,save_append,Thread.blockStep_enter lookup,Fn.__stdio_write.b1_eval]
  dsimp only
  unfold word at sp wpos c1 c2 stream source
  rw [sp,wpos,c1,c2,stream,source]
  simp only [image_code,writable_memStore_iff,readable_memStore_iff,a,b,d,e,f]
  erw [ite_eq_left (wr 12 (by decide)),ite_eq_left rd,ite_eq_left (wr 9 (by decide)),
    ite_eq_left (wr 11 (by decide)),ite_eq_left (wr 10 (by decide)),ite_eq_left (wr 8 (by decide))]
  simp only [baseVal]
  simp only [Refine.subSpec_ZF,beq_iff_eq]
  by_cases empty : pos c=base c
  all_goals
    simp only [select]
    first | simp only [ite_eq_left empty] | simp only [ite_eq_right empty]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_write.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,sp,rfl,owner,controls⟩

def iovCount (c : Call) : Ptr := if pos c=base c then 1 else 2
def iovAddr (c : Call) : Ptr := if pos c=base c then c.rsp-72 else c.rsp-88

structure Loop (c : Call) (address n remain : Ptr) (v : Regs) : Prop where
  sp : word v 4=c.rsp-104
  n32 : word v 3=n
  n64 : word v 5=n
  nr : word v 12=20
  iov : word v 13=address
  remaining : word v 14=remain
  owner : word v 15=file c
  controls : savedControls v=savedControls c.args

theorem choose {c v} (reg : Packed c v) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 6 (select c v m s) (block 10 Fn.__stdio_write.b10 w m s) ∧
      Loop c (iovAddr c) (iovCount c) (buffered c+count c) w := by
  obtain ⟨sp,rem,owner,ctrl⟩ := reg
  have first : ∃ x, StepsLe image 3 (select c v m s) (block 3 Fn.__stdio_write.b3 x m s) ∧
      word x 3=iovCount c ∧ word x 13=iovAddr c ∧ Packed c x := by
    by_cases e : pos c=base c
    all_goals
      simp only [select,iovAddr,iovCount,e,↓reduceIte]
      first
      | have g : ∃ x, (block 4 Fn.__stdio_write.b4 v m s).blockStep image=.next (block 3 Fn.__stdio_write.b3 x m s) ∧
            word x 3=1 ∧ word x 13=c.rsp-72 ∧ Packed c x := by
          rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b4_eval]
          simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_write.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
          refine ⟨_,rfl,rfl,?_,sp,rem,owner,ctrl⟩; change word v 4+32=_; rw [sp]; bv_omega
        obtain ⟨x,go,live⟩ := g
        exact ⟨x,StepsLe.blockAt lookup go (by decide : max 1 (Fn.__stdio_write.counts 4).length≤3),live⟩
      | have g : ∃ x, (block 2 Fn.__stdio_write.b2 v m s).blockStep image=.next (block 3 Fn.__stdio_write.b3 x m s) ∧
            word x 3=2 ∧ word x 13=c.rsp-88 ∧ Packed c x := by
          rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b2_eval]
          simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_write.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
          refine ⟨_,rfl,rfl,?_,sp,rem,owner,ctrl⟩; change word v 4+16=_; rw [sp]; bv_omega
        obtain ⟨x,go,live⟩ := g
        exact ⟨x,StepsLe.blockAt lookup go (by decide : max 1 (Fn.__stdio_write.counts 2).length≤3),live⟩
  obtain ⟨x,g,n,ptr,live⟩ := first
  have second : ∃ w, (block 3 Fn.__stdio_write.b3 x m s).blockStep image=.next (block 10 Fn.__stdio_write.b10 w m s) ∧
      Loop c (iovAddr c) (iovCount c) (buffered c+count c) w := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b3_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_write.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,live.sp,n,?_,rfl,ptr,live.remaining,live.owner,live.controls⟩
    change ((word x 3).setWidth 32).signExtend 64 = _
    rw [n]; unfold iovCount; split <;> decide
  obtain ⟨w,k,lw⟩ := second
  exact ⟨w,g.trans (StepsLe.blockAt lookup k (by decide : max 1 (Fn.__stdio_write.counts 3).length≤3)),lw⟩

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
