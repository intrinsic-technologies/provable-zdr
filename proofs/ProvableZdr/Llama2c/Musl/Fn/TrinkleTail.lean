import ProvableZdr.Llama2c.Musl.Fn.TrinkleFootprint
import ProvableZdr.Llama2c.Musl.Fn.SiftCall
import ProvableZdr.Llama2c.Img.Evals476

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

/-- The final block reloads three fixed locals before popping six ABI words. -/
structure Reload (c : TrinkleCall) (z : KernelData) : Prop where
  saved : Saved c z
  cmp : Readable z (c.table.sp+16) 8 ∧ memLoad z (c.table.sp+16) 64=0x40c08c
  ctx : Readable z (c.table.sp+24) 8 ∧ memLoad z (c.table.sp+24) 64=0x401560
  lp : Readable z (c.table.sp+32) 8 ∧ memLoad z (c.table.sp+32) 64=c.lp

theorem reloadAfterRotation {c : TrinkleCall} (s : Stack c) (d : Data c) {last p v w m z}
    (args : RotationArgs c last p v w) (size : p.length ≤ 22)
    (range : ∀ i ∈ p, last.root ≤ i ∧ i<c.root.endIdx) (state : State c.table m p)
    (search : KeptBytes c.entryMem m c.table.writes)
    (rotate : KeptBytes (c.rotationMem m) z (cycleWrites (c.cycleCtx p w m))) : Reload c z := by
  let cc := c.cycleCtx p w m
  have pre := rotationFrame s search
  have layout : Layout c.table (c.rotationMem m) := state.layout.keepAt (s:=.pc) (KeptBytes.store ..)
  have kept : KeptBytes c.entryMem (c.rotationMem m) c.table.writes :=
    Table.retain _ _ _ (initialLayout c s d).1 search (spots:=[.pc]) (KeptBytes.store ..)
  have saved := Saved.afterSearch s kept
  have base : cc.call.rsp-304=c.bottom := by
    change word w 4-304=_; rw [args.sp]; change c.rsp-1048-8-304=c.rsp-1360; bv_omega
  have ar : cc.ar=c.table.sp+80 := args.ar
  have n : cc.n=p.length := args.count
  have width : cc.width=16 := by change (word w 7).toNat=16; rw [args.width]; rfl
  have stable (i : Slot) (zone : i.val ≤ 6 ∨ (127 ≤ i.val ∧ i.val ≤ 129)) :
      memLoad z (slot c.toCall i) 64=memLoad (c.rotationMem m) (slot c.toCall i) 64 := by
    apply rotate.load_disj (AllInjective.of_space pre.space s.injective) (s.room.read i).1
    intro r member
    change r ∈ cycleWrites cc at member
    simp only [cycleWrites,List.mem_cons,List.mem_map,List.mem_range] at member
    have si := s.slotNat i; have inside := s.slotInside i; have lo := s.low
    have bn := s.bottomNat; have an := s.arrayNat; have limit := s.read.1
    rcases member with rfl | rfl | ⟨j,hj,rfl⟩
    · rw [base]; exact ⟨by change c.bottom.toNat+304 ≤ _; omega,
        Or.inr (by change c.bottom.toNat+304 ≤ (slot c.toCall i).toNat; omega)⟩
    · rw [ar,n]
      refine ⟨by change (c.table.sp+80).toNat+8*(p.length+1) ≤ Memory.userLimit; omega,?_⟩
      change (slot c.toCall i).toNat+8 ≤ (c.table.sp+80).toNat ∨
        (c.table.sp+80).toNat+8*(p.length+1) ≤ (slot c.toCall i).toNat
      omega
    · rw [n] at hj; rw [width]
      have hi := (range _ (pathIndex_mem hj)).2
      have dis : (cc.ptrs j).toNat+16 ≤ c.bottom.toNat ∨ c.bottom.toNat+1384 ≤ (cc.ptrs j).toNat := d.cellApart hi
      exact ⟨(d.read _ hi).1,show (slot c.toCall i).toNat+8 ≤ (cc.ptrs j).toNat ∨
        (cc.ptrs j).toNat+16 ≤ (slot c.toCall i).toNat by omega⟩
  have local_ (o : Nat) (i : Slot) {x : BitVec 64} (atSlot : o+8*i.val=1048)
      (zone : 127 ≤ i.val ∧ i.val ≤ 129) (h : Fixed c.table (c.rotationMem m) (c.table.sp+BitVec.ofNat 64 o) x) :
      Readable z (c.table.sp+BitVec.ofNat 64 o) 8 ∧ memLoad z (c.table.sp+BitVec.ofNat 64 o) 64=x := by
    refine ⟨rotate.readable h.read,Eq.trans ?_ h.load⟩
    rw [localSlot c o i atSlot]; exact stable i (Or.inr zone)
  exact ⟨⟨fun i hi => rotate.readable (saved.read i hi),fun i hi => (stable i (Or.inl hi)).trans (saved.value i hi)⟩,
    local_ 16 129 (by decide) (by decide) layout.cmp,local_ 24 128 (by decide) (by decide) layout.ctx,
    local_ 32 127 (by decide) (by decide) layout.lp⟩

def TrinkleCall.siftCall (c : TrinkleCall) (u : Tree) (w : Regs) (z : KernelData) : Sift.SiftCall :=
  ⟨⟨w,z⟩,c.base,u,fun i => c.words (if i=u.root then c.root.root else i)⟩

structure TailArgs (c : TrinkleCall) (u : Tree) (w v : Regs) (z : KernelData) : Prop where
  args : Sift.Args (c.siftCall u w z)
  sp : word w 4=c.rsp
  lp : word w 9=c.lp
  original : CalleeSavedKept c.args w
  df : w[22]=v[22]

set_option maxRecDepth 8192 in
theorem tailJump (c : TrinkleCall) {u v before z} (reload : Reload c z)
    (regs : AfterCycle c u before v) (ctrl : savedControls v=savedControls c.args) :
    ∃ w, (block 23 Fn.trinkle.b23 v z []).blockStep image = .ofOption (Thread.enterFn image "sift" w z []) ∧
      TailArgs c u w v z := by
  have rd (i : Slot) (hi : i.val ≤ 6) := reload.saved.read i hi
  have val (i : Slot) (hi : i.val ≤ 6) := reload.saved.value i hi
  have addr (k : Nat) (i : Slot) (eq : k+8*i.val=1048) :
      c.table.sp+BitVec.ofNat 64 k=slot c.toCall i := localSlot c k i eq
  have a6 : c.table.sp+1000=slot c.toCall (6 : Slot) := addr 1000 6 (by decide)
  have a5 : c.table.sp+1008=slot c.toCall (5 : Slot) := addr 1008 5 (by decide)
  have a4 : c.table.sp+1016=slot c.toCall (4 : Slot) := addr 1016 4 (by decide)
  have a3 : c.table.sp+1024=slot c.toCall (3 : Slot) := addr 1024 3 (by decide)
  have a2 : c.table.sp+1032=slot c.toCall (2 : Slot) := addr 1032 2 (by decide)
  have a1 : c.table.sp+1040=slot c.toCall (1 : Slot) := addr 1040 1 (by decide)
  have top : c.table.sp+1048=c.rsp := by change c.rsp-1048+1048=c.rsp; bv_omega
  have sp : v[4].get 64=c.table.sp := regs.sp
  rw [Thread.blockStep_enter lookup,Fn.trinkle.b23_eval]
  simp only [sp,a6,a5,a4,a3,a2,a1,rd _ (by decide : (6:Slot).val ≤ 6),rd _ (by decide : (5:Slot).val ≤ 6),
    rd _ (by decide : (4:Slot).val ≤ 6),rd _ (by decide : (3:Slot).val ≤ 6),
    rd _ (by decide : (2:Slot).val ≤ 6),rd _ (by decide : (1:Slot).val ≤ 6),
    reload.lp.1,reload.ctx.1,reload.cmp.1,reload.lp.2,reload.ctx.2,reload.cmp.2,↓reduceIte,
    Thread.transfer_jump_fn]
  refine ⟨_,rfl,⟨⟨regs.head,regs.width,rfl,rfl,?_⟩,top,rfl,?_,rfl⟩⟩
  · change (BitVec.setWidth 32 (BitVec.setWidth 64 ((word v 12).setWidth 32)))=_
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]; exact regs.rank
  · exact ⟨val 6 (by decide),val 5 (by decide),val 4 (by decide),val 3 (by decide),val 2 (by decide),val 1 (by decide),ctrl⟩

end ProvableZdr.Llama2c.Trinkle
