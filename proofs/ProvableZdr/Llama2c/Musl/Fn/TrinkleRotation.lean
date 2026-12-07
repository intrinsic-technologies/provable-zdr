import ProvableZdr.Llama2c.Musl.Fn.TrinkleReturn
import ProvableZdr.Llama2c.Musl.Fn.SiftRotation

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

abbrev pathIndex := Sift.pathIndex

theorem pathIndex_eq {p : List Nat} {i : Nat} (hi : i<p.length) :
    pathIndex p i=p.reverse[i]'(by simpa only [List.length_reverse] using hi) := by
  simp [pathIndex,Sift.pathIndex,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hi : i<p.reverse.length)]

theorem pathIndex_mem {p : List Nat} {i : Nat} (hi : i<p.length) : pathIndex p i ∈ p := by
  rw [pathIndex_eq hi,←List.mem_reverse]; exact List.getElem_mem ..

theorem pathIndex_ne {p : List Nat} (unique : p.Nodup) {i j : Nat} (hi : i<p.length) (hj : j<p.length) (ne : i≠j) :
    pathIndex p i≠pathIndex p j := by
  rw [pathIndex_eq hi,pathIndex_eq hj]
  have reverse := (List.reverse_perm p).nodup_iff.mpr unique
  exact fun eq => ne (reverse.eq_of_getElem_eq (by simpa using hi) (by simpa using hj) eq)

theorem Trace.extendsPath {t u earlier trust path last out repair} (h : Trace t u earlier trust path last out repair) :
    ∃ prefix_, out=prefix_++path := by
  induction h with
  | stop why how => exact ⟨[],rfl⟩
  | @move _ prev _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p++[prev.root],by simpa only [List.append_assoc,List.singleton_append] using hp⟩

theorem pathSlot_addr (t : Table) (i : Nat) : t.sp+80+BitVec.ofNat 64 (8*i)=t.pathSlot i := by
  simp only [Table.pathSlot,BitVec.ofNat_mul,BitVec.shiftLeft_eq_mul_twoPow]
  rw [BitVec.mul_comm]; rfl

def TrinkleCall.rotationMem (c : TrinkleCall) (m : KernelData) := memStore m (c.table.sp-8) (0x4105e3 : BitVec 64)
def TrinkleCall.cycleCtx (c : TrinkleCall) (p : List Nat) (w : Regs) (m : KernelData) : CycleCtx :=
  ⟨⟨w,c.rotationMem m⟩,fun i => cell c.base (pathIndex p i)⟩

structure RotationArgs (c : TrinkleCall) (last : Tree) (p : List Nat) (v w : Regs) : Prop where
  width : word w 7=16
  ar : word w 6=c.table.sp+80
  count : ((word w 2).setWidth 32).toNat=p.length
  sp : word w 4=c.table.sp-8
  head : word w 3=cell c.base last.root
  rank : (word w 12).setWidth 32=BitVec.ofNat 32 last.rank
  savedWidth : word w 14=16
  df : w[22]=v[22]
  ctrl : savedControls w=savedControls v

set_option maxRecDepth 8192 in
theorem rotationCall (c : TrinkleCall) {last p mask v m} (live : AtTree c.table last mask p.length v)
    (count : Counted c.table m p.length) (layout : Layout c.table m) (small : p.length ≤ 22) :
    ∃ u w, StepsLe image 2 (block 21 Fn.trinkle.b21 v m []) (block 22 Fn.trinkle.b22 u m []) ∧
      (block 22 Fn.trinkle.b22 u m []).blockStep image = .ofOption
        (Thread.enterFn image "cycle" w (c.rotationMem m) [.call "trinkle" 23 (some ⟨64,0x4105e3⟩)]) ∧
      RotationArgs c last p v w := by
  have first : ∃ u, (block 21 Fn.trinkle.b21 v m []).blockStep image = .next (block 22 Fn.trinkle.b22 u m []) ∧
      word u 3=cell c.base last.root ∧ word u 4=c.table.sp ∧ word u 6=c.table.sp+80 ∧
      (word u 12).setWidth 32=BitVec.ofNat 32 last.rank ∧ u[22]=v[22] ∧ savedControls u=savedControls v := by
    rw [Thread.blockStep_enter lookup,Fn.trinkle.b21_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.trinkle.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,live.head,live.sp,congrArg (·+80) live.sp,live.rank,rfl,rfl⟩
  obtain ⟨u,step,head,sp,ar,rank,df,ctrl⟩ := first
  refine ⟨u,?_,StepsLe.blockAt lookup step (by decide),?called,?regs⟩
  case called =>
    rw [Thread.blockStep_enter lookup,Fn.trinkle.b22_eval]
    dsimp only
    have rsp : u[4].get 64=c.table.sp := sp
    rw [rsp]
    erw [ite_eq_left layout.width.read,ite_eq_left (layout.read .count),ite_eq_left (layout.write .pc)]
    have pc : place_trinkle.pc Fn.trinkle.code 124=0x4105e3 := rfl
    rw [pc,layout.width.load]
    change memLoad m (c.table.sp+60) 32=BitVec.ofNat 32 p.length at count
    rw [count]
    erw [Thread.transfer_call_fn]; rfl
  case regs =>
    refine ⟨rfl,ar,?_,rfl,head,rank,rfl,df,ctrl⟩
    change ((BitVec.setWidth 64 (BitVec.ofNat 32 p.length)).setWidth 32).toNat=p.length
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
    exact Nat.mod_eq_of_lt (by omega)

theorem rotationFrame {c m} (s : Stack c) (search : KeptBytes c.entryMem m c.table.writes) :
    KeptBytes c.mem (c.rotationMem m) [(c.bottom,1360)] := by
  have ⟨addr,n⟩ := s.scratchNat .pc
  apply (beforeEpilogue s search).extend (KeptBytes.store ..) (.head _) _ _ s.write.1
  · change c.bottom.toNat ≤ (c.table.range .pc).1.toNat; omega
  · change (c.table.range .pc).1.toNat+8 ≤ c.bottom.toNat+1360
    change (c.table.range .pc).1.toNat=c.bottom.toNat+304 at addr; omega

theorem Stack.rotationSP {c} (s : Stack c) : (c.table.sp-8).toNat=c.rsp.toNat-1056 := by
  have addr : c.table.sp-8=c.rsp-1056 := by change c.rsp-1048-8=_; bv_omega
  rw [addr]; exact rsp_sub_toNat (by have := s.low; omega : 1056 ≤ c.rsp.toNat)

theorem Stack.arrayNat {c} (s : Stack c) : (c.table.sp+80).toNat=c.rsp.toNat-968 := by
  have addr := localSlot c 80 121 (by decide)
  change c.table.sp+80=slot c.toCall (121 : Slot) at addr
  rw [addr,s.slotNat]; rfl

end ProvableZdr.Llama2c.Trinkle
