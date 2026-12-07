import ProvableZdr.Llama2c.Musl.Fn.TrinkleSift

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

private theorem longest_le (t : Sift.Table) (n L : Nat) (cap : ∀ i<n, (t.words i).length ≤ L) :
    t.longest n ≤ L := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.max_le.mpr ⟨ih (fun j lt => cap j (by omega)),cap i (by omega)⟩

def tailBound (L : Nat) := 21+22*(3*(7*L+30)+14)+(4+(Cycle.bound (Memcpy.bound 256) 16 22+1))+8
def trinkleBound (c : TrinkleCall) :=
  24+22*c.table.passBound+(2+(4+(Cycle.bound (Memcpy.bound 256) 16 22+1)))+14+tailBound c.maxLength

private theorem siftCost {c : TrinkleCall} (d : Data c) {u : Tree} (bound : u.endIdx ≤ c.root.endIdx) (v : Regs) (m : KernelData) :
    Sift.siftBound (c.siftCall u v m) ≤ tailBound c.maxLength := by
  let sc := c.siftCall u v m
  have cap : sc.table.longest u.endIdx ≤ c.maxLength := by
    apply longest_le
    intro i hi
    change (c.words (if i=u.root then c.root.root else i)).length ≤ _
    apply d.short
    split
    · exact c.root.root_inside.2
    · omega
  change 21+22*(3*(7*sc.table.longest u.endIdx+30)+14)+(4+(Cycle.bound (Memcpy.bound 256) 16 22+1))+8 ≤ _
  unfold tailBound; omega

theorem tailFrame {c : TrinkleCall} {u : Tree} {p q : List Nat} {w v m o last}
    (stk : Stack c) (d : Data c) (tail : TailArgs c u w v m) (bound : u.endIdx ≤ c.root.endIdx)
    (range : ∀ i ∈ p, u.root ≤ i ∧ i<c.root.endIdx) (rot : KeptBytes c.mem m (c.writes p))
    (tree : SortTree.Path u last q) (sift : KeptBytes m o ((c.siftCall u w m).writes 1328 q)) :
    KeptBytes c.mem o (c.writes (p++q)) := by
  let sc := c.siftCall u w m
  have frame := (KeptBytes.refl c.mem (c.writes (p++q))).absorb rot (by
    intro r member
    rcases List.mem_cons.mp member with rfl|mem
    · exact ⟨_,.head _,Nat.le_refl _,Nat.le_refl _,stk.write.1⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      exact ⟨_,.tail _ (List.mem_map.mpr ⟨i,List.mem_append_left _ hi,rfl⟩),Nat.le_refl _,Nat.le_refl _,(d.read i (range _ hi).2).1⟩)
  apply frame.absorb sift
  intro r hr
  change r ∈ sc.writes 1328 q at hr
  simp only [Sift.SiftCall.writes,List.mem_cons,List.mem_map,List.mem_range] at hr
  rcases hr with rfl|⟨i,hi,rfl⟩
  · have rsp : sc.rsp=c.rsp := tail.sp
    have bot : sc.bottom.toNat=c.rsp.toNat-1328 := by
      change (sc.rsp-1328).toNat=_; rw [rsp]; exact rsp_sub_toNat (by have := stk.low; omega : 1328 ≤ c.rsp.toNat)
    have := stk.bottomNat
    have := stk.low
    exact ⟨_,.head _,show c.bottom.toNat ≤ sc.bottom.toNat by omega,show sc.bottom.toNat+1328 ≤ c.bottom.toNat+1360 by omega,stk.write.1⟩
  · have where_ := Sift.path_inside tree hi
    have mem := pathIndex_mem hi
    exact ⟨_,.tail _ (List.mem_map.mpr ⟨_,List.mem_append_right _ mem,rfl⟩),Nat.le_refl _,Nat.le_refl _,
      (d.read _ (Nat.lt_of_lt_of_le where_.2 bound)).1⟩

inductive Result (c : TrinkleCall) (out : KernelData) : Prop where
  | direct : Trace c.table c.root c.earlier c.trust [c.root.root] c.root [c.root.root] false →
      KeptBytes c.mem out [(c.bottom,1360)] → Result c out
  | repaired {u last p q w mid} : Trace c.table c.root c.earlier c.trust [c.root.root] u p true →
      Rotated c p mid → KeptBytes c.mem mid (c.writes p) →
      SortTree.Path u last q → Sift.Descent (c.siftCall u w mid).table u last →
      (c.siftCall u w mid).rsp=c.rsp → Sift.Rotated (c.siftCall u w mid) q out → KeptBytes mid out ((c.siftCall u w mid).writes 1328 q) →
      KeptBytes c.mem out (c.writes (p++q)) → Result c out

def trinkleSpec : FnSpec KernelData where
  Ctx := TrinkleCall
  pre c v m := c.Holds v m ∧ Args c ∧ Stack c ∧ Data c ∧ Immutable c ∧ c.ret.toNat < Memory.userLimit ∧ c.args[22].get 1=0
  post c o := c.Returns o ∧ o.values[22]=c.args[22] ∧ Result c o.store

/-- Both reachable exits of musl trinkle, with the selected rotations and their
contents. The repair branch executes the original cycle and sift callees. -/
theorem within : SatisfiesWithin image "trinkle" trinkleSpec trinkleBound := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,a,s,d,imm,low,df⟩
  obtain ⟨start,g,u,mask,p,repair,v,m,entry,walk,run,live,count,tr,bound,unique,range,size,dir,ctrl⟩ :=
    toEpilogue c s d a
  cases repair with
  | false =>
    obtain ⟨_,tree,path⟩ := tr.noRepair
    obtain ⟨o,done_,ret,lastDF,store⟩ := directReturn c live.sp ctrl (Saved.afterSearch s run.frame) low
    refine ⟨start,o,entry,(walk.exec done_).mono (by unfold trinkleBound tailBound; omega),ret,lastDF.trans dir,.direct ?_ ?_⟩
    · simpa only [tree,path] using tr
    · rw [store]; exact beforeEpilogue s run.frame
  | true =>
    obtain ⟨added,append⟩ := tr.extendsPath
    have positive : 1 ≤ p.length := by rw [append,List.length_append]; simp
    obtain ⟨cw,mid,rotation,params,after,modified,content⟩ := rotate c s d live count positive size unique range
      (dir ▸ df) run.state run.frame
    have frame := afterRotation s d params size range run.frame modified
    have rotated := originalRotation s d params range run.frame content
    have reload := reloadAfterRotation s d params size range run.state run.frame modified
    obtain ⟨w,jump,tail⟩ := tailJump c reload after (after.ctrl.trans ctrl)
    let sc := c.siftCall u w mid.store
    have direction := tail.df.trans (after.df.trans dir)
    have ready := tailReady c s d imm a tail reload.saved low (direction ▸ df) bound range frame rotated tr
    obtain ⟨dst,o,siftEntry,siftRun,ret,siftDF,last,q,tree,descent,siftFrame,bytes⟩ := Sift.within_contents sc w mid.store ready
    rw [siftEntry] at jump
    have dispatch := StepsLe.blockAt lookup jump (by decide : max 1 (Fn.trinkle.counts 23).length ≤ 14)
    have sr := siftRun.mono (siftCost d bound w mid.store)
    have sp : sc.rsp=c.rsp := tail.sp
    have pc : sc.ret=c.ret := by change memLoad mid.store sc.rsp 64=_; rw [sp]; simpa [slot] using reload.saved.ret
    refine ⟨start,o,entry,(((walk.trans rotation).trans dispatch).exec sr).mono ?_,
      ⟨ret.1.trans (congrArg (fun x => some (⟨64,x⟩ : Value)) pc),ret.2.1.trans (congrArg (·+8) sp),tail.original.trans ret.2.2⟩,
      siftDF.trans direction,.repaired tr rotated frame tree descent sp bytes siftFrame (tailFrame s d tail bound range frame tree siftFrame)⟩
    unfold trinkleBound Cycle.bound Memcpy.bound
    omega

end ProvableZdr.Llama2c.Trinkle
