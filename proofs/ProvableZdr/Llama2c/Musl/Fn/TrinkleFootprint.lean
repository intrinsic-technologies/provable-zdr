import ProvableZdr.Llama2c.Musl.Fn.TrinkleCycle

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

def TrinkleCall.writes (c : TrinkleCall) (p : List Nat) :=
  (c.bottom,1360) :: p.map fun i => (cell c.base i,16)

theorem afterRotation {c : TrinkleCall} (s : Stack c) (d : Data c) {last p v w m z}
    (args : RotationArgs c last p v w) (size : p.length ≤ 22)
    (range : ∀ i ∈ p, last.root ≤ i ∧ i < c.root.endIdx) (search : KeptBytes c.entryMem m c.table.writes)
    (rotate : KeptBytes (c.rotationMem m) z (cycleWrites (c.cycleCtx p w m))) : KeptBytes c.mem z (c.writes p) := by
  let cc := c.cycleCtx p w m
  have before := (KeptBytes.refl c.mem (c.writes p)).absorb (rotationFrame s search) (by
    intro r hr; rw [List.mem_singleton] at hr; subst r
    exact ⟨_,.head _,Nat.le_refl _,Nat.le_refl _,s.write.1⟩)
  have base : cc.call.rsp-304=c.bottom := by
    change word w 4-304=_; rw [args.sp]; change c.rsp-1048-8-304=c.rsp-1360; bv_omega
  have ar : cc.ar=c.table.sp+80 := args.ar
  have n : cc.n=p.length := args.count
  have width : cc.width=16 := by change (word w 7).toNat=16; rw [args.width]; rfl
  apply before.absorb rotate
  intro r member
  change r ∈ cycleWrites cc at member
  simp only [cycleWrites,List.mem_cons,List.mem_map,List.mem_range] at member
  rcases member with rfl | rfl | ⟨i,hi,rfl⟩
  · rw [base]; exact ⟨_,.head _,Nat.le_refl _,by dsimp only; omega,s.write.1⟩
  · rw [ar,n]; have lo := s.low
    refine ⟨_,.head _,?_,?_,s.write.1⟩ <;> dsimp only <;> rw [s.arrayNat,s.bottomNat] <;> omega
  · rw [n] at hi
    have mem := pathIndex_mem hi
    have present : (cc.ptrs i,16) ∈ c.writes p := .tail _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
    rw [width]; exact ⟨_,present,Nat.le_refl _,Nat.le_refl _,(d.read _ (range _ mem).2).1⟩

def Rotated (c : TrinkleCall) (p : List Nat) (m : KernelData) : Prop :=
  ∀ i < p.length, ∀ j < 16, memByte m (cell c.base (pathIndex p i)+BitVec.ofNat 64 j) =
    memByte c.mem (cell c.base (pathIndex p (if i+1<p.length then i+1 else 0))+BitVec.ofNat 64 j)

theorem originalRotation {c : TrinkleCall} (s : Stack c) (d : Data c) {last p v w m z}
    (a : RotationArgs c last p v w) (range : ∀ i ∈ p, last.root ≤ i ∧ i < c.root.endIdx)
    (search : KeptBytes c.entryMem m c.table.writes) (content : Cycle.Records (c.cycleCtx p w m) z p.length) :
    Rotated c p z := by
  let cc := c.cycleCtx p w m
  have n : cc.n=p.length := a.count
  have width : cc.width=16 := by change (word w 7).toNat=16; rw [a.width]; rfl
  intro i hi j hj
  have src : (if i+1<p.length then i+1 else 0) < p.length := by split <;> omega
  have ix := (range _ (pathIndex_mem src)).2
  let ptr := cell c.base (pathIndex p (if i+1<p.length then i+1 else 0))
  have lim : ptr.toNat+16 ≤ Memory.userLimit := (d.read _ ix).1
  have addr := toNat_add_ofNat lim hj
  have eq := content i (n ▸ hi) j (width ▸ hj)
  change Cycle.recordByte cc z i j = Cycle.recordByte cc cc.call.mem (if i<p.length then Cycle.nextIndex cc i else i) j at eq
  rw [ite_eq_left hi,Cycle.nextIndex,n] at eq
  apply eq.trans
  change memByte (c.rotationMem m) (ptr+BitVec.ofNat 64 j)=_
  apply (rotationFrame s search).bytes _ (by omega)
  intro r hr; rw [List.mem_singleton] at hr; subst r
  have dis : ptr.toNat+16 ≤ c.bottom.toNat ∨ c.bottom.toNat+1384 ≤ ptr.toNat := d.cellApart ix
  apply s.injective.apart (by omega) s.write.1
  change (ptr+BitVec.ofNat 64 j).toNat+1 ≤ c.bottom.toNat ∨ c.bottom.toNat+1360 ≤ (ptr+BitVec.ofNat 64 j).toNat
  omega

theorem Trace.headRoot {t u earlier trust path last out repair} (tr : Trace t u earlier trust path last out repair)
    (head : path.head?=some u.root) : out.head?=some last.root := by
  induction tr with
  | stop why how => exact head
  | move _ _ _ _ ih => exact ih rfl

theorem Trace.rankBound {t u earlier trust path last out repair limit mask}
    (tr : Trace t u earlier trust path last out repair) (f : Forest limit u earlier mask) : last.rank ≤ limit := by
  induction tr generalizing mask with
  | stop why how => exact f.bits.1
  | move _ _ _ _ ih => cases f with | cons prev _ _ => exact ih prev

/-- The last record on the chronological path receives the original root,
including the pointer which the tail call to sift will dereference. -/
theorem Rotated.rootPointer {c : TrinkleCall} {last p z repair} (rot : Rotated c p z)
    (tr : Trace c.table c.root c.earlier c.trust [c.root.root] last p repair) :
    memLoad z (cell c.base last.root) 64=memLoad c.mem (cell c.base c.root.root) 64 := by
  obtain ⟨prefix_,ends⟩ := tr.extendsPath
  have head := tr.headRoot rfl
  have first : pathIndex p 0=c.root.root := by rw [ends]; simp [pathIndex,Sift.pathIndex]
  obtain ⟨j,rest,shape⟩ : ∃ j rest, p=j::rest := by cases p with
    | nil => simp at head
    | cons j r => exact ⟨_,_,rfl⟩
  rw [shape] at head
  have lastEq : j=last.root := Option.some.inj head
  have finalIndex : pathIndex p rest.length=last.root := by
    rw [shape]; simpa [pathIndex,Sift.pathIndex,List.getD_eq_getElem?_getD,List.getElem?_append_right] using lastEq
  have hi : rest.length<p.length := by simp [shape]
  have end_ : ¬ rest.length+1<p.length := by simp [shape]
  apply memLoad_congr
  intro i h
  have eq := rot rest.length hi i (by change i<8 at h; omega)
  simpa only [end_,↓reduceIte,first,finalIndex] using eq

end ProvableZdr.Llama2c.Trinkle
