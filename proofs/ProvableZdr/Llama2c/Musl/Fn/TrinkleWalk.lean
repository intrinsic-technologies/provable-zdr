import ProvableZdr.Llama2c.Musl.Fn.TrinklePass

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- Every selected predecessor passed the comparisons required by musl at that
iteration. The terminal tree records which short-circuit condition stopped it. -/
inductive Trace (t : Table) : Tree → List Tree → Bool → List Nat → Tree → List Nat → Bool → Prop where
  | stop {u earlier trust path repair} : Halt t u trust earlier → repair = !trust →
      Trace t u earlier trust path u path repair
  | move {u prev rest trust path last out repair} : prev.endIdx=u.start → u.rank<prev.rank →
      CanAdvance t u prev trust → Trace t prev rest false (prev.root::path) last out repair →
      Trace t u (prev::rest) trust path last out repair

theorem Trace.bounds {t u earlier trust p last out repair} (h : Trace t u earlier trust p last out repair)
    (within : u.endIdx ≤ t.root.endIdx) (unique : p.Nodup)
    (range : ∀ i ∈ p, u.root ≤ i ∧ i < t.root.endIdx) :
    last.endIdx ≤ t.root.endIdx ∧ out.Nodup ∧ (∀ i ∈ out, last.root ≤ i ∧ i < t.root.endIdx) ∧
      out.length ≤ p.length+earlier.length := by
  induction h with
  | stop why how => exact ⟨within,unique,range,by omega⟩
  | @move u prev rest trust path last out repair adjacent rankLT why trace ih =>
    have a := u.root_inside
    have b := prev.root_inside
    have smaller : prev.root<u.root := by omega
    have fresh : prev.root ∉ path := fun mem => (Nat.not_le_of_gt smaller) (range _ mem).1
    have more : ∀ i ∈ prev.root::path, prev.root ≤ i ∧ i < t.root.endIdx := by
      intro i mem; rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨Nat.le_refl _,by omega⟩
      · obtain ⟨lo,hi⟩ := range _ old; exact ⟨by omega,hi⟩
    obtain ⟨sz,no,inside,len⟩ := ih (by omega) (List.nodup_cons.mpr ⟨fresh,unique⟩) more
    refine ⟨sz,no,inside,?_⟩
    simp only [List.length_cons] at *; omega

/-- There is no rotation only when the incoming tree was already trusted and no
predecessor passed the stepson comparison. -/
theorem Trace.noRepair {t u earlier trust p last out} (h : Trace t u earlier trust p last out false) :
    trust=true ∧ last=u ∧ out=p := by
  generalize eq : false = repair at h
  induction h with
  | stop why how => cases trust <;> simp_all
  | move _ _ _ _ ih => exact False.elim (Bool.false_ne_true (ih eq).1)

theorem Table.rangeOfMem {t : Table} {r} (mem : r ∈ t.writes) : ∃ s, t.range s=r := by
  simp only [Table.writes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn] at mem
  rcases mem with (rfl|rfl|rfl|rfl) | ⟨i,rfl⟩
  · exact ⟨.pc,rfl⟩
  · exact ⟨.high,rfl⟩
  · exact ⟨.offset,rfl⟩
  · exact ⟨.count,rfl⟩
  · exact ⟨.path i,rfl⟩

theorem Reach.thenLoop {src t path k v m out b w z repair}
    (first : Reach src t path k v m (block 4 Fn.trinkle.b4 v m src.s)) (start : Layout t src.m)
    (rest : Reach ⟨v,m,src.s⟩ t out b w z (finishBlock repair w z src.s)) :
    Reach src t out (k+b) w z (finishBlock repair w z src.s) := by
  refine ⟨first.steps.trans rest.steps,rest.state,first.frame.absorb rest.frame ?_,
    rest.df.trans first.df,rest.controls.trans first.controls⟩
  intro r hr
  obtain ⟨s,rfl⟩ := Table.rangeOfMem hr
  exact ⟨_,t.member s,Nat.le_refl _,Nat.le_refl _,(start.read s).1⟩

/-- Execute from the mask test until either epilogue. Each iteration discards a
tree from the remaining forest. All intermediate writes stay in the scratch slots. -/
theorem walk (src : From) {t u earlier mask trust path} (state : State t src.m path)
    (forest : Forest 21 u earlier mask) (reg : AtHead t u mask path.length trust src.v)
    (within : u.endIdx ≤ t.root.endIdx) (capacity : path.length+earlier.length ≤ 22) :
    ∃ last lastMask out repair v m, Reach src t out ((earlier.length+1)*t.passBound) v m
      (finishBlock repair v m src.s) ∧ AtTree t last lastMask out.length v ∧ Counted t m out.length ∧
      Trace t u earlier trust path last out repair := by
  cases pass src state forest reg within capacity with
  | stop run live count why how =>
    exact ⟨_,_,_,_,_,_,run.weaken (by rw [Nat.add_mul,Nat.one_mul]; omega),live,count,.stop why how⟩
  | @move prev rest nextMask v m eq forest' adjacent lt why run live =>
    subst earlier
    have ru := u.root_inside
    obtain ⟨last,lastMask,out,repair,w,z,done_,atLast,count,trace⟩ :=
      walk ⟨v,m,src.s⟩ run.state forest' live (by omega) (by simp only [List.length_cons] at *; omega)
    exact ⟨last,lastMask,out,repair,w,z,(run.thenLoop state.layout done_).weaken
      (by simp only [List.length_cons,Nat.succ_mul]; omega),atLast,count,.move adjacent lt why trace⟩
termination_by earlier.length
decreasing_by simp_wf; rw [eq]; exact Nat.lt_succ_self _

/-- The admitted release forest has at most 22 trees and scratch path slots. -/
theorem fromRoot (src : From) (t : Table) {earlier mask trust} (layout : Layout t src.m)
    (high : memLoad src.m (t.sp+8) 64=0)
    (headSlot : memLoad src.m (t.pathSlot 0) 64=cell t.base t.root.root)
    (forest : Forest 21 t.root earlier mask) (reg : AtHead t t.root mask 1 trust src.v) :
    ∃ last lastMask out repair v m, Reach src t out (22*t.passBound) v m (finishBlock repair v m src.s) ∧
      AtTree t last lastMask out.length v ∧ Counted t m out.length ∧
      Trace t t.root earlier trust [t.root.root] last out repair ∧ last.endIdx ≤ t.root.endIdx ∧
      out.Nodup ∧ (∀ i ∈ out, last.root ≤ i ∧ i < t.root.endIdx) ∧ out.length ≤ 22 := by
  have recorded : Recorded t src.m [t.root.root] := by
    intro i hi; have eq : i=0 := by simp only [List.length_cons,List.length_nil] at hi; omega
    subst i; exact headSlot
  have room := forest.bits.2.2.2
  obtain ⟨last,lastMask,out,repair,v,m,run,live,count,tr⟩ := walk src
    (show State t src.m [t.root.root] from ⟨layout,high,recorded⟩) forest reg (Nat.le_refl _)
    (by simp only [List.length_cons,List.length_nil]; omega)
  obtain ⟨bound,unique,range,size⟩ := tr.bounds (Nat.le_refl _) (by simp) (by
    intro i hi; rw [List.mem_singleton] at hi; subst i; exact ⟨Nat.le_refl _,t.root.root_inside.2⟩)
  exact ⟨last,lastMask,out,repair,v,m,run.weaken (Nat.mul_le_mul_right _ (by omega)),
    live,count,tr,bound,unique,range,by simp only [List.length_cons,List.length_nil] at size; omega⟩

end ProvableZdr.Llama2c.Trinkle
