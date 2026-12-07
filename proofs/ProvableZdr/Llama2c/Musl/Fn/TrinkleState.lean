import ProvableZdr.Llama2c.Musl.Fn.TrinkleProbe

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

def Table.ranges (t : Table) (spots : List Scratch) := spots.map t.range

theorem Layout.subset {t : Table} (spots : List Scratch) {r} (hr : r ∈ t.ranges spots) : r ∈ t.writes := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr; exact t.member s

theorem Layout.loadKept {t m m' spots} (h : Layout t m) (frame : KeptBytes m m' (t.ranges spots)) (s : Scratch)
    (away : s ∉ spots) {bits : Nat} (size : bits / 8 = (t.range s).2) :
    memLoad m' (t.range s).1 bits = memLoad m (t.range s).1 bits := by
  apply frame.load (size ▸ (h.read s).1)
  intro r hr
  obtain ⟨b,member,rfl⟩ := List.mem_map.mp hr
  rw [size]; exact h.apart _ _ (fun eq => away (eq ▸ member))

def Recorded (t : Table) (m : KernelData) (path : List Nat) : Prop :=
  ∀ i (hi : i < path.length), memLoad m (t.pathSlot i) 64 = cell t.base (path.reverse[i]'(by simpa only [List.length_reverse] using hi))

theorem Recorded.keep {t m m' path spots} (h : Recorded t m path) (layout : Layout t m)
    (size : path.length ≤ 22) (frame : KeptBytes m m' (t.ranges spots))
    (away : ∀ i : Fin 22, i.val < path.length → Scratch.path i ∉ spots) : Recorded t m' path := by
  intro n hn
  let i : Fin 22 := ⟨n,by omega⟩
  exact (layout.loadKept frame (.path i) (away i hn) (by decide : 64/8=8)).trans (h n hn)

theorem Recorded.push {t m path} (h : Recorded t m path) (layout : Layout t m) (size : path.length < 22) (child : Nat) :
    Recorded t (memStore m (t.pathSlot path.length) (cell t.base child)) (child::path) := by
  let next : Fin 22 := ⟨path.length,size⟩
  have k : KeptBytes m (memStore m (t.pathSlot path.length) (cell t.base child)) (t.ranges [.path next]) := KeptBytes.store ..
  intro i hi
  simp only [List.reverse_cons]
  by_cases old : i < path.length
  · rw [List.getElem_append_left (by simpa only [List.length_reverse] using old)]
    have recorded := h.keep layout (by omega) k (by
      intro j hj member
      rw [List.mem_singleton] at member
      exact (Nat.ne_of_lt hj) (congrArg Fin.val (Scratch.path.inj member)))
    exact recorded i old
  · have eq : i=path.length := by simp only [List.length_cons] at hi; omega
    subst i
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_reverse,Nat.sub_self,List.getElem_cons_zero]
    exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ (layout.write (.path next))

structure State (t : Table) (m : KernelData) (path : List Nat) : Prop where
  layout : Layout t m
  high : memLoad m (t.sp+8) 64=0
  pathWords : Recorded t m path

theorem State.keep {t m m' path spots} (h : State t m path) (size : path.length ≤ 22)
    (frame : KeptBytes m m' (t.ranges spots)) (high : Scratch.high ∉ spots)
    (saved : ∀ i : Fin 22, i.val < path.length → Scratch.path i ∉ spots) : State t m' path :=
  ⟨h.layout.keep frame (fun _ => Layout.subset spots),(h.layout.loadKept frame .high high (by decide : 64/8=8)).trans h.high,
    h.pathWords.keep h.layout size frame saved⟩

def Table.counted (t : Table) (m : KernelData) (n : Nat) := memStore m (t.sp+60) (BitVec.ofNat 32 n)
def Counted (t : Table) (m : KernelData) (n : Nat) := memLoad m (t.sp+60) 32 = BitVec.ofNat 32 n

theorem afterGuard {t m path} (h : State t m path) (size : path.length ≤ 22) :
    State t (t.counted m path.length) path ∧ Counted t (t.counted m path.length) path.length := by
  have frame : KeptBytes m (t.counted m path.length) (t.ranges [.count]) := KeptBytes.store ..
  exact ⟨h.keep size frame (by decide) (by simp),memLoad_memStore_kernel code m _ (by decide) (by decide) _ (h.layout.write .count)⟩

def Site.spots : Site → List Scratch | .stepson => [.offset,.pc] | _ => [.pc]

theorem probeFrame (t : Table) (v : Regs) (m : KernelData) (site : Site) (sp : word v 4=t.sp) :
    KeptBytes m (Site.memory v m site) (t.ranges site.spots) := by
  have k := Site.kept v m site
  cases site <;> simpa only [Site.writes,sp,Table.ranges,Site.spots,List.map_cons,List.map_nil,Table.range] using k

theorem afterProbe {t m path} (v : Regs) (site : Site) (h : State t m path) (sp : word v 4=t.sp) (size : path.length ≤ 22) (count : Counted t m path.length) :
    State t (Site.memory v m site) path ∧ Counted t (Site.memory v m site) path.length := by
  have k := probeFrame t v m site sp
  refine ⟨h.keep size k (by cases site <;> decide) (by cases site <;> simp [Site.spots]),?_⟩
  exact (h.layout.loadKept k .count (by cases site <;> decide) (by decide : 32/8=4)).trans count

theorem Table.retain {t : Table} (m0 m m' : KernelData) (h : Layout t m0)
    (frame : KeptBytes m0 m t.writes) {spots} (new : KeptBytes m m' (t.ranges spots)) : KeptBytes m0 m' t.writes := by
  apply frame.absorb new
  intro r hr
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨_,t.member s,Nat.le_refl _,Nat.le_refl _,(h.read s).1⟩

/-- After descending, the high mask word is explicitly rewritten with zero. -/
theorem afterAdvance {t m path} (h : State t m path) (size : path.length < 22) (child : Nat) :
    let m1 := memStore m (t.pathSlot path.length) (cell t.base child)
    let out := memStore m1 (t.sp+8) (0 : BitVec 64)
    State t out (child::path) ∧ KeptBytes m out (t.ranges [.path ⟨path.length,size⟩,.high]) := by
  let i : Fin 22 := ⟨path.length,size⟩
  let m1 := memStore m (t.pathSlot path.length) (cell t.base child)
  have first : KeptBytes m m1 [t.range (.path i)] := KeptBytes.store ..
  have layout := h.layout.keepAt first
  have second : KeptBytes m1 (memStore m1 (t.sp+8) (0 : BitVec 64)) (t.ranges [.high]) := KeptBytes.store ..
  refine ⟨⟨layout.keep second (fun _ => Layout.subset [.high]),?_,?_⟩,first.trans second⟩
  · exact memLoad_memStore_kernel code m1 _ (by decide) (by decide) _ (layout.write .high)
  · exact (h.pathWords.push h.layout size child).keep layout (by simp; omega) second (by simp)

end ProvableZdr.Llama2c.Trinkle
