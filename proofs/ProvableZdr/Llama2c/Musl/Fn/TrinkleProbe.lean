import ProvableZdr.Llama2c.Musl.Fn.TrinkleLayout

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

def Table.compareBound (t : Table) := 7*t.maxLength+31

theorem compareWrites {t : Table} {v : Regs} (sp : word v 4=t.sp) (site : Site) :
    ∀ r ∈ Site.writes v site, r ∈ t.writes := by
  cases site <;> intro r hr <;> simp only [Site.writes,sp,List.mem_cons,List.not_mem_nil,or_false] at hr
  · rcases hr with rfl | rfl
    · exact t.member .offset
    · exact t.member .pc
  all_goals rw [hr]; exact t.member .pc

/-- One comparison entered with geometric array indices and immutable token strings. -/
structure Probe (t : Table) (u : Tree) (mask n i j : Nat) (site : Site) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) (w : Regs) : Prop where
  steps : StepsLe image t.compareBound (block site.src site.srcBody v m s)
    (block (site.src+1) site.dstBody w (Site.memory v m site) s)
  reg : AtTree t u mask n w
  result : CompareRegs site v m w
  lt : ((word w 0).setWidth 32).toInt < 0 ↔ List.Lex (· < ·) (t.words i) (t.words j)
  eq : (word w 0).setWidth 32 = 0 ↔ t.words i=t.words j
  layout : Layout t (Site.memory v m site)

private theorem probe {t u mask n v m i j} (site : Site) (s : List (Frame KernelData))
    (h : Layout t m) (live : AtTree t u mask n v) (rd : Site.access v m site)
    (args : Site.args v m site = (cell t.base i,cell t.base j)) (hi : i < t.root.endIdx) (hj : j < t.root.endIdx) :
    ∃ w, Probe t u mask n i j site v m s w := by
  have cmp : Site.localWord v m 16=0x40c08c := by rw [Site.localWord,live.sp,h.cmp.load]
  have ctx : Site.localWord v m 24=0x401560 := by rw [Site.localWord,live.sp,h.ctx.load]
  have sub := compareWrites live.sp site
  obtain ⟨w,run,sp,saved,lt,eq⟩ := compare site v m s (t.words i) (t.words j) cmp
    (live.sp ▸ h.cmp.read) (live.sp ▸ h.ctx.read) ctx rd (live.sp ▸ h.read .pc) (live.sp ▸ h.write .pc)
    (args ▸ h.operand i hi) (args ▸ h.operand j hj)
    (fun r hr => args ▸ h.strings i hi r (sub r hr)) (fun r hr => args ▸ h.strings j hj r (sub r hr))
  have rank : (word w 12).setWidth 32=BitVec.ofNat 32 u.rank := by rw [saved.rank,live.rank]
  refine ⟨w,⟨run.mono ?_,⟨sp.trans live.sp,saved.head.trans live.head,rank,saved.count.trans live.count,saved.low.trans live.low⟩,
    saved,lt,eq,h.keep (Site.kept v m site) sub⟩⟩
  have bound := TokenOrder.prefix_bound (t.words i) (t.words j)
  have := h.short i hi; unfold Table.compareBound; omega

theorem offsetStored {t : Table} {v : Regs} {m : KernelData} (h : Layout t m) (sp : word v 4=t.sp) :
    memLoad (Site.memory v m .stepson) (t.sp+40) 64=Site.offset v := by
  let a := memStore m (t.sp+40) (Site.offset v)
  have wr : Writable code m (t.sp+40) 8 := h.write .offset
  have current : memLoad a (t.sp+40) 64=Site.offset v :=
    memLoad_memStore_kernel code m _ (by decide) (by decide) _ wr
  have cap : (t.sp+40).toNat+8 ≤ Memory.userLimit := wr.1
  have separate : Apart a (t.sp+40) 8 (t.sp-8) 8 :=
    Apart.of_space' (space_memStore ..) (h.apart .offset .pc (by decide))
  unfold Site.memory Site.spill
  rw [sp]; exact (memLoad_memStore_apart_kernel a (Site.pc .stepson) cap separate).trans current

theorem probeStepson {t : Table} {u prev : Tree} {mask n trust v m} (s : List (Frame KernelData))
    (h : Layout t m) (reg : AtHead t u mask n trust v) (small : u.rank ≤ 21)
    (adjacent : prev.endIdx=u.start) (inside : u.endIdx ≤ t.root.endIdx) :
    ∃ w, Probe t u mask n prev.root t.root.root .stepson v m s w ∧
      AtHead t u mask n trust w ∧ word w 3=cell t.base prev.root ∧
      memLoad (Site.memory v m .stepson) (t.sp+40) 64=BitVec.ofNat 64 (8*u.rank) := by
  obtain ⟨rd,args,step,left⟩ := stepsonArgs reg h small adjacent
  have hi := prev.root_inside.2; have start := u.root_inside
  obtain ⟨w,p⟩ := probe .stepson s h reg.toAtTree rd args (by omega) t.root.root_inside.2
  have trusty : (word w 14).setWidth 32 = if trust then 1 else 0 := by rw [p.result.left,left,reg.trusty]
  exact ⟨w,p,⟨p.reg,trusty⟩,p.result.stepson.trans step,(offsetStored h reg.sp).trans (offsetEq small reg.rank)⟩

private theorem childOffset (lp : BitVec 64) (r : Nat) (branch : 2 ≤ r) :
    lp+BitVec.ofNat 64 (8*r)-16=lp+BitVec.ofNat 64 (8*(r-2)) := by
  have scale : 8*r=8*(r-2)+16 := by omega
  rw [scale,BitVec.ofNat_add]; bv_omega

theorem probeRight {t : Table} {u prev : Tree} {mask n v m} (s : List (Frame KernelData))
    (h : Layout t m) (live : AtTree t u mask n v) (step : word v 3=cell t.base prev.root)
    (offset : memLoad m (t.sp+40) 64=BitVec.ofNat 64 (8*u.rank)) (branch : 2 ≤ u.rank) (small : u.rank ≤ 21)
    (prevIn : prev.root < t.root.endIdx) (inside : u.endIdx ≤ t.root.endIdx) :
    ∃ w, Probe t u mask n u.right.root prev.root .right v m s w ∧ word w 3=cell t.base prev.root ∧
      word w 14=cell t.base u.left.root := by
  have addr : Site.childSizeAddr v m=t.lp+BitVec.ofNat 64 (8*(u.rank-2)) := by
    simp only [Site.childSizeAddr,Site.localWord,live.sp,h.lp.load,offset,childOffset _ _ branch]
  have size := h.sizes (u.rank-2) (by omega)
  have ⟨rt,lf⟩ := u.addresses branch t.base
  have ls : Site.leftReg v m .right=cell t.base u.left.root := by
    simp only [Site.leftReg,Site.localWord,live.sp,live.head,h.negWidth.load,addr,size.load]
    exact lf
  have args : Site.args v m .right=(cell t.base u.right.root,cell t.base prev.root) := by
    simp only [Site.args,Site.localWord,live.sp,live.head,h.negWidth.load,rt,step]
  have last := u.root_inside.2
  have child := (u.child_bounds branch).2.2.1
  obtain ⟨w,p⟩ := probe .right s h live
    ⟨live.sp ▸ h.lp.read,live.sp ▸ h.read .offset,live.sp ▸ h.negWidth.read,addr ▸ size.read⟩ args (by omega) prevIn
  exact ⟨w,p,p.result.stepson.trans step,p.result.left.trans ls⟩

theorem probeLeft {t : Table} {u prev : Tree} {mask n v m} (s : List (Frame KernelData))
    (h : Layout t m) (live : AtTree t u mask n v) (step : word v 3=cell t.base prev.root)
    (left : word v 14=cell t.base u.left.root) (branch : 2 ≤ u.rank)
    (prevIn : prev.root < t.root.endIdx) (inside : u.endIdx ≤ t.root.endIdx) :
    ∃ w, Probe t u mask n u.left.root prev.root .left v m s w ∧ word w 3=cell t.base prev.root := by
  have bounds := u.child_bounds branch; have last := u.root_inside.2
  obtain ⟨w,p⟩ := probe (i := u.left.root) (j := prev.root) .left s h live trivial (by simp [Site.args,left,step]) (by omega) prevIn
  exact ⟨w,p,p.result.stepson.trans step⟩

end ProvableZdr.Llama2c.Trinkle
