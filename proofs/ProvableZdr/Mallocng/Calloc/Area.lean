import ProvableZdr.Mallocng.Calloc.Return
import ProvableZdr.Mallocng.Calloc.FillContract

namespace ProvableZdr.Mallocng.Calloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs Range AllInjective NumDisjoint KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.StackWords

abbrev pos (p : BitVec 64) (i : Nat) := p + BitVec.ofNat 64 i
abbrev zones (c : Call) (p : BitVec 64) (n : Nat) : List Range := [(calleeSP c,8),(p,n)]
abbrev ClearFrame (c : Call) (m₀ m : KernelData) (p : BitVec 64) (n : Nat) := KeptBytes m₀ m (zones c p n)

structure Area (c : Call) (m : KernelData) (p : BitVec 64) (n : Nat) : Prop where
  read : Readable m p n
  write : Writable image.code m p n
  align : p.toNat % 16 = 0
  ret : c.Returnable
  footer : Footer c m
  push : Writable image.code m (calleeSP c) 8
  pushRead : Readable m (calleeSP c) 8
  inj : AllInjective m
  slots : ∀ i : SlotId, NumDisjoint (slot c i,8) (p,n)
  above : ∀ i : SlotId, i.val ≤ 3 → NumDisjoint (slot c i,8) (calleeSP c,8)

theorem allocated_slot {H : HeapState} {p n} (live : (p,n) ∈ H.allocs) :
    ∃ s ∈ H.slots, s.ptr = p := by
  obtain ⟨s,hs,v⟩ := List.mem_filterMap.mp live
  cases eq : s.occ with
  | group _ => simp [eq] at v
  | user k => simp [eq] at v; exact ⟨s,hs,v.1⟩

theorem area_of_malloc {c u o J p n} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (post : HeapPost (inner c u) o J) (fresh : NewAlloc c.E o.store c.H J p n) : Area c.call o.store p n := by
  have live : (p,n) ∈ J.allocs := fresh.2.1 ▸ List.mem_cons_self
  obtain ⟨s,hs,ptr⟩ := allocated_slot live
  obtain ⟨_,_,_,view⟩ := post.inv.slotView hs
  obtain ⟨r,hr,_,lo,hi⟩ := post.inv.1.allocsGroup _ live
  refine ⟨fresh.2.2.1,hp.code ▸ fresh.2.2.2,ptr ▸ view.aligned,hp.ret,returned_footer hp post,
    child_writable hp post,(post.keepAfter _ (saved_mem c u 4)).2,post.inj,fun i =>
      NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ⟨lo,hi⟩ ((post.keepAfter _ (saved_mem c u i)).1 r hr),?_⟩
  intro i bound
  right
  change (slot c.call (4 : SlotId)).toNat + 8 ≤ (slot c.call i).toNat
  rw [slot_nat hp,slot_nat hp]
  have := hp.stack.1
  unfold callocScratch stackScratch at this
  change c.call.rsp.toNat - 32 + 8 ≤ c.call.rsp.toNat - 8*i.val; omega

theorem Area.loc {c m p n} (a : Area c m p n) {i} (hi : i ≤ n) :
    (pos p i).toNat = p.toNat+i := by
  have low := a.read.1; exact toNat_add_small (by unfold Memory.userLimit at low; omega)
theorem Area.sub {c m p n} (a : Area c m p n) {i k} (hi : i+k ≤ n) : Within (pos p i,k) (p,n) := by
  have eq := a.loc (i:=i) (by omega)
  exact ⟨by dsimp only; rw [eq]; omega,by dsimp only; rw [eq]; omega⟩
theorem Area.foot {c m₀ m p n} (a : Area c m₀ p n) (f : ClearFrame c m₀ m p n) : Footer c m := by
  intro i bound
  obtain ⟨rd,eq⟩ := a.footer i bound
  refine ⟨f.readable rd,(f.load_disj a.inj rd.1 ?_).trans eq⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | h
  · exact ⟨a.push.1,a.above i bound⟩
  · obtain rfl := List.mem_singleton.mp h; exact ⟨a.read.1,a.slots i⟩

theorem Area.pushed {c m₀ m p n} (a : Area c m₀ p n) (f : ClearFrame c m₀ m p n) (pc : BitVec 64) :
    ClearFrame c m₀ (memStore m (calleeSP c) pc) p n :=
  f.extend (KeptBytes.store ..) List.mem_cons_self (Nat.le_refl _) (Nat.le_refl _) a.push.1

theorem Area.filled {c m₀ m z p n i k} (a : Area c m₀ p n) (f : ClearFrame c m₀ m p n)
    (h : KeptBytes m z [(pos p i,k)]) (hi : i+k ≤ n) : ClearFrame c m₀ z p n :=
  f.extend h (a:=p) (n:=n) (by simp [zones]) (a.sub hi).1 (a.sub hi).2 a.read.1

theorem Area.apart {c m₀ m p n i k} (a : Area c m₀ p n) (f : ClearFrame c m₀ m p n)
    (s : SlotId) (hi : i+k ≤ n) : Apart m (slot c s) 8 (pos p i) k := by
  have rd : Readable m₀ (slot c s) 8 := by
    by_cases bound : s.val ≤ 3
    · exact (a.footer s bound).1
    · have eq : s = 4 := Fin.ext (by have := s.isLt; change s.val=4; omega)
      exact eq ▸ a.pushRead
  have fit := a.sub hi
  exact (a.inj.of_space f.space).apart rd.1 (Nat.le_trans fit.2 a.read.1)
    (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ fit (a.slots s))

structure Back (c : Call) (p : BitVec 64) (v : Regs) : Prop where
  ptr : word v 3 = p
  sp : word v 4 = c.rsp-24
  ctrl : controls v = controls c.args
  df : v[22].get 1 = 0

theorem controls_saved {v w} (h : CalleeSavedKept v w) : controls w = controls v :=
  Prod.ext h.2.2.2.1 (Prod.ext h.2.2.2.2.1 (Prod.ext h.2.2.2.2.2.1 h.2.2.2.2.2.2))

theorem Back.pushAddr {c p v} (b : Back c p v) : word v 4-8 = calleeSP c := by
  rw [b.sp]; change c.rsp-24-8 = c.rsp-32; bv_omega

def ClearPost (c : Call) (m₀ : KernelData) (p : BitVec 64) (n : Nat) (o : CFG.Output Value KernelData Reg.count) :=
  c.Returns o ∧ word o.values 0 = p ∧ ClearFrame c m₀ o.store p n ∧ o.values[22].get 1 = 0

end ProvableZdr.Mallocng.Calloc
