import ProvableZdr.Mallocng.Public.ReuseStore
import ProvableZdr.Mallocng.AllocSlot.RecursiveAvailFrame

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Regs Call Range KeptBytes AllInjective NumDisjoint)
open ProvableZdr.Llama2c.StackWords (slot ranges save_kept)
open AllocSlot

private theorem spill_site {c : Call} {H m rsp} (site : RecursiveSite H m rsp) (top : c.rsp=rsp-8)
    {w : Range} (hw : w∈ranges c (spills c)) :
    Within w (recursiveWindow rsp) ∧ w.1.toNat+w.2≤rsp.toNat := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
  have pos : 0<q.1.val := Nat.zero_lt_of_ne_zero fun eq => spill_positive hq (Fin.ext eq)
  have upper := q.1.isLt
  have floor := site.depth
  have base : (rsp-96).toNat=rsp.toNat-96 := ProvableZdr.Llama2c.rsp_sub_toNat site.depth
  have sp : c.rsp.toNat=rsp.toNat-8 := (congrArg BitVec.toNat top).trans site.window.words.1
  have address : (slot c q.1).toNat=c.rsp.toNat-8*q.1.val := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  refine ⟨⟨?_,?_⟩,?_⟩ <;> dsimp only [recursiveWindow] <;> omega

private theorem write_low {E H w} (wf : HeapWF E H)
    (write : Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite H w) : w.1.toNat+w.2≤Memory.userLimit := by
  rcases write with part|part
  · exact Nat.le_trans part.2 (by decide : ctxAddr.toNat+ctxSize≤Memory.userLimit)
  · obtain ⟨r,hr,_,inside⟩ := part.region
    exact Nat.le_trans inside.2 (wf.regionsLow r hr)

/-- Every word in the caller's upper frame survives the six spills and all ring edits. -/
theorem HeapStores.upperWord {E H d m rsp z} (wf : HeapWF E H) (after : HeapStores H (saved d) z)
    (site : RecursiveSite H m rsp) (top : d.rsp=rsp-8) (inj : AllInjective d.mem)
    {x : BitVec 64} {n : Nat} (rd : Readable d.mem x (n/8)) (lower : rsp.toNat≤x.toNat)
    (ctx : NumDisjoint (x,n/8) (ctxAddr,ctxSize)) (regions : ∀ r∈H.regions,NumDisjoint (x,n/8) r.range) :
    memLoad z x n=memLoad d.mem x n := by
  obtain ⟨W,body,writes⟩ := after
  have full := (save_kept d (spills d) d.mem).trans body
  apply full.load_disj inj rd.1
  intro w hw
  rcases List.mem_append.mp hw with stk|heap
  · have part := spill_site site top stk
    exact ⟨Nat.le_trans part.1.2 site.rd.1,.inr (Nat.le_trans part.2 lower)⟩
  · obtain ⟨touch,_⟩ := writes w heap
    refine ⟨write_low wf touch,?_⟩
    rcases touch with part|part
    · exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ part ctx
    · obtain ⟨r,hr,_,inside⟩ := part.region
      exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ inside (regions r hr)

/-- The link words of an outstanding child meta survive the complete reusable-parent call. -/
theorem HeapStores.heldLinks {E H d m rsp z a} (wf : HeapWF E H) (after : HeapStores H (saved d) z)
    (site : RecursiveSite H m rsp) (top : d.rsp=rsp-8) (inj : AllInjective d.mem)
    (issued : H.Issued a) (unlisted : a∉H.metaAddrs++H.freeAddrs) :
    memLoad z a 128=memLoad d.mem a 128 := by
  obtain ⟨W,body,writes⟩ := after
  have full := (save_kept d (spills d) d.mem).trans body
  obtain ⟨A,ha,k,hk,e,front⟩ := issued
  obtain ⟨r,hr,_,part,low⟩ := wf.layout.slot_region (show AreaSlot H a from ⟨A,ha,k,hk,e⟩)
  have links : Within (a,16) (a,metaBytes) := ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩
  apply full.load_disj inj (Nat.le_trans (links.trans part).2 low)
  intro w hw
  rcases List.mem_append.mp hw with stk|heap
  · have sub := (spill_site site top stk).1
    exact ⟨Nat.le_trans sub.2 site.rd.1,NumDisjoint.within (links.trans part) sub (site.regions _ hr)⟩
  · obtain ⟨touch,where_⟩ := writes w heap
    refine ⟨write_low wf touch,NumDisjoint.within links ⟨Nat.le_refl _,Nat.le_refl _⟩ (where_.heldApart wf ?_ unlisted)⟩
    exact ⟨A,ha,k,hk,e,front⟩

theorem HeapStores.userBytes {E H d m rsp z} (wf : HeapWF E H) (after : HeapStores H (saved d) z)
    (site : RecursiveSite H m rsp) (top : d.rsp=rsp-8) (inj : AllInjective d.mem) :
    BytesKept d.mem z H.allocs := by
  obtain ⟨W,body,writes⟩ := after
  apply Free.bytes_of_disjoint ((save_kept d (spills d) d.mem).trans body) inj
  · intro a ha
    obtain ⟨r,hr,_,_,hi⟩ := wf.allocsGroup a ha
    exact Nat.le_trans hi (wf.regionsLow r hr)
  · intro a ha w hw
    obtain ⟨r,hr,_,lo,hi⟩ := wf.allocsGroup a ha
    have part : Within a r.range := ⟨lo,hi⟩
    rcases List.mem_append.mp hw with stk|heap
    · have sub := (spill_site site top stk).1
      exact ⟨Nat.le_trans sub.2 site.rd.1,NumDisjoint.within part sub (site.regions r hr)⟩
    · obtain ⟨touch,_⟩ := writes w heap
      refine ⟨write_low wf touch,?_⟩
      rcases touch with ctx|h
      · exact NumDisjoint.within part ctx (wf.regionsCtx r hr)
      · exact h.allocs a ha

end ProvableZdr.Mallocng.Malloc.Public
