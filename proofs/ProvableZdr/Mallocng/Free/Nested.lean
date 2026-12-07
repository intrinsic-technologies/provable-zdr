import ProvableZdr.Mallocng.Free.Direction
import ProvableZdr.Mallocng.Free.Prepare
import ProvableZdr.Mallocng.NtfMain
import ProvableZdr.Mallocng.Free.Release

/-! The nested call window and the full caller precondition of nontrivial_free. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe SatisfiesWithin Range NumDisjoint KeptBytes AllInjective)

def childSP (c : Call) := c.rsp - 48
def childDepth (g : Meta) := ntfScratch g
def childStack (c : Call) (g : Meta) : Range :=
  (childSP c - BitVec.ofNat 64 (childDepth g), childDepth g + 8)

noncomputable def ntfDF : FnSpec KernelData :=
  {ntfSpec with post := fun c o => ntfSpec.post c o ∧ o.values[22] = c.call.args[22]}

theorem ntfDF_within : SatisfiesWithin image "nontrivial_free" ntfDF (fun c => Ntf.ntfBound (64 - c.g.sc)) := by
  intro c v m pre
  obtain ⟨t,o,entry,run,post⟩ := nontrivial_free_within c v m pre
  have eq := pre.holds.1
  exact ⟨t,o,entry,run,post,(Direction.helper_df (by simp) entry run).trans (congrArg (fun r : Regs => r[22]) eq)⟩

theorem child_inside {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) (g : Meta) :
    Within (childStack c.call g) (scratchBase c freeScratch,freeScratch) := by
  have cover := freeScratch_covers g.sc
  have limit : childDepth g ≤ 32 * (64 - g.sc) + 64 := (ntfScratch_bounds g).2
  have sub := stack_within pre (k := 48 + childDepth g) (n := childDepth g + 8)
    (by omega) (by omega)
  simpa only [childStack,childSP,BitVec.ofNat_add,BitVec.sub_sub, show BitVec.ofNat 64 48 = (48 : BitVec 64) from rfl] using sub

theorem scratch_fields {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) {H}
    (wf : HeapWF c.E H) (regions : H.regions = c.H.regions) {w}
    (sub : Within w (scratchBase c freeScratch,freeScratch)) :
    (∀ f ∈ H.fields, NumDisjoint f.range w) ∧ NumDisjoint w (ctxAddr,ctxSize) ∧
      ∀ r ∈ H.regions, NumDisjoint r.range w := by
  have ap := pre.scratchApart (scratchBase c freeScratch,freeScratch) (by simp [scratch])
  have refl (a : Range) : Within a a := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have ctx := NumDisjoint.within sub (refl _) ap.1
  have rs := fun r hr => NumDisjoint.within (refl (Region.range r)) sub (ap.2.1 r (regions ▸ hr))
  exact ⟨wf.layout.apart_fields (fun f hf => NumDisjoint.within (refl _) sub (ap.2.2 f hf)) ctx.symm rs,ctx,rs⟩

theorem child_push_inv {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) {m H}
    (inv : HeapInv c.E m H) (inj : AllInjective m) (regions : H.regions = c.H.regions) (pc : BitVec 64) :
    HeapInv c.E (memStore m (childSP c.call) pc) H := by
  have sub := stack_within pre (k := 48) (n := 8) (by decide) (by decide)
  have kept := KeptBytes.store m (childSP c.call) pc
  refine ⟨inv.1, inv.2.1.frame inj kept (fun a ha => ?_), inv.2.2.of_kept kept⟩
  obtain rfl := List.mem_singleton.mp ha
  exact ⟨Nat.le_trans sub.2 pre.stack.2.1.1,(scratch_fields pre inv.1 regions sub).1⟩

theorem child_push_return {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    {m W} (kb : KeptBytes c.call.mem m W) (pc : BitVec 64) :
    memLoad (memStore m (childSP c.call) pc) (childSP c.call) 64 = pc := by
  have sub := stack_within pre (k := 48) (n := 8) (by decide) (by decide)
  exact memLoad_memStore_kernel c.E.code _ _ (by decide) (by decide) _ (kb.writable (pre.stack.2.2.sub sub.1 sub.2))

theorem ntf_ready {c : HeapCall} {m H W g idx} (args : Regs) (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (code : c.E.code = image.code) (regions : H.regions = c.H.regions) (inv : HeapInv c.E m H)
    (kb : KeptBytes c.call.mem m W) (member : g ∈ H.metas)
    (sp : word args 4 = childSP c.call) (addr : word args 7 = g.addr) (index : (word args 6).setWidth 32 = BitVec.ofNat 32 idx)
    (idxLe : idx ≤ g.lastIdx) (ac : g.avail.getLsbD idx = false) (fc : g.freed.getLsbD idx = false)
    (transit : ∀ x ∈ H.slots, x.owner = g.addr → x.idx ≠ idx)
    (ret : (memLoad m (childSP c.call) 64).toNat < Memory.userLimit) :
    NtfPre ⟨⟨args,m⟩, c.E, H, g, idx⟩ args m := by
  let d : NtfCtx := ⟨⟨args,m⟩,c.E,H,g,idx⟩
  have eq : d.call.rsp = childSP c.call := sp
  have ss : d.stack = childStack c.call g := by unfold NtfCtx.stack; rw [eq]; rfl
  have sub := child_inside pre g
  have ap := scratch_fields pre inv.1 regions sub
  have h48 : 48 ≤ c.call.rsp.toNat := Nat.le_trans (by decide : 48 ≤ freeScratch) pre.stack.1
  have address : (childSP c.call).toNat = c.call.rsp.toNat - 48 := ProvableZdr.Llama2c.rsp_sub_toNat h48
  change NtfPre d args m
  refine ⟨⟨rfl,rfl⟩, pre.inj.of_space kb.space, ⟨inv.1,inv.2.1⟩, member, addr,index,idxLe,ac,fc,transit,
    ?_,?_,?_,?_,code,?_,?_,?_,?_⟩
  · rw [eq,address]; change childDepth g ≤ _
    have := freeScratch_covers g.sc; have := pre.stack.1
    have := (ntfScratch_bounds g).2; unfold childDepth; omega
  · rw [eq,address]; have := pre.ret.1.1; omega
  · rw [ss]; exact ⟨kb.readable (pre.stack.2.1.sub sub.1 sub.2),kb.writable (pre.stack.2.2.sub sub.1 sub.2)⟩
  · rw [eq]; exact ret
  · rw [ss]; exact ap.1
  · rw [ss]; exact ap.2.1
  · rw [ss]; exact ap.2.2
  · rw [eq,address]; have := pre.rspAlign; omega

end ProvableZdr.Mallocng.Free
