import ProvableZdr.Mallocng.Public.ParentMapResult
import ProvableZdr.Mallocng.Public.ParentOutcome

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint savedControls StepsLe)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot hiding blk

structure ParentBranch (m : KernelData) (sc : Nat) (v w : Regs) : Prop where
  parent : word w 7=BitVec.ofNat 64 (parentClass (unitsAt m sc))
  req : word w 6=BitVec.ofNat 64 (16*unitsAt m sc+12)
  count : word w 2=BitVec.ofNat 64 (groupCount sc (useAt m sc))
  savedCount : word w 3=BitVec.ofNat 64 (groupCount sc (useAt m sc))
  rank : frameBound (parentClass (unitsAt m sc))<frameBound sc
  kept : ∀ j (hj : j<Reg.count), j∈[4,5,12,13,14,15,22,39,53] → w[j]=v[j]

theorem parent_nested_branch {c home d H I sc n depth v m} (p : ParentInput c home d H sc n depth)
    (h : ParentIssued c home d H I sc n depth v m) (half : 16*unitsAt m sc+16≤2048) (s : Frames) :
    ∃ w, StepsLe image 772 (AllocSlot.blk 133 Fn.alloc_slot.b133 v m s) (AllocSlot.blk 101 Fn.alloc_slot.b101 w m s) ∧
      ParentBranch m sc v w := by
  have addr : Within (word v 4+16,8) (recursiveWindow (word v 4)) := by
    apply Within.trans _ h.site.inside
    have a := h.site.window.words;constructor <;> dsimp only <;> omega
  obtain ⟨w,steps,cls,req,_,_,_,rank,dx,bx,keep⟩ := nested_group_counts v s sc (p.classOf.fits p.small).1
    h.mem.inv.2.1 h.ctx h.class12 h.class14 h.stride (h.site.rd.sub addr.1 addr.2) half
  refine ⟨w,steps,cls,req,dx,bx,rank,?_⟩
  intro j hj mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply keep <;> decide

structure ParentChildEntry (c : HeapCall) (home : Nat) (d : Call) (H I : HeapState) (sc depth : Nat)
    (v w u : Regs) (m : KernelData) : Prop where
  input : ParentInput c home ⟨u,nestedCallMem w m⟩ I (parentClass (unitsAt m sc)) (16*unitsAt m sc+12) (depth+1)
  upper : ParentStackWords c depth d.mem (nestedCallMem w m)
  held : ParentHeld H I d.mem (nestedCallMem w m)
  saves : SavedWords d (nestedCallMem w m)
  pair : memLoad (nestedCallMem w m) (word w 4) 128=pairOf (word v 5)
  count : memLoad (nestedCallMem w m) (word w 4+24) 64=word w 2
  cls : memLoad (nestedCallMem w m) (word w 4+16) 32=(word w 7).setWidth 32
  zero : memLoad (nestedCallMem w m) (word v 5) 128=0

theorem parent_child_entry {c home d H I sc n depth v m w u} (p : ParentInput c home d H sc n depth)
    (h : ParentIssued c home d H I sc n depth v m) (half : 16*unitsAt m sc+16≤2048)
    (b : ParentBranch m sc v w) (regs : RecursiveCallRegs w u) :
    ParentChildEntry c home d H I sc depth v w u m := by
  let off := entryOffset depth
  have hp := p.publicPre
  have cap : off+184≤stackScratch := by have := p.levels;unfold off entryOffset stackScratch;omega
  have sp : word w 4=word v 4 := congrArg (Value.get 64) (b.kept 4 (by decide) (by decide))
  have site : RecursiveSite I m (word w 4) := sp ▸ h.site
  have top : word w 4=c.call.rsp-BitVec.ofNat 64 (off+88) := by rw [sp,h.sp,p.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
  have same (r : Range) : Within r r := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have pairSub : Within (word w 4,16) (recursiveWindow (word w 4)) := by
    apply Within.trans _ site.inside
    have a := site.window.words.1;constructor <;> dsimp only <;> omega
  obtain ⟨inv,_,_,saves,pair⟩ := recursiveCall_frame d w h.mem.inv h.mem.inj site.window (sp.trans h.sp) p.stack.depth
    h.saves (site.rd.sub pairSub.1 pairSub.2) (NumDisjoint.within (same _) site.inside site.ctx)
    (fun r hr => NumDisjoint.within (same _) site.inside (site.regions r hr))
    (fun f hf => NumDisjoint.within (same _) site.inside (site.statics f hf))
  have words := recursiveCall_words w m h.mem.inj site.window
    (site.access (show (word w 4+24,8)∈recursiveWrites w by simp [recursiveWrites])).2
    (site.access (show (word w 4+16,4)∈recursiveWrites w by simp [recursiveWrites])).2
    (site.access (show (word w 4-8,8)∈recursiveWrites w by simp [recursiveWrites])).2
  have edits := recursiveCall_kept w m
  have fits : off+96+amDepth≤720 := ScratchDepth.malloc_meta_scratch_le p.levels
  have physical {x} (member : x∈recursiveWrites w) : ScratchDepth.SlotStore c I off x := by
    simp only [recursiveWrites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact .inl ⟨off+64,by omega,by change off+8≤off+64;omega,by dsimp only;rw [top,BitVec.ofNat_add,BitVec.ofNat_add];bv_omega⟩
    · exact .inl ⟨off+72,by omega,by change off+4≤off+72;omega,by dsimp only;rw [top,BitVec.ofNat_add,BitVec.ofNat_add];bv_omega⟩
    · exact .inl ⟨off+96,by omega,by change off+8≤off+96;omega,by dsimp only;rw [top,BitVec.ofNat_add,BitVec.ofNat_add];bv_omega⟩
  have below {x} (hw : x∈recursiveWrites w) : ParentWrite c I depth x := (physical hw).wide
  obtain ⟨mem,caller⟩ := inner_store_frame hp h.mem h.caller edits (fun _ hw => ParentWrite.inner p.positive (below hw)) inv rfl rfl rfl
  have upper : ParentStackWords c depth m (nestedCallMem w m) := parent_upper_kept hp h.mem h.caller (by change off≤stackScratch;omega) edits (fun _ hw => below hw)
  have live {a} (issued : I.Issued a) : memLoad (nestedCallMem w m) a 128=memLoad m a 128 := by
    obtain ⟨r,hr,_,part,lim⟩ := h.mem.inv.1.layout.slot_region (parent_slot_location issued)
    have field := (show Within (a,16) (a,metaBytes) from ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩).trans part
    apply edits.load_disj h.mem.inj (Nat.le_trans field.2 lim)
    intro x hx;have wi := (site.window.site hx).trans site.inside
    exact ⟨Nat.le_trans wi.2 site.rd.1,NumDisjoint.within field wi (site.regions r hr)⟩
  obtain ⟨ret,stack⟩ := site.entry h.mem.inj regs
  have cls := (p.classOf.fits p.small).1
  have facts := recursiveParent_class cls half
  have offset : entryOffset (depth+1)=off+96 := by unfold off entryOffset;omega
  have callSp : word u 4=c.call.rsp-BitVec.ofNat 64 (entryOffset (depth+1)) := by
    rw [regs.rsp,top,offset,BitVec.ofNat_add,BitVec.ofNat_add];bv_omega
  have choice : ChosenClass (16*unitsAt m sc+12) (parentClass (unitsAt m sc)) := by
    apply Or.inl
    change parentClass (unitsAt m sc)=parentClass ((16*unitsAt m sc+12+3)/16)
    congr 1;omega
  refine ⟨⟨hp,p.grouped,mem,ScratchDepth.slot_stores_frame hp h.mem h.caller h.frame edits (fun _ hw => physical hw) rfl,caller,ParentPrefix.descend p.ancestors (useAt m sc) h.pages cls half,callSp,by omega,
    by have := p.levels;have := b.rank;omega,facts.1,choice,by unfold mmapThreshold;omega,
    (regs.word 6).trans b.req,(regs.word 7).trans b.parent,?_,?_,h.init,stack,ret⟩,
    fun hk hn => (upper hk hn).trans (h.upper hk hn),?_,saves,pair.trans (sp ▸ h.pair),words.1,words.2.1,(live h.issued).trans h.zero⟩
  · exact (regs.word 53).trans ((congrArg (Value.get 64) (b.kept 53 (by decide) (by decide))).trans ((congrArg Prod.fst h.control).trans p.fs))
  · exact (congrArg (Value.get 1) ((regs.kept 22 (by decide) (by decide)).trans (b.kept 22 (by decide) (by decide)))).trans h.df
  · intro a hi hu;obtain ⟨ih,uh,links⟩ := h.held a hi hu;exact ⟨ih,uh,(live ih).trans links⟩

end ProvableZdr.Mallocng.Malloc.Public
