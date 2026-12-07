import ProvableZdr.Mallocng.Public.ParentChild

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint savedControls)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot hiding blk

theorem parent_child_frame {c home d H I P sc n depth v m w u o} (p : ParentInput c home d H sc n depth)
    (h : ParentIssued c home d H I sc n depth v m) (b : ParentBranch m sc v w)
    (entry : ParentChildEntry c home d H I sc depth v w u m)
    (out : ParentOutput c home ⟨u,nestedCallMem w m⟩ I (parentClass (unitsAt m sc)) (16*unitsAt m sc+12) (depth+1) o P) :
    ParentSpillsLive d m o.store w I (word v 5) ∧ ParentStackWords c depth d.mem o.store ∧ ParentHeld H P d.mem o.store := by
  let off := entryOffset depth
  have cap : off+184≤stackScratch := by have := p.levels;unfold off entryOffset stackScratch;omega
  have next : entryOffset (depth+1)=off+96 := by unfold off entryOffset;omega
  have sp : word w 4=d.rsp-88 := (congrArg (Value.get 64) (b.kept 4 (by decide) (by decide))).trans h.sp
  have top : word w 4=c.call.rsp-BitVec.ofNat 64 (off+88) := by rw [sp,p.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
  have cls : word w 4+16=c.call.rsp-BitVec.ofNat 64 (off+72) := by rw [top,BitVec.ofNat_add,BitVec.ofNat_add];bv_omega
  have cnt : word w 4+24=c.call.rsp-BitVec.ofNat 64 (off+64) := by rw [top,BitVec.ofNat_add,BitVec.ofNat_add];bv_omega
  have pairRead := stack_within (i:=off+88) (n:=16) p.publicPre (by omega) (by omega)
  have clsRead := stack_within (i:=off+72) (n:=4) p.publicPre (by omega) (by omega)
  have cntRead := stack_within (i:=off+64) (n:=8) p.publicPre (by omega) (by omega)
  have save : SavedWords d o.store := by
    have loc (i : Fin 7) : slot d i=c.call.rsp-BitVec.ofNat 64 (off+8*i.val) := by
      rw [slot,p.sp,BitVec.sub_sub,BitVec.ofNat_add]
    refine ⟨?_,?_⟩
    · intro i
      have sub := stack_within (i:=off+8*i.val) (n:=8) p.publicPre (by unfold off entryOffset;omega) (by have := i.isLt;omega)
      rw [loc];exact out.caller.read.sub sub.1 sub.2
    · intro i;apply Eq.trans _ (entry.saves.val i)
      rw [loc];exact out.upper (by rw [next];have := i.isLt;omega) (by omega)
  refine ⟨⟨out.mem.inj,save,?_,top ▸ out.caller.read.sub pairRead.1 pairRead.2,?_,
    cls ▸ out.caller.read.sub clsRead.1 clsRead.2,cls ▸ out.caller.write.sub clsRead.1 clsRead.2,?_,
    cnt ▸ out.caller.read.sub cntRead.1 cntRead.2,?_,(out.held _ h.issued h.unlisted).2.2.trans entry.zero⟩,
    fun hk hn => (out.upper (by rw [next];change _≤off at hk;omega) hn).trans (entry.upper hk hn),ParentHeld.trans (@entry.held) (@out.held)⟩
  · intro w hw i hi
    have member := h.mem.allocs ▸ hw
    exact (out.mem.users w member i hi).trans (h.mem.users w member i hi).symm
  · apply Eq.trans _ entry.pair;rw [top];exact out.upper (by rw [next];omega) (by omega)
  · apply Eq.trans _ entry.cls;rw [cls];exact out.upper (by rw [next];omega) (by omega)
  · apply Eq.trans _ entry.count;rw [cnt];exact out.upper (by rw [next];omega) (by omega)

end ProvableZdr.Mallocng.Malloc.Public
