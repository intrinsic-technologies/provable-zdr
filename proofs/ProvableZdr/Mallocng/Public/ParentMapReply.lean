import ProvableZdr.Mallocng.Public.ParentMapCall

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint)
open ProvableZdr.Llama2c.StackWords (slot)
open ProvableZdr.Llama2c.Musl.Mman
open AllocSlot hiding blk

structure ParentMapReturn (c : HeapCall) (home : Nat) (d : Call) (H J : HeapState) (depth : Nat)
    (addr len : BitVec 64) (m : KernelData) : Prop where
  mem : MemoryState c m J
  frame : HeapFrameW c.H (ownWrites c 720) c.call.mem m J
  caller : SlotCaller c m J home
  upper : ParentStackWords c depth d.mem m
  held : ParentHeld H J d.mem m
  saves : SavedWords d m
  length : memLoad m (d.rsp-72) 64=len
  pair : memLoad m (d.rsp-88) 128=pairOf addr
  links : memLoad m addr 128=0

theorem parent_map_reply {c home d H I sc n depth addr len call o zs}
    (p : ParentInput c home d H sc n depth)
    (e : ParentMapEntry c home d H I depth addr len call) (issued : I.Issued addr)
    (args : mmapArgs call.args=groupMmapArgs len) (post : mmapSpec.post call o zs) :
    ∃ extra, MapLayout call.mem (word o.values 0) addr (LinuxUser.Syscalls.Memory.Range.pageCount len) extra ∧
      MapZeros o.store extra ∧ ParentMapReturn c home d H (mapHeap I extra) depth addr len o.store := by
  let off := entryOffset depth
  have hp := p.publicPre
  have cap : off+96+64≤stackScratch := by have := p.levels;unfold off entryOffset stackScratch;omega
  obtain ⟨extra,eff⟩ := group_wrapper_effect addr e.pre e.mem.inv e.mem.sys e.mem.inj hp.code args (by
    intro w hw;rw [e.writes] at hw
    rcases List.mem_cons.mp hw with rfl|rest
    · exact inner_fields hp e.mem e.caller (stack_within hp (by omega) cap)
    · obtain rfl := List.mem_singleton.mp rest
      have apart := hp.scratchApart (errnoAddr c.tp,4) (by simp [scratch])
      exact e.mem.inv.1.layout.apart_fields apart.2.2 apart.1.symm (fun r hr => (e.caller.errnoRegions r hr).symm)) post
  rw [e.writes] at eff
  obtain ⟨view,links⟩ := group_return_view hp e.mem e.caller (by omega) cap eff
  have save : SavedWords d o.store := by
    have loc (i : Fin 7) : slot d i=c.call.rsp-BitVec.ofNat 64 (off+8*i.val) := by rw [slot,p.sp,BitVec.sub_sub,BitVec.ofNat_add]
    refine ⟨?_,?_⟩
    · intro i;rw [loc]
      have sub := stack_within (i:=off+8*i.val) (n:=8) hp (by unfold off entryOffset;omega) (by have := i.isLt;omega)
      exact view.caller.read.sub sub.1 sub.2
    · intro i;apply Eq.trans _ (e.saves.val i);rw [loc];exact view.load (by have := i.isLt;omega) (by omega)
  have fits : off+96+amDepth ≤ 720 := ScratchDepth.malloc_meta_scratch_le p.levels
  have tight := ScratchDepth.mmap_return_frame (offset:=off+96+64) e.frame extra eff.frame
    (Nat.le_trans (by decide : 720≤stackScratch) p.publicPre.stack.1) (by unfold amDepth at fits; omega) (by omega)
  refine ⟨extra,eff.layout,eff.zeros,view.memory,tight,view.caller,fun hk hn => (view.load (by omega) hn).trans (e.upper hk hn),?_,
    save,?_,?_,(links _ issued).trans e.links⟩
  · intro a hi hu
    obtain ⟨ih,uh,same⟩ := e.held a hi hu
    exact ⟨ih,uh,(links _ ih).trans same⟩
  · apply Eq.trans _ e.length
    have loc : d.rsp-72=c.call.rsp-BitVec.ofNat 64 (off+72) := by rw [p.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
    rw [loc];exact view.load (by omega) (by omega)
  · apply Eq.trans _ e.pair
    have loc : d.rsp-88=c.call.rsp-BitVec.ofNat 64 (off+88) := by rw [p.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
    rw [loc];exact view.load (by omega) (by omega)

end ProvableZdr.Mallocng.Malloc.Public
