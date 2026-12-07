import ProvableZdr.Mallocng.Public.ParentIssued
import ProvableZdr.Mallocng.Public.MapMemory

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint)
open ProvableZdr.Llama2c.Musl.Mman
open AllocSlot hiding blk

/-- mmap's wrapper has a 64-byte writable frame below the measured return slot. -/
theorem parent_map_pre {c home H u m off len} (hp : HeapPre c c.call.args c.call.mem)
    (mem : MemoryState c m H) (caller : SlotCaller c m H home) (ret : (⟨u,m⟩ : Call).Returnable)
    (sp : word u 4=c.call.rsp-BitVec.ofNat 64 off) (high : off+64≤stackScratch) (lo : 8≤off)
    (fs : word u 53=c.tp) (args : mmapArgs u=groupMmapArgs len) :
    MmapPre ⟨u,m⟩ u m ∧ wrapperWrites ⟨u,m⟩=groupWritesAt c off := by
  let d : Call := ⟨u,m⟩
  have sys := mem.sys
  have inj := mem.inj
  have err := mem.errno
  have frame : Musl.wrapperFrame u mmapDepth = (c.call.rsp-BitVec.ofNat 64 (off+64),64) := by
    refine Prod.ext ?_ rfl
    change word u 4-64=_
    rw [sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
  have slot := Free.slot_at err fs
  have f := stack_within (i:=off+64) (n:=64) hp (by omega) high
  have wide := stack_within (i:=off+64) (n:=72) hp (by omega) high
  have ext : Within (c.call.rsp-BitVec.ofNat 64 (off+64),72) (scratchBase c,stackScratch+8) :=
    ⟨wide.1,Nat.le_trans wide.2 (by dsimp only;omega)⟩
  have t := err.1.1
  have e := err.2.2.1.1
  have ufs : NumDisjoint (c.tp,8) (errnoAddr c.tp,4) := by
    left;change c.tp.toNat+8≤(c.tp+BitVec.ofNat 64 52).toNat
    rw [toNat_add_small (by unfold Memory.userLimit at t;omega)];omega
  have ready : Musl.WrapperEntry image.code u m mmapDepth := by
    refine ⟨sys.ready,AM.code_low,ret.1,ret.2,?_,fun x y _ _ ne cell => inj x y trivial trivial ne cell,?_,?_,?_,?_,?_⟩
    · rw [frame];exact ⟨caller.write.sub f.1 f.2,caller.read.sub f.1 f.2⟩
    · change Readable m (word u 53) 8;rw [fs];exact err.1
    · change Apart m (word u 53) 8 _ _;rw [fs,frame]
      exact inj.apart t (Nat.le_trans wide.2 caller.read.1) (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ext hp.tlsApart.1)
    · rw [slot,←hp.code];exact err.2.2.2
    · rw [slot,frame];exact inj.apart e (Nat.le_trans wide.2 caller.read.1) (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ext hp.tlsApart.2)
    · change Apart m (word u 53) 8 (Musl.errnoSlotOf u m) 4;rw [fs,slot];exact inj.apart t e ufs
  obtain ⟨space,present,valid⟩ := sys.space
  have nonfixed : (mmapArgs u).flags ≠ 0x32 := by
    rw [args]; exact (by decide : (0x22 : BitVec 64) ≠ 0x32)
  refine ⟨⟨⟨rfl,rfl⟩,ready,⟨space,present⟩,fun sp h => (Option.some.inj (h.symm.trans present)) ▸ valid,
    sys.allocated.mapped,Or.inl (congrArg _ args),?_,fun h => (nonfixed h).elim,fun h => (nonfixed h).elim⟩,?_⟩
  · have zero : word u 9=0 := congrArg LinuxUser.Syscalls.Memory.Mmap.Arguments.offset args
    rw [zero];decide
  · change [Musl.wrapperFrame u mmapDepth,(Musl.errnoSlotOf u m,4)]=_
    rw [frame,slot]

end ProvableZdr.Mallocng.Malloc.Public
