import ProvableZdr.Mallocng.AllocSlot.RecursiveSite
import ProvableZdr.Mallocng.AllocSlot.FastRun
import ProvableZdr.Mallocng.AllocSlot.SingleReuse

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe ExecWithin AllInjective NumDisjoint)
open ProvableZdr.Llama2c.StackWords (save_kept)

/-- Return from a concrete bounded execution of the recursive allocator to the lifted continuation. -/
theorem recursive_call_steps {v u m o B} (s : List (Frame KernelData)) (regs : RecursiveCallRegs v u)
    (call : (blk 101 Fn.alloc_slot.b101 v m s).blockStep image=.ofOption
      (Thread.enterFn image "alloc_slot" u (nestedCallMem v m) (.call "alloc_slot" 102 (some ⟨64,(0x4073cd:BitVec 64)⟩)::s)))
    (run : ExecWithin image B (blk 0 Fn.alloc_slot.b0 u (nestedCallMem v m) []) o)
    (ret : (⟨u,nestedCallMem v m⟩:Call).Returns o)
    (tagged : memLoad (nestedCallMem v m) (word v 4-8) 64=(0x4073cd:BitVec 64)) :
    StepsLe image (12+B+1) (blk 101 Fn.alloc_slot.b101 v m s) (blk 102 Fn.alloc_slot.b102 o.values o.store s) := by
  let st : List (Frame KernelData) := .call "alloc_slot" 102 (some ⟨64,(0x4073cd:BitVec 64)⟩)::s
  have ⟨k,t,bound,steps,back⟩ := run.under rfl st
  have block : (blk 101 Fn.alloc_slot.b101 v m s).blockStep image=.next (blk 0 Fn.alloc_slot.b0 u (nestedCallMem v m) st) := by
    rw [call,Thread.enterFn_of_func func_alloc_slot];rfl
  have tag := ret.1
  change o.tag=some ⟨64,memLoad (nestedCallMem v m) (word u 4) 64⟩ at tag
  rw [regs.rsp,tagged] at tag
  have last : t.step image=.next (blk 102 Fn.alloc_slot.b102 o.values o.store s) := by
    rw [back];apply ret_call_next image "alloc_slot" 102 _ s o _ (Fn.alloc_slot.b102 place_alloc_slot)
      (by rw [tag];simp [Frame.accepts]) func_alloc_slot rfl
  have pre := StepsLe.blockAt (n:=12) func_alloc_slot block (by decide)
  have rest : StepsLe image (B+1) (blk 0 Fn.alloc_slot.b0 u (nestedCallMem v m) st) (blk 102 Fn.alloc_slot.b102 o.values o.store s) :=
    ⟨k+1,Nat.succ_le_succ bound,steps.trans (.succ last (.zero _))⟩
  exact (pre.trans rest).mono (by omega)

/-- A nonempty parent head executes the recursive call from block 101,
returns its index, and realizes the new mask and heap at block 102. -/
theorem recursive_available {E H m} (v : Regs) (s : List (Frame KernelData)) (p : Meta) (hp : p∈H.metas)
    (active : H.active p.sc=p.addr) (nz : p.avail≠0) (cls : p.sc<48) (arg : word v 7=BitVec.ofNat 64 p.sc)
    (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code=image.code) (site : RecursiveSite H m (word v 4)) :
    let i := p.avail.ctz.toNat
    let mask := p.avail-BitVec.twoPow 32 i
    let out := H.updMetas (setAvail p.addr mask)
    ∃ u o, RecursiveCallRegs v u ∧ StepsLe image 83 (blk 101 Fn.alloc_slot.b101 v m s) (blk 102 Fn.alloc_slot.b102 o.values o.store s) ∧
      (⟨u,nestedCallMem v m⟩:Call).Returns o ∧ o.store=memStore (saved ⟨u,nestedCallMem v m⟩) (p.addr+24) mask ∧
      word o.values 0=BitVec.ofNat 64 i ∧ o.values[22]=v[22] ∧ HeapInv E o.store out := by
  intro i mask out
  have cw := (site.access (show (word v 4+24,8)∈recursiveWrites v by simp [recursiveWrites])).2
  have sw := (site.access (show (word v 4+16,4)∈recursiveWrites v by simp [recursiveWrites])).2
  have pw := (site.access (show (word v 4-8,8)∈recursiveWrites v by simp [recursiveWrites])).2
  obtain ⟨u,call,sp,keep⟩ := b101_call v m s cw sw pw
  have regs : RecursiveCallRegs v u := ⟨sp,keep⟩
  let c : Call := ⟨u,nestedCallMem v m⟩
  obtain ⟨ret,stack⟩ := site.entry inj regs
  have kb := recursiveCall_kept v m
  have incl (w) (hw : w∈recursiveWrites v) := (site.window.site hw).trans site.inside
  obtain ⟨inner,_⟩ := localStore_preserve inv inj kb (fun w hw => Nat.le_trans (incl w hw).2 site.rd.1)
    (fun w hw => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (incl w hw) site.ctx)
    (fun w hw r hr => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (incl w hw) (site.regions r hr))
    (fun w hw f hf => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (incl w hw) (site.statics f hf))
  obtain ⟨o,run,returns,result,flags,mem,heap⟩ := available_run c p.sc cls ((regs.word 7).trans arg) code inner
    (inj.of_space kb.space) stack ret p hp active nz
  have pc := (recursiveCall_words v m inj site.window cw sw pw).2.2
  exact ⟨u,o,regs,recursive_call_steps s regs call run returns pc,returns,mem,result,
    flags.trans (regs.kept 22 (by decide) (by decide)),heap⟩

end ProvableZdr.Mallocng.AllocSlot
