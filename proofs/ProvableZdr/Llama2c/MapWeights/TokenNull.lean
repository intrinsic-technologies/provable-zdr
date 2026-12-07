import ProvableZdr.Llama2c.MapWeights.Null

namespace ProvableZdr.Llama2c.MapWeights.Token
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Img.Fn.memory_map_weights
set_option maxRecDepth 16000

def spillCount (v : Regs) (m : KernelData) :=
  memStore m (word v 4+8) ((word v 14).setWidth 32)

/-- A null token descriptor first spills the element count to the mapper's
    own stack, then stops at the store of the mapped quant pointer. -/
theorem nullStore (v : Regs) (m : KernelData) (s : Frames) (null : word v 0=0)
    (gs : Readable m 0x417324 4) (spill : Writable Img.image.code m (word v 4+8) 4)
    (hole : (Memory.space m).mappingAt? 0=none) :
    ∃ u, StepsN Img.image 4 (block 3 (b3 π) v m s) u ∧
      Thread.pc Img.image u=some (Allocation.descriptor .tokens).faultPC ∧ u.stack=s ∧
      u.cursor.store=spillCount v m ∧ u.index+1 < ((ir π).counts u.label).length ∧ u.fn="memory_map_weights" ∧ u.step Img.image=.stuck ∧ (.descriptor .tokens : Allocation).NullOperands u := by
  have counts' : (ir π).counts 3=[2,2,1,2,1,2,2,1,2] := rfl
  have addr : π.pc code 37+6+BitVec.signExtend 64 (π.rel32 code 1)=0x417324 := by decide +kernel
  have no := deniedAtNull hole null (by decide : 0<8)
  refine ⟨?_,.succ (b:=?_) ?one (.succ (b:=?_) ?two (.succ (b:=?_) ?three (.succ ?four (.zero _)))),?pc,?stack,?mem,?interior,?name,?stuck,?ops⟩
  case one =>
    rw [Thread.step_inside (F:=ir π) lookup (by change 1<9; decide)]
    dsimp only [block,Cursor.advance]
    simp only [counts',List.getElem_cons_zero,b3,Block.advance,dialect_eval,OpOn.eval_out_kernel]
    erw [exec_rip_kernel (by intro t; rfl)]
  case two =>
    rw [Thread.step_inside (F:=ir π) lookup (by change 2<9; decide)]
    simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval,OpOn.eval_out_kernel]
    erw [exec_load_kernel (by intro t; rfl)]
    rw [ite_eq_left (by
      simp (disch := decide) only [cfg_eval]
      exact gs)]
  case three =>
    rw [Thread.step_inside (F:=ir π) lookup (by change 3<9; decide)]
    simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval,movM32R32Effect]
    erw [exec_storeEffect_kernel (n:=32)]
    rw [ite_eq_left (by
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,Reg.count,Nat.reduceAdd,cfg_eval,
        BitVec.reduceSetWidth,BitVec.reduceSignExtend]
      exact spill)]
  case four =>
    rw [Thread.step_inside (F:=ir π) lookup (by change 4<9; decide)]
    simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval,OpOn.eval_out_kernel]
    erw [exec_rip_kernel (by intro t; rfl)]
  case ops =>
    refine ⟨?_,fun h => nomatch h⟩
    rw [←null]
    exact Allocation.knownWord (b:=3) (i:=4) (reg:=0) (x:=v[0]) rfl rfl rfl (by decide +kernel) (by simp (disch := decide) only [Vector.getElem?_eq_getElem,Vector.getElem_push,Nat.reduceLT,↓reduceDIte,Reg.count,Nat.reduceAdd])
  case pc =>
    change (Img.image.entry "memory_map_weights").map _=_
    rw [placed]
    change some (π.pc code 40)=_
    decide +kernel
  case interior => change 5 < 9; decide
  case name => rfl
  case stack => rfl
  case mem =>
    simp (disch := decide) only [spillCount,word,cfg_eval,Vector.getElem_push,Fin.getElem_fin,dite_eq_left,Reg.count,Nat.reduceAdd,
      BitVec.reduceSetWidth,BitVec.reduceSignExtend,BitVec.reduceEq,↓reduceIte]
    rfl
  case stuck =>
    rw [Thread.step_inside (F:=ir π) lookup (by change 5<9; decide)]
    simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval]
    erw [movM64R64Effect_exec_kernel _ _ _ rfl]
    rw [ite_eq_right (by
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,Reg.count,Nat.reduceAdd,cfg_eval,
        BitVec.reduceSetWidth,writable_memStore_iff]
      exact no)]

end ProvableZdr.Llama2c.MapWeights.Token
