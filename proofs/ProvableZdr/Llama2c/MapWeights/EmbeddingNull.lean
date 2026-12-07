import ProvableZdr.Llama2c.MapWeights.Null
import ProvableZdr.Llama2c.MapWeights.StoreEndpoints
import ProvableZdr.Llama2c.MapWeights.EmbeddingOperands

namespace ProvableZdr.Llama2c.MapWeights.Embedding
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute Compute.Forward Img.Fn.memory_map_weights
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 32000
set_option maxHeartbeats 6500000

attribute [local cfg_eval] movR32R32Effect_components pxorXmmXmmEffect_components cdqEffect_components
  idivR32Effect_components movsxR32M8Effect_components cvtsi2ssXmmR32Effect_components cdqeEffect_components
  mulssXmmM32Effect_components movssM32XmmEffect_components

private def inside (i : Nat) {n : Nat} (v : Values Value n) (b : Body KernelData n)
    (m : KernelData) (s : Frames) : Thread KernelData := ⟨"memory_map_weights",7,i,⟨v,b,m⟩,s⟩

private noncomputable abbrev storeBody :=
  (o_b7_8 π).append ((o_b7_9 π).append ((o_b7_10 π).append (t_b7 π)))

private theorem selPush {n k : Nat} (v : Values Value n) (a b : Value) (idx : Vector (Fin (n+1+1)) k) (j : Nat)
    (hj : j<k) (hk : (idx[j]).val<n) : (Values.select ((v.push a).push b) idx)[j]=v[(idx[j]).val] := by
  simp only [Values.select,Vector.getElem_mk,List.getElem_toArray,List.getElem_map,Vector.getElem_toList]
  rw [Fin.getElem_fin,Vector.getElem_push_lt (by omega),Vector.getElem_push_lt hk]

private theorem selectGet {n k : Nat} (w : Values Value n) (idx : Vector (Fin n) k) (j : Nat) (hj : j<k) :
    (w.select idx)[j]=w[idx[j]] := by
  simp only [Values.select,Vector.getElem_mk,List.getElem_toArray,List.getElem_map,Vector.getElem_toList]

private theorem mulStep (v : Values Value 70) (m : KernelData) (s : Frames)
    (maskOk : (v[65].get 32).extractLsb' 7 6=63)
    (read : Readable m (v[8].get 64 + (v[68].get 64 <<< 2)) 4) :
    ∃ w : Values Value 73, (inside 7 v ((o_b7_7 π).append storeBody) m s).step Img.image =
      .next (inside 8 w storeBody m s) ∧ w[7]=v[7] ∧ w[1]=v[1] := by
  refine ⟨?_,?step,?regs⟩
  case step =>
    rw [Thread.step_inside (F:=ir π) lookup (by change 8<12; decide)]
    dsimp only [inside,CFG.Cursor.advance]
    simp only [show (ir π).counts 7=[2,2,2,2,2,3,2,3,1,2,2,1] from rfl,List.getElem_cons_succ,List.getElem_cons_zero,
      o_b7_7,Ops.append,Block.advance,dialect_eval,OpOn.eval_out_kernel]
    erw [exec_fpMasked_kernel,exec_load_kernel (by intro t; rfl)]
    rw [ite_eq_left (by
      erw [mulControl]
      exact (congrArg (fun x : Value => (x.get 32).extractLsb' 7 6=63) (selPush v _ _ _ 1 (by decide) (by decide))).mpr maskOk),
      ite_eq_left (by
      erw [mulAddress]
      exact (congrArg (fun x : Value => Readable m (x.get 64+(_ <<< 2)) 4) (selPush v _ _ _ 2 (by decide) (by decide))).mpr
        ((congrArg (fun x : Value => Readable m (v[8].get 64+(x.get 64 <<< 2)) 4) (selPush v _ _ _ 3 (by decide) (by decide))).mpr read))]
  case regs =>
    exact ⟨((Vector.getElem_push_lt (by decide)).trans (Vector.getElem_push_lt (by decide))).trans (Vector.getElem_push_lt (by decide)),
      ((Vector.getElem_push_lt (by decide)).trans (Vector.getElem_push_lt (by decide))).trans (Vector.getElem_push_lt (by decide))⟩

private theorem failedStore (v : Values Value 73) (m : KernelData) (s : Frames)
    (base : v[7].get 64=0) (index : v[1].get 64=0) (hole : (Memory.space m).mappingAt? 0=none) :
    (inside 8 v storeBody m s).step Img.image=.stuck := by
  rw [Thread.step_inside (F:=ir π) lookup (by change 9<12; decide)]
  dsimp only [inside,CFG.Cursor.advance]
  simp only [show (ir π).counts 7=[2,2,2,2,2,3,2,3,1,2,2,1] from rfl,List.getElem_cons_succ,List.getElem_cons_zero,
    storeBody,o_b7_8,Ops.append,Block.advance,dialect_eval]
  erw [exec_store_kernel (by intro t; simp only [movssM32XmmEffect_components]; rfl)]
  rw [ite_eq_right (by
    erw [storeAddress]
    change ¬Writable Img.image.code m (v[7].get 64+(v[1].get 64 <<< 2)) 4
    rw [base,index]; exact deniedAtNull hole rfl (by decide : 0<4))]

/-- The first dequantization iteration executes its integer division, reads
    its mapped byte and scale, and faults at MOVSS when malloc returned zero. -/
theorem nullStore {v m q scale} (cur : Cursor v q scale 0 0) (readQ : Readable m q 1)
    (readScale : Readable m scale 4) (hole : (Memory.space m).mappingAt? 0=none) (s : Frames) :
    ∃ u, StepsN Img.image 8 (block 7 (b7 π) v m s) u ∧ Thread.pc Img.image u=some Allocation.embedding.faultPC ∧
      u.stack=s ∧ u.cursor.store=m ∧ u.index+1 < ((ir π).counts u.label).length ∧ u.fn="memory_map_weights" ∧ u.step Img.image=.stuck ∧ Allocation.embedding.NullOperands u := by
  have counts' : (ir π).counts 7=[2,2,2,2,2,3,2,3,1,2,2,1] := rfl
  have index : Value.get 64 v[1]=0 := cur.index
  have size : Value.get 64 v[5]=64 := cur.groupSize
  have src : Value.get 64 v[3]=q := cur.byte
  have sc : Value.get 64 v[8]=scale := cur.scales
  have dst : Value.get 64 v[7]=0 := cur.output
  have mask := Rope.maskedControl cur.control
  have div : IdivDefined (0 : BitVec 64) (64 : BitVec 32) := by decide
  have quotient : (idivResult (0 : BitVec 64) (64 : BitVec 32)).fst=0 := by decide
  obtain ⟨xs,front,base,idx,maskAfter,scaleAt⟩ : ∃ xs : Values Value 70,
      StepsN Img.image 7 (block 7 (b7 π) v m s) (inside 7 xs ((o_b7_7 π).append storeBody) m s) ∧
      xs[7].get 64=0 ∧ xs[1].get 64=0 ∧ (xs[65].get 32).extractLsb' 7 6=63 ∧
      Readable m (xs[8].get 64 + (xs[68].get 64 <<< 2)) 4 := by
    refine ⟨?_,.succ (b:=?_) ?s1 (.succ (b:=?_) ?s2 (.succ (b:=?_) ?s3 (.succ (b:=?_) ?s4
      (.succ (b:=?_) ?s5 (.succ (b:=?_) ?s6 (.succ ?s7 (.zero _))))))),?base,?idx,?maskOk,?scaleAt⟩
    case s1 =>
      rw [Thread.step_inside (F:=ir π) lookup (by change 1<12; decide)]
      dsimp only [block,Cursor.advance]
      simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,b7,Block.advance,dialect_eval,OpOn.eval_out_kernel]
      erw [exec_rip_kernel (by intro t; rfl)]
    case s2 =>
      rw [Thread.step_inside (F:=ir π) lookup (by change 2<12; decide)]
      simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval,OpOn.eval_out_kernel]
      erw [exec_rip_kernel (by intro t; rfl)]
    case s3 =>
      rw [Thread.step_inside (F:=ir π) lookup (by change 3<12; decide)]
      simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval,OpOn.eval_out_kernel]
      erw [exec_rip_kernel (by intro t; rfl)]
    case s4 =>
      rw [Thread.step_inside (F:=ir π) lookup (by change 4<12; decide)]
      simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval,OpOn.eval_out_kernel]
      erw [exec_divPre_kernel,exec_rip_kernel (by intro t; rfl)]
      rw [ite_eq_left (by
        simp (config := {maxSteps := 200000}) (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,dite_eq_right,reduceCtorEq,Reg.gpr.injEq,Reg.xmm.injEq,
          ↓reduceDIte,Nat.reduceLT,Reg.count,Nat.reduceAdd,Value.get_mk_setWidth,BitVec.setWidth_eq,cfg_eval,BitVec.reduceEq,
          BitVec.reduceSetWidth,BitVec.reduceSignExtend,BitVec.reduceAppend,BitVec.reduceShiftLeft,BitVec.reduceAdd,BitVec.add_zero,
          ↓reduceIte,index,size,src,sc,dst,div,quotient,mask]
        change IdivDefined (cwdSpec ((Value.get 64 v[1]).setWidth 32)++(Value.get 64 v[1]).setWidth 32) ((Value.get 64 v[5]).setWidth 32)
        erw [index,size]; exact div)]
    case s5 =>
      rw [Thread.step_inside (F:=ir π) lookup (by change 5<12; decide)]
      simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval,OpOn.eval_out_kernel]
      erw [exec_load_kernel (by intro t; rfl)]
      rw [ite_eq_left (by
        simp (config := {maxSteps := 200000}) (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,dite_eq_right,reduceCtorEq,Reg.gpr.injEq,Reg.xmm.injEq,
          ↓reduceDIte,Nat.reduceLT,Reg.count,Nat.reduceAdd,Value.get_mk_setWidth,BitVec.setWidth_eq,cfg_eval,BitVec.reduceEq,
          BitVec.reduceSetWidth,BitVec.reduceSignExtend,BitVec.reduceAppend,BitVec.reduceShiftLeft,BitVec.reduceAdd,BitVec.add_zero,
          ↓reduceIte,index,size,src,sc,dst,div,quotient,mask]
        change Readable m (Value.get 64 v[3]+Value.get 64 v[1]) 1
        erw [src,index]; change Readable m (q+(0 : BitVec 64)) 1; exact Eq.mpr (congrArg (fun a => Readable m a 1) (show q+(0 : BitVec 64)=q by bv_omega)) readQ)]
    case s6 =>
      rw [Thread.step_inside (F:=ir π) lookup (by change 6<12; decide)]
      simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval,OpOn.eval_out_kernel]
      erw [exec_fpMasked_kernel,exec_rip_kernel (by intro t; rfl)]
      rw [ite_eq_left (by
        simp (config := {maxSteps := 200000}) (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,dite_eq_right,reduceCtorEq,Reg.gpr.injEq,Reg.xmm.injEq,
          ↓reduceDIte,Nat.reduceLT,Reg.count,Nat.reduceAdd,Value.get_mk_setWidth,BitVec.setWidth_eq,cfg_eval,BitVec.reduceEq,
          BitVec.reduceSetWidth,BitVec.reduceSignExtend,BitVec.reduceAppend,BitVec.reduceShiftLeft,BitVec.reduceAdd,BitVec.add_zero,
          ↓reduceIte,index,size,src,sc,dst,div,quotient,mask]
        exact mask)]
    case s7 =>
      rw [Thread.step_inside (F:=ir π) lookup (by change 7<12; decide)]
      simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval,OpOn.eval_out_kernel]
      erw [exec_rip_kernel (by intro t; rfl)]
      rfl
    case base =>
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,dite_eq_right,
        Nat.reduceLT,Reg.count,Nat.reduceAdd,↓reduceDIte]
      exact dst
    case idx =>
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,dite_eq_right,
        Nat.reduceLT,Reg.count,Nat.reduceAdd,↓reduceDIte]
      exact index
    case maskOk =>
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,dite_eq_right,
        Nat.reduceLT,Reg.count,Nat.reduceAdd,↓reduceDIte]
      apply conversionMask
      refine (congrArg (fun x : Value => mxcsrControlBits (x.get 32)=mxcsrControlBits 0x1f80)
        ((selectGet _ _ 2 ?hj).trans ?e)).mpr cur.control
      all_goals try decide
      all_goals
        simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,dite_eq_right,
          Nat.reduceLT,Reg.count,Nat.reduceAdd,↓reduceDIte]
        rfl
    case scaleAt =>
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,dite_eq_right,
        Nat.reduceLT,Reg.count,Nat.reduceAdd,cfg_eval,↓ite_eq_left,↓ite_eq_right]
      change Readable m (v[8].get 64 + (cbwSpec 64 (idivResult
        (cwdSpec ((v[1].get 64).setWidth 32)++(v[1].get 64).setWidth 32) ((v[5].get 64).setWidth 32)).fst <<< 2)) 4
      rw [sc,index,size]
      change Readable m (scale+(0 : BitVec 64)) 4
      rw [show scale+(0 : BitVec 64)=scale by bv_omega]; exact readScale
  obtain ⟨ys,last,b,i⟩ := mulStep xs m s maskAfter scaleAt
  refine ⟨_,front.trans (.succ last (.zero _)),?_,rfl,rfl,by change 9 < 12; decide,rfl,failedStore ys m s (b ▸ base) (i ▸ idx) hole,?regs⟩
  case regs =>
    refine ⟨?_,fun _ => ?_⟩
    · have z : ys[7].get 64=0 := b ▸ base
      rw [←z]
      exact Allocation.knownWord (b:=7) (i:=8) (reg:=7) (x:=ys[7]) rfl rfl rfl (by decide +kernel)
        (Vector.getElem?_eq_getElem (xs:=ys) (by decide))
    · have z : ys[1].get 64=0 := i ▸ idx
      rw [←z]
      exact Allocation.knownWord (b:=7) (i:=8) (reg:=1) (x:=ys[1]) rfl rfl rfl (by decide +kernel)
        (Vector.getElem?_eq_getElem (xs:=ys) (by decide))
  change (Img.image.entry "memory_map_weights").map _=_
  rw [placed]
  change some (π.pc code 71)=_
  decide +kernel

end ProvableZdr.Llama2c.MapWeights.Embedding
