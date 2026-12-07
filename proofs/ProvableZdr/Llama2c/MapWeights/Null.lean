import ProvableZdr.Llama2c.MapWeights.Loops
import ProvableZdr.Llama2c.MapWeights.StoreEndpoints

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Img.Fn.memory_map_weights
set_option maxRecDepth 16000

theorem placed : Img.image.entry "memory_map_weights"=some ⟨fn,π⟩ :=
  Image.ofList_entry (code:=Img.code) Img.namesNodup (e:=⟨fn,π⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="memory_map_weights")) rfl

theorem deniedAtNull {m : KernelData} (hole : (Memory.space m).mappingAt? 0=none) {p : BitVec 64}
    (null : p=0) {n : Nat} (size : 0<n) : ¬Writable Img.image.code m p n := by
  subst p
  intro w
  obtain ⟨_,found,_⟩ := w.2.1 0 size
  change (Memory.space m).mappingAt? 0=some _ at found
  rw [hole] at found; contradiction

private theorem Family.storeAddress (f : Family) :
    π.pc code (code.firsts.get f.label+1)=(Allocation.descriptor f.weight).faultPC := by
  cases f <;> decide +kernel

/-- A failed layer-table allocation finishes the LEA then stops on the first
    store, leaving its frame and memory unchanged. -/
theorem Family.nullStore {f : Family} (v : Regs) (m : KernelData) (s : Frames)
    (null : f.destination v=0) (hole : (Memory.space m).mappingAt? 0=none) :
    ∃ u, StepsN Img.image 1 (block f.label f.body v m s) u ∧
      Thread.pc Img.image u=some (Allocation.descriptor f.weight).faultPC ∧ u.stack=s ∧
      u.cursor.store=m ∧ u.index+1 < ((ir π).counts u.label).length ∧ u.fn="memory_map_weights" ∧ u.step Img.image=.stuck ∧ (.descriptor f.weight : Allocation).NullOperands u := by
  have counts' : (ir π).counts f.label=[2,1,2,2,1,2,1] := by cases f <;> rfl
  have denied := deniedAtNull hole null (by decide : 0<8)
  have linked := congrArg some f.storeAddress
  have known : ((Allocation.descriptor f.weight).baseReg,(Allocation.descriptor f.weight).baseReg) ∈
      Allocation.regMap f.label 1 := by cases f <;> decide +kernel
  cases f
  all_goals
    refine ⟨?_,.succ ?step (.zero _),?pc,?stack,?mem,?interior,?name,?stuck,?ops⟩
    case step =>
      rw [Thread.step_inside (F:=ir π) lookup (by change 1<7; decide)]
      dsimp only [block,Cursor.advance]
      simp only [counts',List.getElem_cons_zero,Family.body,b11,b14,b17,b20,b23,b26,b29,
        Block.advance,dialect_eval,OpOn.eval_out_kernel]
      erw [exec_rip_kernel (by intro t; rfl)]
    case ops =>
      refine ⟨?_,fun h => nomatch h⟩
      rw [←null]
      first
        | apply Allocation.knownWord (i:=1) (reg:=2) (x:=v[2]) rfl rfl rfl
        | apply Allocation.knownWord (i:=1) (reg:=0) (x:=v[0]) rfl rfl rfl
      · exact known
      · simp (disch := decide) only [Vector.getElem?_eq_getElem,Vector.getElem_push,Nat.reduceLT,↓reduceDIte,Reg.count,Nat.reduceAdd]
    case interior => change 2 < 7; decide
    case name => rfl
    case stack => rfl
    case mem => rfl
    case pc =>
      change (Img.image.entry "memory_map_weights").map _=_
      rw [placed]; exact linked
    case stuck =>
      rw [Thread.step_inside (F:=ir π) lookup (by change 2<7; decide)]
      simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval]
      erw [movM64R64Effect_exec_kernel _ _ _ rfl]
      rw [ite_eq_right (by
        simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,Reg.count,Nat.reduceAdd,cfg_eval]
        exact denied)]

/-- An unshared classifier attempts its first store immediately on return
    from malloc. The first instruction cannot execute at a null destination. -/
theorem classifierNull (v : Regs) (m : KernelData) (s : Frames) (null : word v 0=0)
    (hole : (Memory.space m).mappingAt? 0=none) :
    let u := block 34 (b34 π) v m s
    Thread.pc Img.image u=some (Allocation.descriptor .classifier).faultPC ∧ u.step Img.image=.stuck ∧
      (.descriptor .classifier : Allocation).NullOperands u := by
  dsimp only
  constructor
  · change (Img.image.entry "memory_map_weights").map _=_
    rw [placed]; rfl
  · refine ⟨?_,?ops⟩
    case ops =>
      refine ⟨?_,fun h => nomatch h⟩
      rw [←null]
      exact Allocation.knownWord (b:=34) (i:=0) (reg:=0) (x:=v[0]) rfl rfl rfl (by decide +kernel)
        (Vector.getElem?_eq_getElem (xs:=v) (by decide))
    have counts' : (ir π).counts 34=[1,2,1,1,0] := rfl
    rw [Thread.step_inside (F:=ir π) lookup (by change 1<5; decide)]
    dsimp only [block,Cursor.advance]
    simp only [counts',List.getElem_cons_zero,b34,Block.advance,dialect_eval]
    erw [movM64R64Effect_exec_kernel _ _ _ rfl]
    rw [ite_eq_right (by
      simp (disch := decide) only [Fin.getElem_fin,Reg.count,cfg_eval]
      exact deniedAtNull hole null (by decide : 0<8))]

end ProvableZdr.Llama2c.MapWeights
