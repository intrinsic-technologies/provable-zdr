import ProvableZdr.Llama2c.BuildTokenizer.BuildReads
import ProvableZdr.Llama2c.BuildTokenizer.StoreCertificates
import LinuxUserProofs.VM.CallContract

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer
set_option maxRecDepth 8192

private theorem placed : Img.image.entry "build_tokenizer"=some ⟨fn,Img.place_build_tokenizer⟩ :=
  Image.ofList_entry (code:=Img.code) Img.namesNodup (e:=⟨fn,Img.place_build_tokenizer⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="build_tokenizer")) rfl

/-- After malloc(length+1), the first store through a null vocabulary table
    faults before the fread call. RAX may itself be zero or nonzero. -/
theorem tableStore (v : Regs) (m : KernelData) (s : Frames) (null : word v 14=0)
    (hole : (Memory.space m).mappingAt? 0=none) :
    ∃ u, StepsN Img.image 3 (block 17 b17 v m s) u ∧ Thread.pc Img.image u=some 0x4044a4 ∧
      u.stack=s ∧ u.cursor.store=m ∧ u.cursor.scope[14]?=some v[14] ∧ u.step Img.image=.stuck ∧
      u.fn="build_tokenizer" ∧ u.label=17 ∧ u.index=3 := by
  have counts' : (ir Img.place_build_tokenizer).counts 17=[2,2,2,1,2,3] := rfl
  have denied : ¬Writable Img.image.code m (word v 14) 8 := by
    rw [null]
    intro w
    obtain ⟨_,found,_⟩ := w.2.1 0 (by decide)
    change (Memory.space m).mappingAt? 0=some _ at found
    rw [hole] at found; contradiction
  refine ⟨?_,.succ (b:=?_) ?s1 (.succ (b:=?_) ?s2 (.succ ?s3 (.zero _))),?pc,?stack,?mem,?base,?stuck,?pos⟩
  case s1 =>
    rw [Thread.step_inside (F:=ir Img.place_build_tokenizer) lookup (by change 1<6; decide)]
    dsimp only [block,Cursor.advance]
    simp only [counts',List.getElem_cons_zero,b17,Block.advance,dialect_eval,OpOn.eval_out_kernel]
    erw [exec_rip_kernel (by intro t; rfl)]
  case s2 =>
    rw [Thread.step_inside (F:=ir Img.place_build_tokenizer) lookup (by change 2<6; decide)]
    simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval,OpOn.eval_out_kernel]
    erw [exec_rip_kernel (by intro t; rfl)]
  case s3 =>
    rw [Thread.step_inside (F:=ir Img.place_build_tokenizer) lookup (by change 3<6; decide)]
    simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval,OpOn.eval_out_kernel]
    erw [exec_rip_kernel (by intro t; rfl)]
  case pc =>
    change (Img.image.entry "build_tokenizer").map _=_
    rw [placed]
    change some (Img.place_build_tokenizer.pc code 125)=_
    rfl
  case pos => exact ⟨rfl,rfl,rfl⟩
  case stack => rfl
  case mem => rfl
  case base =>
    simp (disch := decide) only [Vector.getElem?_eq_getElem,Vector.getElem_push,Nat.reduceLT,↓reduceDIte,
      Reg.count,Nat.reduceAdd]
  case stuck =>
    rw [Thread.step_inside (F:=ir Img.place_build_tokenizer) lookup (by change 4<6; decide)]
    simp only [counts',List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval]
    erw [movM64R64Effect_exec_kernel _ _ _ rfl]
    rw [ite_eq_right (by
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,Reg.count,
        Nat.reduceAdd,cfg_eval,↓reduceIte]
      exact denied)]

/-- The first store uses R14's represented address-size projection, which
    is the word preserved across the allocator's return. -/
theorem tableOperands (v : Regs) (m : KernelData) (s : Frames) (null : word v 14=0)
    (hole : (Memory.space m).mappingAt? 0=none) :
    ∃ u, StepsN Img.image 3 (block 17 b17 v m s) u ∧ Thread.pc Img.image u=some 0x4044a4 ∧
      u.stack=s ∧ u.cursor.store=m ∧ u.step Img.image=.stuck ∧ Represented.WordAt u 14 0 ∧
      (Memory.space u.cursor.store).mappingAt? 0=none := by
  obtain ⟨u,run,pc,stack,mem,r14,stuck,fn,label,index⟩ := tableStore v m s null hole
  exact ⟨u,run,pc,stack,mem,stuck,Represented.table fn label index r14 null (mem ▸ hole)⟩

theorem tableCertificate {tid u} (pc : Thread.pc Img.image u=some 0x4044a4)
    (r14 : Represented.WordAt u 14 0) (stuck : u.step Img.image=.stuck)
    (hole : (Memory.space u.cursor.store).mappingAt? 0=none) (cur : CallsTaskEntry u.cursor.store tid)
    (process : FaultProcess u.cursor.store tid) (low : VectorNull.LowPages (Memory.space u.cursor.store)) :
    Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u) :=
  NullStore.thread .table pc r14 stuck hole cur.current process low

end ProvableZdr.Llama2c.BuildTokenizer.Build
