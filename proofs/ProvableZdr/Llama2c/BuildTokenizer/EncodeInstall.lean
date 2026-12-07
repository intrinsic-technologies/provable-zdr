import ProvableZdr.Llama2c.BuildTokenizer.EncodeSort
import ProvableZdr.Llama2c.BuildTokenizer.EncodeAllocate

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Calls.Tokenizer Mallocng Img.Fn.encode
open Prelude.Execution.CallingConvention (mxcsrControlBits)

def sortCost : Nat := 203+31999*Qsort.buildCost 27+(Qsort.repairBound 27+5)+7+31999*Qsort.extractionCost 27+8

def indexCall (x w : Regs) (k : KernelData) : Qsort.Release := ⟨⟨w,sortPush x k⟩,piece,27⟩

structure SortGeometry (v : Regs) (m : KernelData) (t : Tables) (dst : BitVec 64) (E : HeapEnv) (H : HeapState) : Prop where
  heap : HeapInv E m H
  code : E.code=Img.image.code
  records : Records t H m 32000
  owned : (dst,512000)∈H.allocs
  inj : AllInjective m
  push : Writable Img.image.code m (word v 4-8) 8
  df : v[22].get 1=0
  stack : ∀ x k, Filled m k t dst 32000 → RegistersKeptBut [0,1,2,19] v x →
    ∀ w, SortArgs x w → let c := (indexCall x w k).toCall
      Qsort.Stack c ∧ NumDisjoint (dst,512000) (Qsort.bottom c,2296) ∧
        ∀ i<32000, NumDisjoint (t.ptr m i,(piece i).length+1) (Qsort.bottom c,2296)

def indexWritesAll (sp dst : BitVec 64) : List Range :=
  [(dst,512000),(sp-8,8),(sp-8-2288,2288),(dst,512000)]

/-- Starting at the first nonnull index store, initialize every record, call
    qsort and return to the scratch malloc with the sorted permutation. -/
theorem installIndex {v m t dst E H} (s : Frames) (r : SortGeometry v m t dst E H) (reg : IndexRegs v t dst 0) :
    ∃ y k src, StepsLe Img.image (224000+(5+(3+sortCost+1))+1) (block 48 b48 v m s) (block 2 b2 y k s) ∧
      Sorted k dst src ∧ CalleeSavedKept v y ∧ word y 4=word v 4 ∧ y[22].get 1=0 ∧
      KeptBytes m k (indexWritesAll (word v 4) dst) := by
  have room := indexRoom r.heap r.code r.records r.owned r.inj
  obtain ⟨x,k,init,filled,regs,kept⟩ := fillLoop room s 32000 (i:=0) (by decide) (Filled.empty m t dst) reg
  have sp : word x 4=word v 4 := congrArg (Value.get 64) (kept.get 4 (by decide) (by decide))
  have wr : Writable Img.image.code k (word x 4-8) 8 := sp ▸ filled.frame.writable r.push
  obtain ⟨w,site,args⟩ := sortCall x k s wr
  let c := indexCall x w k
  have base : (Qsort.header c.toCall).base=dst := args.base.trans regs.di
  obtain ⟨stack,array,strings⟩ := r.stack x k filled kept w args
  have push : KeptBytes k c.mem [(c.rsp,8)] := by
    change KeptBytes k (sortPush x k) [(word w 4,8)]
    rw [args.sp]; exact .store ..
  obtain ⟨voc,ids⟩ := sortInput filled r.heap r.code r.inj r.records r.owned push base stack array strings
  have guard : c.ret=0x404a2a := by
    change memLoad (sortPush x k) (word w 4) 64=_
    rw [args.sp]; exact memLoad_memStore_kernel Img.image.code k _ (by decide) (by decide) _ wr
  have direction : c.args[22].get 1=0 := by
    change w[22].get 1=0; rw [args.df,kept.get 22 (by decide) (by decide)]; exact r.df
  have pre : Qsort.publicSpec.pre c w c.mem := ⟨⟨rfl,rfl⟩,args.count.trans regs.count,args.width,args.comparator,stack,voc,guard ▸ (by decide : (0x404a2a#64).toNat<Memory.userLimit),direction⟩
  obtain ⟨entry,o,enter,path,abi,df,sorted,src,permutation⟩ := sort c pre rfl ids
  change Thread.enterFn Img.image "qsort" w c.mem []=some entry at enter
  let st : Frames := .call "encode" 50 (some ⟨64,0x404a2a⟩)::s
  have entered : Thread.enterFn Img.image "qsort" w c.mem st=some (entry.withStack st) := by
    rw [Thread.enterFn_stack (stack:=[]) st,enter]; rfl
  change _=Thread.Outcome.ofOption (Thread.enterFn Img.image "qsort" w c.mem st) at site
  rw [entered] at site
  have callStep := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn site (by decide : max 1 (counts 49).length≤5)
  have pc := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩:Value)) guard)
  have ret : Thread.ret Img.image st o=.next (block 50 b50 o.values o.store s) := by
    unfold st; rw [Thread.ret_call,pc,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func encodeFn]; rfl
  obtain ⟨n,u,lt,run,last⟩ := path.under (Thread.enterFn_stack_eq enter) st
  have sortPath : StepsLe Img.image (3+sortCost+1) (entry.withStack st) (block 50 b50 o.values o.store s) :=
    ⟨n+1,Nat.add_le_add_right lt 1,run.trans (.succ (last.trans ret) (.zero _))⟩
  have jump : ∃ y, (block 50 b50 o.values o.store s).blockStep Img.image=.next (block 2 b2 y o.store s) ∧ RegistersKeptBut [] o.values y := by
    rw [Thread.blockStep_enter encodeFn,b50_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,by program_kept_but⟩
  obtain ⟨y,back,same⟩ := jump
  have initial : CalleeSavedKept v x := by
    refine ⟨?_,?_,?_,?_,?_,?_,savedControls_of_eq ?_ ?_⟩
    all_goals first | exact congrArg (Value.get 64) (kept.get _ (by decide) (by decide))
                    | exact congrArg (fun z : Value => mxcsrControlBits (z.get 32)) (kept.get 39 (by decide) (by decide))
  have passed : CalleeSavedKept x w := by
    refine ⟨?_,?_,?_,?_,?_,?_,savedControls_of_eq ?_ ?_⟩
    all_goals first | exact congrArg (Value.get 64) (args.kept.get _ (by decide) (by decide))
                    | exact congrArg (fun z : Value => mxcsrControlBits (z.get 32)) (args.kept.get 39 (by decide) (by decide))
  have backSaved : CalleeSavedKept o.values y := by
    refine ⟨?_,?_,?_,?_,?_,?_,savedControls_of_eq ?_ ?_⟩
    all_goals first | exact congrArg (Value.get 64) (same.get _ (by decide) (by decide))
                    | exact congrArg (fun z : Value => mxcsrControlBits (z.get 32)) (same.get 39 (by decide) (by decide))
  have restored : word o.values 4=word v 4 := by
    rw [abi.2.1,show c.rsp=word x 4-8 from args.sp,BitVec.sub_add_cancel,sp]
  have frame := (filled.frame.trans push).trans sorted
  have shape : ([(dst,512000)]++[(c.rsp,8)])++Qsort.sortWrites c.toCall=indexWritesAll (word v 4) dst := by
    unfold Qsort.sortWrites Qsort.bottom
    rw [base,show c.rsp=word x 4-8 from args.sp,sp]; rfl
  exact ⟨y,o.store,src,(init.trans (callStep.trans sortPath)).trans (StepsLe.blockAt (F:=ir Img.place_encode) encodeFn back (by decide : max 1 (counts 50).length≤1)),
    base ▸ permutation,((initial.trans passed).trans abi.2.2).trans backSaved,
    (congrArg (Value.get 64) (same.get 4 (by decide) (by decide))).trans restored,
    by rw [same.get 22 (by decide) (by decide),df]; exact direction,shape ▸ frame⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
