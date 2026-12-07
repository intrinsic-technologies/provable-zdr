import ProvableZdr.Llama2c.BuildTokenizer.EncodeSort
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringSprintf
import ProvableZdr.Llama2c.Basic.Direction.Frozen
import ProvableZdr.Llama2c.Img.Evals102

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Calls.Tokenizer Musl.Stdio.Formats Musl.Fmt Img.Fn.encode

def pairCell (v : Regs) := word v 5+(word v 15 <<< 2)
def pairSlot (v : Regs) (m : KernelData) (addr : BitVec 64) :=
  memLoad m (word v 13) 64+((memLoad m addr 32).signExtend 64 <<< 3)

def pairPush (v : Regs) (m : KernelData) := memStore m (word v 4-8) (0x404725:BitVec 64)

structure PairRoom (v : Regs) (m : KernelData) : Prop where
  vocab : Readable m (word v 13) 8
  id1 : Readable m (pairCell v) 4
  id2 : Readable m (pairCell v+4) 4
  first : Readable m (pairSlot v m (pairCell v)) 8
  second : Readable m (pairSlot v m (pairCell v+4)) 8
  guard : Writable Img.image.code m (word v 4-8) 8

structure PairArgs (v w : Regs) (m : KernelData) : Prop where
  dst : word w 7=word v 12
  format : word w 6=0x41309b
  first : word w 2=memLoad m (pairSlot v m (pairCell v)) 64
  second : word w 1=memLoad m (pairSlot v m (pairCell v+4)) 64
  zero : word w 0=0
  stack : word w 4=word v 4-8
  kept : RegistersKeptBut [0,1,2,4,6,7] v w

/-- The merge scan loads the adjacent signed IDs, indexes the pointer table
    twice and enters sprintf with the two piece strings in RDX and RCX. -/
theorem enterPair (v : Regs) (m : KernelData) (s : Frames) (r : PairRoom v m) :
    ∃ w, (block 8 b8 v m s).blockStep Img.image=.ofOption
      (Thread.enterFn Img.image "sprintf" w (pairPush v m) (.call "encode" 9 (some ⟨64,0x404725⟩)::s)) ∧ PairArgs v w m := by
  obtain ⟨vocab,id1,id2,first,second,guard⟩ := r
  unfold pairSlot at first second
  unfold pairCell at id1 id2 first second
  unfold word at vocab id1 id2 first second guard
  have pc : Img.place_encode.pc code 45=0x404725 := by decide +kernel
  rw [Thread.blockStep_enter encodeFn,b8_eval]
  simp only [vocab,id1,id2,first,second,guard,↓reduceIte,Thread.transfer_call_fn,pc]
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩⟩

def pairCall (v w : Regs) (m : KernelData) (a b : Nat) : PrintCall :=
  ⟨⟨w,pairPush v m⟩,.pair,piece a,piece b⟩

/-- Two frozen pieces fit in the 57-byte scratch allocation including the zero byte. -/
theorem pairFits {a b : Nat} (ha : a<32000) (hb : b<32000) : (piece a++piece b).length+1≤55 := by
  have left : (piece a).length≤27 := (pieceSize a ha).2.1
  have right : (piece b).length≤27 := (pieceSize b hb).2.1
  simp only [List.length_append]; omega

/-- The actual variadic call, including the return into the merge-key bsearch
    site. Its result store contains the concatenation and its terminator. -/
theorem pairFormat (v : Regs) (m : KernelData) (s : Frames) (a b : Nat) (room : PairRoom v m)
    (admits : ∀ w, PairArgs v w m → Print.SprintfEntry (pairCall v w m a b)) :
    ∃ w, ∃ o : CFG.Output Value KernelData Reg.count, let c := pairCall v w m a b
      StepsLe Img.image (9+(Print.sprintfBound c+1)) (block 8 b8 v m s) (block 9 b9 o.values o.store s) ∧
      PairArgs v w m ∧ c.Returns o ∧ o.values[22]=v[22] ∧ CString o.store (word v 12) (piece a++piece b) ∧
      word o.values 0=BitVec.ofNat 64 (piece a++piece b).length ∧
      KeptBytes m o.store ([(word v 4-8,8)]++[Print.output c,Print.scratch c]) := by
  obtain ⟨w,site,args⟩ := enterPair v m s room
  let c := pairCall v w m a b
  obtain ⟨t,o,enter,run,res,kept⟩ := Print.sprintfWithin c w c.mem ⟨⟨rfl,rfl⟩,admits w args⟩
  let st : Frames := .call "encode" 9 (some ⟨64,0x404725⟩)::s
  have entered : Thread.enterFn Img.image "sprintf" w (pairPush v m) st=some (t.withStack st) := by
    change Thread.enterFn Img.image "sprintf" w (pairPush v m) []=some t at enter
    rw [Thread.enterFn_stack (stack:=[]) st,enter]; rfl
  change _=Thread.Outcome.ofOption (Thread.enterFn Img.image "sprintf" w (pairPush v m) st) at site
  rw [entered] at site
  have first := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn site (by decide : max 1 (counts 8).length≤9)
  have tag : c.ret=0x404725 := by
    change memLoad (pairPush v m) (word w 4) 64=_
    rw [args.stack]; exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ room.guard
  have guard := res.1.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩:Value)) tag)
  have back : Thread.ret Img.image st o=.next (block 9 b9 o.values o.store s) := by
    unfold st
    rw [Thread.ret_call,guard,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func encodeFn]; rfl
  obtain ⟨n,u,cap,path,last⟩ := run.under (Thread.enterFn_stack_eq enter) st
  have tail : StepsLe Img.image (Print.sprintfBound c+1) (t.withStack st) (block 9 b9 o.values o.store s) :=
    ⟨n+1,by omega,path.trans (.succ (last.trans back) (.zero _))⟩
  have walk := first.trans tail
  have bytes : CString o.store (word w 7) (piece a++piece b) := res.2.1
  exact ⟨w,o,walk,args,res.1,Basic.Direction.steps Basic.Direction.frozen encodeFn (b:=8) rfl walk,
    args.dst ▸ bytes,res.2.2,(KeptBytes.store m _ (0x404725:BitVec 64)).trans kept⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
