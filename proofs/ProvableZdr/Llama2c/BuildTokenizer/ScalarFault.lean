import ProvableZdr.Llama2c.Musl.Stdio.ReadPositive

namespace ProvableZdr.Llama2c.BuildTokenizer.ScalarFault
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
set_option maxRecDepth 8192

private theorem lookup : image.func "__stdio_read" = some (Fn.__stdio_read.ir place___stdio_read) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__stdio_read.fn,place___stdio_read⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdio_read")) rfl

private theorem placed : image.entry "__stdio_read" = some ⟨Fn.__stdio_read.fn,place___stdio_read⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_read.fn,place___stdio_read⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdio_read")) rfl

/-- Contents of the current instruction's scope needed by the indexed
    store at 0x40eff0. R12 is the null destination and RBP the byte count.
    The loaded byte is present even though the destination is unmapped. -/
structure LastByte (t : Thread KernelData) (byte : BitVec 8) : Prop where
  pc : Thread.pc image t = some 0x40eff0
  fn : t.fn = "__stdio_read"
  label : t.label = 14
  index : t.index = 3
  r12 : t.cursor.scope[12]? = some ⟨64,0⟩
  rbp : t.cursor.scope[5]? = some ⟨64,1⟩
  al : t.cursor.scope[58]? = some ⟨64,byte.setWidth 64⟩

def taken (v : Regs) (m : KernelData) := memStore m (word v 3+8) (word v 2+1)

/-- The callback publishes rpos+1 and reads the byte before the faulting
    write. The return address and outer stack are untouched by this block. -/
theorem lastStoreAfter (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r12 : v[12]=⟨64,0⟩) (rbp : v[5]=⟨64,1⟩)
    (cursor : Writable image.code m (word v 3+8) 8) (src : Readable m (word v 2) 1) :
    ∃ t, StepsN image 3 ((Musl.Stdio.ReadReply.block 14 Fn.__stdio_read.b14 v m).withStack s) t ∧
      LastByte t (memLoad (taken v m) (word v 2) 8) ∧ t.stack=s ∧ t.cursor.store=taken v m ∧
      ∀ k, (Memory.space k).mappingAt? 0 = none → (t.withStore k).step image = .stuck := by
  have null : word v 12=0 := congrArg (Value.get 64) r12
  have one : word v 5=1 := congrArg (Value.get 64) rbp
  have counts : (Fn.__stdio_read.ir place___stdio_read).counts 14=[2,1,2,1,0] := rfl
  have fr : KeptBytes m (taken v m) [(word v 3+8,8)] := KeptBytes.store ..
  have readable := fr.readable src
  refine ⟨?_,.succ (b:=?_) ?s1 (.succ (b:=?_) ?s2 (.succ ?s3 (.zero _))),?last,?stack,?mem,?stuck⟩
  case s1 =>
    rw [Thread.step_inside (F:=Fn.__stdio_read.ir place___stdio_read) lookup (by change 1<5; decide)]
    dsimp only [Thread.withStack,Musl.Stdio.ReadReply.block,Cursor.advance]
    simp only [counts,List.getElem_cons_zero,Fn.__stdio_read.b14,Block.advance,dialect_eval,OpOn.eval_out_kernel]
    erw [exec_rip_kernel (by intro t; rfl)]
  case s2 =>
    rw [Thread.step_inside (F:=Fn.__stdio_read.ir place___stdio_read) lookup (by change 2<5; decide)]
    simp only [counts,List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval]
    erw [movM64R64Effect_exec_kernel _ _ _ rfl]
    rw [ite_eq_left (by
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,dite_eq_right,Reg.count,Nat.reduceAdd,BitVec.reduceEq,
        cfg_eval,BitVec.reduceSignExtend,BitVec.reduceSetWidth,↓reduceIte]
      exact cursor)]
  case s3 =>
    rw [Thread.step_inside (F:=Fn.__stdio_read.ir place___stdio_read) lookup (by change 3<5; decide)]
    simp only [counts,List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval,OpOn.eval_out_kernel]
    erw [exec_load_kernel (by intro t; rfl)]
    rw [ite_eq_left (by
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,dite_eq_right,Reg.count,Nat.reduceAdd,BitVec.reduceEq,
        cfg_eval,BitVec.reduceSignExtend,BitVec.reduceSetWidth,↓reduceIte]
      exact readable)]
  case last =>
    constructor
    · unfold Thread.pc Thread.nextAddr
      rw [placed]
      change some (place___stdio_read.pc Fn.__stdio_read.code 61) = _
      rfl
    · rfl
    · rfl
    · rfl
    all_goals
      simp (disch := decide) only [Vector.getElem?_eq_getElem,Vector.getElem_push,Nat.reduceLT,↓reduceDIte,
        Fin.getElem_fin,dite_eq_left,dite_eq_right,Reg.count,Nat.reduceAdd,BitVec.reduceEq,cfg_eval,↓reduceIte,BitVec.reduceSignExtend,
        BitVec.reduceSetWidth]
    · exact congrArg some r12
    · exact congrArg some rbp
    · rfl
  case stack => rfl
  case mem =>
    simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,dite_eq_right,Reg.count,Nat.reduceAdd,BitVec.reduceEq,cfg_eval,BitVec.reduceSignExtend,BitVec.reduceSetWidth,↓reduceIte]
    rfl
  case stuck =>
    intro k hole
    dsimp only [Thread.withStore]
    rw [Thread.step_inside (F:=Fn.__stdio_read.ir place___stdio_read) lookup (by change 4<5; decide)]
    simp only [counts,List.getElem_cons_succ,List.getElem_cons_zero,Cursor.advance,Block.advance,dialect_eval]
    erw [movM8R8Effect_exec_kernel]
    rw [ite_eq_right (by
      simp (disch := decide) only [Vector.getElem_push,Fin.getElem_fin,dite_eq_left,dite_eq_right,Reg.count,Nat.reduceAdd,BitVec.reduceEq,
        cfg_eval,BitVec.reduceSignExtend,BitVec.reduceSetWidth,↓reduceIte]
      change ¬Writable image.code k (word v 12 + word v 5 - 1) 1
      rw [null,one]
      intro writable
      obtain ⟨_,found,_⟩ := writable.2.1 0 (by decide)
      change (Memory.space k).mappingAt? 0 = some _ at found
      rw [hole] at found; contradiction)]

theorem lastStore (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r12 : v[12]=⟨64,0⟩) (rbp : v[5]=⟨64,1⟩)
    (cursor : Writable image.code m (word v 3+8) 8) (src : Readable m (word v 2) 1)
    (page : (Memory.space m).mappingAt? 0 = none) :
    ∃ t, StepsN image 3 ((Musl.Stdio.ReadReply.block 14 Fn.__stdio_read.b14 v m).withStack s) t ∧
      LastByte t (memLoad (taken v m) (word v 2) 8) ∧ t.stack=s ∧ t.cursor.store=taken v m ∧
      t.step image=.stuck := by
  obtain ⟨t,walk,last,stack,mem,blocked⟩ := lastStoreAfter v m s r12 rbp cursor src
  refine ⟨t,walk,last,stack,mem,?_⟩
  have hole : (Memory.space t.cursor.store).mappingAt? 0 = none := by
    rw [mem,(show KeptBytes m (taken v m) [(word v 3+8,8)] from KeptBytes.store ..).space]; exact page
  simpa only [Thread.withStore_eq_self (t:=t) rfl] using blocked _ hole

end ProvableZdr.Llama2c.BuildTokenizer.ScalarFault
