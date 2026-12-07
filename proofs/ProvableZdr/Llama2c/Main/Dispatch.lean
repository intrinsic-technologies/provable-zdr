import ProvableZdr.Llama2c.Main.Parse
import ProvableZdr.Llama2c.Basic.Direction.Frozen

namespace ProvableZdr.Llama2c.Main
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 20000

private theorem targetBlock (f : Flag) : (ir Img.place_main).blocks f.label=some f.body := by cases f <;> rfl

private def preserved : List (Fin Reg.count) := [3,4,5,12,13,14,15,53,39,22,48,50,51]

private theorem passthrough (v : Regs) (a b c d : Value) (args : Vector (Fin 59) Reg.count)
    (ok : preserved.all (fun i => args[i].val==i.val)=true) :
    let w := Values.select ((((v.push a).push b).push c).push d) args
    Keep v w ∧ w[22]=v[22] ∧ FPKept v w := by
  have atReg (i : Fin Reg.count) (hi : i∈preserved) :
      (Values.select ((((v.push a).push b).push c).push d) args)[i]=v[i] := by
    have eq := beq_iff_eq.mp (List.all_eq_true.mp ok i hi)
    change (Values.select _ args)[i.val]=v[i.val]
    rw [Values.getElem_select]
    change ((((v.push a).push b).push c).push d)[args[i].val]=v[i.val]
    simp (disch := have := i.isLt; change i.val<55 at this; omega) only [eq,Vector.getElem_push_lt]
  exact ⟨⟨atReg 3 (by decide),atReg 4 (by decide),atReg 5 (by decide),atReg 12 (by decide),atReg 13 (by decide),
    atReg 14 (by decide),atReg 15 (by decide),Prod.ext (congrArg (Value.get 64) (atReg 53 (by decide)))
      (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) (atReg 39 (by decide)))⟩,
    atReg 22 (by decide),⟨atReg 39 (by decide),atReg 48 (by decide),atReg 50 (by decide),atReg 51 (by decide)⟩⟩

private def indices : Vector (Fin 59) Reg.count :=
  RegMap.args [(0,55),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),
    (13,13),(14,14),(15,15),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),
    (31,31),(32,32),(39,39),(40,40),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),
    (50,50),(51,51),(53,53),(54,54)] 59

private theorem keepsIndices : preserved.all (fun i => indices[i].val==i.val)=true := by decide +kernel

private def switchArgs (v : Regs) (m : KernelData) : Regs :=
  Values.select ((((v.push ⟨64,lane v⟩).push ⟨1,0⟩).push ⟨64,loaded v m⟩).push ⟨1,0⟩) indices

private theorem resolved {n : Nat} {T : Type} {e : Edge Target Target.sig n}
    {x : Option (Edge Target Target.sig n)} {yes : Edge Target Target.sig n → T} {no : Unit → T}
    (h : x=some e) : Terminator.eval_switchBr.match_1 (fun _ => T) x yes no = yes e := by
  cases h
  rfl

private theorem stepLocal {img : Image KernelData} {F : Func KernelData} {src dest : Nat}
    {before after : Body KernelData} {v w : Regs} {m : KernelData}
    (found : img.func "main"=some F) (target : F.blocks dest=some after)
    (evaluated : before.eval (dialect img.code) v m = .jump ⟨.local dest,w,m⟩) :
    (block src before v m).blockStep img=.next (block dest after w m) := by
  unfold block
  rw [Thread.blockStep_enter found,evaluated,Thread.transfer_jump_local,Thread.enter_of_blocks found target]
  rfl

theorem_by guardEval (cm : CodeMap) (π : Placement) (v : Regs) (m : KernelData)
    (guard : Readable m (tableAddress v) 8 ∧ (loaded v m).toNat<Memory.userLimit) :
    (b9 π).eval (dialect cm) v m = _ := by
  rewrite [switch_eval]
  simp only [loaded,tableAddress,lane] at guard
  rewrite [ite_eq_left guard]
  rfl

theorem_by targetEval (cm : CodeMap) (π : Placement) (v : Regs) (m : KernelData) (dest : Nat)
    (guard : Readable m (tableAddress v) 8 ∧ (loaded v m).toNat<Memory.userLimit)
    (edge : ∀ {n} (args : Vector (Fin n) Reg.count),
      @List.lookup Nat _ (instBEqOfDecidableEq (α:=Nat)) ((dialect (σ:=KernelData) cm).key ⟨64,loaded v m⟩)
        (tableEdges π code [41,52,40,38,36,34,32,31,10] args)=some ⟨.local dest,args⟩) :
    (b9 π).eval (dialect cm) v m = _ := by
  refine (guardEval cm π v m guard).trans ?_
  simp only [loaded,tableAddress,lane] at edge
  apply resolved (e:=⟨.local dest,_⟩)
  exact edge _

/-- Execute the indexed jump into the release flag handler. -/
theorem dispatchFP (f : Flag) (v : Regs) (m : KernelData)
    (guard : Readable m (tableAddress v) 8 ∧ (loaded v m).toNat<Memory.userLimit)
    (edge : ∀ {n} (args : Vector (Fin n) Reg.count),
      @List.lookup Nat _ (instBEqOfDecidableEq (α:=Nat)) ((dialect (σ:=KernelData) Img.image.code).key ⟨64,loaded v m⟩)
        (tableEdges Img.place_main code [41,52,40,38,36,34,32,31,10] args)=some ⟨.local f.label,args⟩) :
    ∃ w, StepsLe Img.image 2 (block 9 (b9 Img.place_main) v m) (block f.label f.body w m) ∧
      Keep v w ∧ w[22]=v[22] ∧ FPKept v w := by
  have step := stepLocal (src:=9) lookup (targetBlock f) (targetEval Img.image.code Img.place_main v m f.label guard edge)
  exact ⟨switchArgs v m,StepsLe.blockAt (img:=Img.image) (F:=ir Img.place_main) (f:="main") (b:=9)
    (args:=v) (body:=b9 Img.place_main) (m:=m) (stack:=[]) (u:=block f.label f.body (switchArgs v m) m)
    (n:=2) lookup step (by decide : max 1 (counts 9).length≤2),
    passthrough v ⟨64,lane v⟩ ⟨1,0⟩ ⟨64,loaded v m⟩ ⟨1,0⟩ indices keepsIndices⟩

theorem dispatch (f : Flag) (v : Regs) (m : KernelData)
    (guard : Readable m (tableAddress v) 8 ∧ (loaded v m).toNat<Memory.userLimit)
    (edge : ∀ {n} (args : Vector (Fin n) Reg.count),
      @List.lookup Nat _ (instBEqOfDecidableEq (α:=Nat)) ((dialect (σ:=KernelData) Img.image.code).key ⟨64,loaded v m⟩)
        (tableEdges Img.place_main code [41,52,40,38,36,34,32,31,10] args)=some ⟨.local f.label,args⟩) :
    ∃ w, StepsLe Img.image 2 (block 9 (b9 Img.place_main) v m) (block f.label f.body w m) ∧
      Keep v w ∧ w[22]=v[22] := by
  obtain ⟨w,run,kept,df,_⟩ := dispatchFP f v m guard edge
  exact ⟨w,run,kept,df⟩

/-- From strlen's result, execute all three parsing blocks and arrive at
    the argument handler selected by the two-byte release flag. -/
theorem handlerScoped (f : Flag) (v : Regs) (m : KernelData) (len : word v 0=2)
    (read : Readable m (word v 14+1) 1) (letter : memLoad m (word v 14+1) 8=f.letter)
    (table : Readable m f.address 8) (target : memLoad m f.address 64=f.target) :
    ∃ w, ScopedLe Img.image flagFns 8 (block 7 (b7 Img.place_main) v m) (block f.label f.body w m) ∧ Keep v w ∧ w[22]=v[22] ∧ FPKept v w := by
  obtain ⟨a,toJump,first,x,guard,edge⟩ := takeFlagScoped f v m len read letter table target
  obtain ⟨w,move,kept,_,y⟩ := dispatchFP f a m guard edge
  have run := toJump.trans (ScopedLe.ofBound (names:=flagFns) move lookup (by change 2≤max 1 (counts 9).length; decide)
    (by change "main"∈flagFns; decide))
  exact ⟨w,run,first.trans kept,Basic.Direction.steps Basic.Direction.frozen lookup (b:=7) rfl run.steps,x.trans y⟩

theorem handlerFP (f : Flag) (v : Regs) (m : KernelData) (len : word v 0=2)
    (read : Readable m (word v 14+1) 1) (letter : memLoad m (word v 14+1) 8=f.letter)
    (table : Readable m f.address 8) (target : memLoad m f.address 64=f.target) :
    ∃ w, StepsLe Img.image 8 (block 7 (b7 Img.place_main) v m) (block f.label f.body w m) ∧ Keep v w ∧ w[22]=v[22] ∧ FPKept v w := by
  obtain ⟨w,run,keep,df,fp⟩ := handlerScoped f v m len read letter table target
  exact ⟨w,run.steps,keep,df,fp⟩

theorem handler (f : Flag) (v : Regs) (m : KernelData) (len : word v 0=2)
    (read : Readable m (word v 14+1) 1) (letter : memLoad m (word v 14+1) 8=f.letter)
    (table : Readable m f.address 8) (target : memLoad m f.address 64=f.target) :
    ∃ w, StepsLe Img.image 8 (block 7 (b7 Img.place_main) v m) (block f.label f.body w m) ∧ Keep v w ∧ w[22]=v[22] := by
  obtain ⟨w,run,kept,df,_⟩ := handlerFP f v m len read letter table target
  exact ⟨w,run,kept,df⟩

end ProvableZdr.Llama2c.Main
