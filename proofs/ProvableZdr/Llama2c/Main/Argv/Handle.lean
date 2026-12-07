import ProvableZdr.Llama2c.Main.Argv.Value

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 18000

def ValueInput (f : Flag) (v : Regs) (m : KernelData) : Prop :=
  match f with
  | .tokenizer => Readable m (word v 15+24) 8 ∧ Writable Img.image.code m (word v 4+16) 8
  | .mode => Readable m (word v 15+24) 8 ∧ Writable Img.image.code m (word v 4+8) 8
  | .temperature => Temperature.MemoryInput v m ∧ Writable Img.image.code m (word v 4+4) 4
  | .seed => IntInput .seed v m
  | .steps => IntInput .steps v m

def Written (f : Flag) (v : Regs) (m n : KernelData) : Prop :=
  match f with
  | .tokenizer => n=memStore m (word v 4+16) (argPtr v m)
  | .mode => n=memStore m (word v 4+8) (argPtr v m)
  | .temperature => memLoad n (word v 4+4) 32=0 ∧ KeptBytes m n (effects .temperature (word v 4)) ∧
      KeptBytes m n [(word v 4-8,8),(word v 4-8672,100),(word v 4-672,664),(word v 4+4,4)]
  | .seed => n=memStore m (word v 4-8) IntFlag.seed.pc
  | .steps => n=memStore m (word v 4-8) IntFlag.steps.pc

def handleCost : Flag → Nat | .temperature => 289 | .seed | .steps => 53 | _ => 4

def iterationFns : Flag → List Sym
  | .tokenizer | .mode => flagFns
  | _ => parserFns

theorem flagMember (f : Flag) {name} (h : name∈flagFns) : name∈iterationFns f := by
  cases f <;> first | exact h | exact List.mem_append_left ("atoi"::Musl.Fmt.Cuts.chain) h

theorem pointerFns (f : Flag) (ptr : f=.tokenizer ∨ f=.mode) : iterationFns f=flagFns := by
  rcases ptr with rfl|rfl <;> rfl

theorem handleInScope (f : Flag) {v m} (h : ValueInput f v m) (controls : f=.temperature → Temperature.Controls v) :
    ∃ w n, ScopedLe Img.image (iterationFns f) (handleCost f) (block f.label f.body v m) (block 11 (b11 Img.place_main) w n) ∧
      Changed f v w ∧ Written f v m n ∧ w[39].get 32=v[39].get 32 ∧ (f=.tokenizer ∨ f=.mode → FPKept v w) := by
  cases f with
  | tokenizer =>
    obtain ⟨w,step,state,fp⟩ := pointerValueScoped .tokenizer v m h.1 h.2
    exact ⟨w,_,step,state,rfl,congrArg (Value.get 32) fp.mx,fun _ => fp⟩
  | mode =>
    obtain ⟨w,step,state,fp⟩ := pointerValueScoped .mode v m h.1 h.2
    exact ⟨w,_,step,state,rfl,congrArg (Value.get 32) fp.mx,fun _ => fp⟩
  | seed =>
    obtain ⟨w,step,state,fp⟩ := intValueScoped .seed v m h
    exact ⟨w,_,step,state,rfl,congrArg (Value.get 32) fp.mx,by simp⟩
  | steps =>
    obtain ⟨w,step,state,fp⟩ := intValueScoped .steps v m h
    exact ⟨w,_,step,state,rfl,congrArg (Value.get 32) fp.mx,by simp⟩
  | temperature =>
    obtain ⟨w,n,run,zero,sp,kept,mx,_,writes,tight⟩ := Temperature.storedScopedWithFrame ⟨h.1,controls rfl⟩ h.2
    have k := Saved.ofABI kept sp
    exact ⟨w,n,run,⟨k.bx,k.sp,k.bp,k.steps,k.seed,k.ptr,k.controls⟩,⟨zero,writes,tight⟩,mx,by simp⟩

theorem handleScoped (f : Flag) {v m} (h : ValueInput f v m) (controls : f=.temperature → Temperature.Controls v) :
    ∃ w n, StepsLe Img.image (handleCost f) (block f.label f.body v m) (block 11 (b11 Img.place_main) w n) ∧
      Changed f v w ∧ Written f v m n ∧ w[39].get 32=v[39].get 32 ∧ (f=.tokenizer ∨ f=.mode → FPKept v w) ∧
      (f=.tokenizer ∨ f=.mode → ScopedLe Img.image flagFns (handleCost f) (block f.label f.body v m) (block 11 (b11 Img.place_main) w n)) := by
  obtain ⟨w,n,path,changed,effect,mx,fp⟩ := handleInScope f h controls
  exact ⟨w,n,path.steps,changed,effect,mx,fp,fun ptr => pointerFns f ptr ▸ path⟩

theorem handle (f : Flag) {v m} (h : ValueInput f v m) (controls : f=.temperature → Temperature.Controls v) :
    ∃ w n, StepsLe Img.image (handleCost f) (block f.label f.body v m) (block 11 (b11 Img.place_main) w n) ∧
      Changed f v w ∧ Written f v m n ∧ w[39].get 32=v[39].get 32 ∧ (f=.tokenizer ∨ f=.mode → FPKept v w) := by
  obtain ⟨w,n,step,changed,writes,mx,fp,_⟩ := handleScoped f h controls
  exact ⟨w,n,step,changed,writes,mx,fp⟩

/-- Release argc fixes both parser sentinels at argv+80. Only the fifth
    increment reaches the seed test. The same comparison guards earlier pairs. -/
theorem advanceScoped {i : Fin 5} {base sp v start} (cursor : Cursor base sp i.val start)
    (changed : Changed (flag i) start v) (m : KernelData) :
    let j := i.val+1
    ∃ w, ScopedLe Img.image flagFns 3 (block 11 (b11 Img.place_main) v m)
      (if j=5 then block 12 (b12 Img.place_main) w m else block 4 (b4 Img.place_main) w m) ∧
      Cursor base sp j w ∧ FPKept v w ∧ word w 53=word v 53 := by
  have ptr := changed.ptr.trans cursor.cursor
  have bp := changed.bp.trans cursor.bp
  have seed : word v 13=(if i.val+1≤3 then 0 else 1) := by
    rw [changed.seed,cursor.seed]
    exact (show ∀ j : Fin 5, (if flag j=.seed then 1 else if j.val≤3 then 0 else 1 : BitVec 64)=
      (if j.val+1≤3 then 0 else 1) by decide +kernel) i
  have steps : word v 12=(if i.val+1≤4 then 256 else 512) := by
    rw [changed.steps,cursor.steps]
    exact (show ∀ j : Fin 5, (if flag j=.steps then 512 else if j.val≤4 then 256 else 512 : BitVec 64)=
      (if j.val+1≤4 then 256 else 512) by decide +kernel) i
  have inc : word v 15+16=base+BitVec.ofNat 64 (16*(i.val+1)) := by
    rw [ptr,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have eq : (word v 15+16 == word v 5) = decide (i.val+1=5) := by
    apply Bool.eq_iff_iff.mpr
    rw [inc,bp,beq_iff_eq,decide_eq_true_eq,BitVec.add_right_inj]
    exact (show ∀ j : Fin 5, BitVec.ofNat 64 (16*(j.val+1))=80 ↔ j.val+1=5 by decide +kernel) i
  obtain ⟨w,go,live,fp,fs⟩ : ∃ w : Regs,
      (block 11 (b11 Img.place_main) v m).blockStep Img.image=.next
        (if i.val+1=5 then block 12 (b12 Img.place_main) w m else block 4 (b4 Img.place_main) w m) ∧
      Cursor base sp (i.val+1) w ∧ FPKept v w ∧ word w 53=word v 53 := by
    unfold word at eq
    unfold block
    rw [Thread.blockStep_enter lookup,b11_eval,cmpSpec_ZF,eq]
    by_cases end_ : i.val+1=5
    all_goals simp only [end_,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    · rw [end_] at inc seed steps
      exact ⟨_,rfl,⟨changed.sp.trans cursor.stack,changed.bx.trans cursor.bx,bp,inc,seed,steps⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
    · exact ⟨_,rfl,⟨changed.sp.trans cursor.stack,changed.bx.trans cursor.bx,bp,inc,seed,steps⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨w,ScopedLe.block lookup go (by decide : max 1 (counts 11).length≤3) (by change "main"∈flagFns; decide),live,fp,fs⟩

theorem advance {i : Fin 5} {base sp v start} (cursor : Cursor base sp i.val start)
    (changed : Changed (flag i) start v) (m : KernelData) :
    let j := i.val+1
    ∃ w, StepsLe Img.image 3 (block 11 (b11 Img.place_main) v m)
      (if j=5 then block 12 (b12 Img.place_main) w m else block 4 (b4 Img.place_main) w m) ∧
      Cursor base sp j w ∧ FPKept v w ∧ word w 53=word v 53 := by
  obtain ⟨w,run,cur,fp,fs⟩ := advanceScoped (i:=i) cursor changed m
  exact ⟨w,run.steps,cur,fp,fs⟩

end ProvableZdr.Llama2c.Main.Argv
