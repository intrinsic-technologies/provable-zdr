import ProvableZdr.Llama2c.Main.Argv.State
import ProvableZdr.Llama2c.Main.StringMemory

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 18000

abbrev flagPtr (v : Regs) (m : KernelData) := memLoad m (word v 15+16) 64
abbrev lenPC : BitVec 64 := 0x40113f
abbrev pushed (sp : BitVec 64) (m : KernelData) := memStore m (sp-8) lenPC

structure FlagInput (f : Flag) (v : Regs) (m : KernelData) : Prop where
  room : word v 15 ≠ word v 3
  slot : Readable m (word v 15+16) 8
  text : CString m (flagPtr v m) f.argument
  wide : ∀ i≤2, Strlen.aligned (flagPtr v m+BitVec.ofNat 64 i) → Readable m (flagPtr v m+BitVec.ofNat 64 i) 8
  retRead : Readable m (word v 4-8) 8
  retWrite : Writable Img.image.code m (word v 4-8) 8
  injective : AllInjective m
  apart : NumDisjoint (flagPtr v m,3) (word v 4-8,8)
  table : Readable m f.address 8
  target : memLoad m f.address 64=f.target
  tableApart : NumDisjoint (f.address,8) (word v 4-8,8)

private theorem beforeLength {f v m} (p : FlagInput f v m) :
    ∃ w, ScopedLe Img.image flagFns 5 (block 4 (b4 Img.place_main) v m) (block 6 (b6 Img.place_main) w m) ∧
      Saved v w ∧ FPKept v w ∧ word w 14=flagPtr v m := by
  have ne : (v[15].get 64 == v[3].get 64)=false := beq_eq_false_iff_ne.mpr p.room
  obtain ⟨u,first,k,x⟩ : ∃ u : Regs, (block 4 (b4 Img.place_main) v m).blockStep Img.image=
      .next (block 5 (b5 Img.place_main) u m) ∧ Keep v u ∧ FPKept v u := by
    unfold block
    rw [Thread.blockStep_enter lookup,b4_eval,cmpSpec_ZF,ne,ite_eq_right (by decide),
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩
  have argv : u[15].get 64=v[15].get 64 := congrArg (Value.get 64) k.2.2.2.2.2.2.1
  have dash : memLoad m (flagPtr v m) 8=45 := by simpa [Flag.argument] using p.text.2.2 0 (by change 0<3; decide)
  have atFlag : Readable m (flagPtr v m) 1 := p.text.2.1.sub (Nat.le_refl _) (by simp [Flag.argument])
  obtain ⟨w,second,kept,y,ptr⟩ : ∃ w : Regs,
      (block 5 (b5 Img.place_main) u m).blockStep Img.image=.next (block 6 (b6 Img.place_main) w m) ∧
      Saved u w ∧ FPKept u w ∧ word w 14=flagPtr v m := by
    unfold block
    rw [Thread.blockStep_enter lookup,b5_eval,argv]
    erw [ite_eq_left p.slot,ite_eq_left atFlag,dash,ite_eq_right (by decide),Thread.transfer_jump_local,
      Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨w,(ScopedLe.block (names:=flagFns) lookup first (by decide : max 1 (counts 4).length≤2) (by change "main"∈flagFns; decide)).trans
    (ScopedLe.block (names:=flagFns) lookup second (by decide : max 1 (counts 5).length≤3) (by change "main"∈flagFns; decide)),(Saved.ofKeep k).trans kept,x.trans y,ptr⟩

private theorem lengthCall (v : Regs) (m : KernelData) (wr : Writable Img.image.code m (word v 4-8) 8) :
    ∃ a : Regs, (block 6 (b6 Img.place_main) v m).blockStep Img.image=.ofOption
        (Thread.enterFn Img.image "strlen" a (pushed (word v 4) m) [.call "main" 7 (some ⟨64,lenPC⟩)]) ∧
      word a 7=word v 14 ∧ word a 4=word v 4-8 ∧ CalleeSavedKept v a ∧ FPKept v a := by
  have pc : Img.place_main.pc code 39=lenPC := by decide +kernel
  unfold word at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b6_eval]; dsimp only
  rw [ite_eq_left wr,pc,Thread.transfer_call_fn]
  exact ⟨_,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

/-- Read the next flag and its dash, run the real strlen, and select the
    handler through the linked jump table. Only the pushed return word changes. -/
theorem flagHandlerScoped (f : Flag) (v : Regs) (m : KernelData) (p : FlagInput f v m) :
    ∃ w, ScopedLe Img.image flagFns 44 (block 4 (b4 Img.place_main) v m) (block f.label f.body w (pushed (word v 4) m)) ∧
      Saved v w ∧ FPKept v w ∧ w[22]=v[22] := by
  obtain ⟨u,front,kept,fpFront,ptr⟩ := beforeLength p
  let sp := word v 4
  let k := pushed sp m
  obtain ⟨a,call,arg,rsp,abi,fpCall⟩ := lengthCall u m (kept.sp ▸ p.retWrite)
  rw [kept.sp] at rsp call
  let c : Strlen.Context := ⟨⟨a,k⟩,2⟩
  have stack : c.rsp=sp-8 := rsp
  have pc : c.ret=lenPC := by unfold Call.ret; rw [stack]; exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ p.retWrite
  have fr : KeptBytes m k [(sp-8,8)] := KeptBytes.store ..
  have text := keptString p.text p.injective fr (fun cell h => by
    obtain rfl := List.mem_singleton.mp h; exact ⟨p.retRead.1,p.apart⟩)
  have atArg : word a 7=flagPtr v m := arg.trans ptr
  have bytes (i : Nat) (hi : i≤2) : Readable k (flagPtr v m+BitVec.ofNat 64 i) 1 := by
    have addr := toNat_add_ofNat text.2.1.1 (show i<f.argument.length+1 by change i<3; omega)
    apply text.2.1.sub <;> rw [addr] <;> change _ ≤ _ <;> simp [Flag.argument] <;> omega
  have span : Strlen.Span k (flagPtr v m) 2 := by
    refine ⟨bytes,fun i n al => fr.readable (p.wide i n al),?_,?_⟩
    · intro i hi
      rw [text.2.2 i (by change i<3; omega)]
      have d : i=0 ∨ i=1 := by omega
      rcases d with rfl|rfl
      · change (45 : BitVec 8) ≠ 0; decide
      · have nz : f.letter ≠ 0 := by cases f <;> decide
        simpa [Flag.argument] using nz
    · exact text.2.2 2 (by change 2<3; decide)
  have pre : Strlen.spec.pre c a k := ⟨⟨rfl,rfl⟩,⟨stack ▸ fr.readable p.retRead,pc ▸ (by decide : lenPC.toNat<Memory.userLimit)⟩,atArg ▸ span⟩
  obtain ⟨o,⟨⟨returns,mem,two⟩,fpLen⟩,go⟩ := ScopedLeaf.call (names:=flagFns) (S:=strlenFP) (c:=c)
    (t:=block 6 (b6 Img.place_main) u m) (args:=a) (m:=k) strlenFPWithin ScopedLeaf.strlen
    (by change "main"∈flagFns; decide) (by decide) lookup call pre
  have run := go (block 7 (b7 Img.place_main) o.values o.store) (by rw [returns.1,pc]; simp)
    (Thread.enter_of_blocks lookup (by rfl) ..)
  change o.store=k at mem
  rw [mem] at run
  have stackAfter : word o.values 4=word u 4 := by rw [returns.2.1,stack,kept.sp]; exact BitVec.sub_add_cancel ..
  have carry := Saved.ofABI (abi.trans returns.2.2) stackAfter
  have r14 := (abi.trans returns.2.2).2.2.2.2.1.trans ptr
  have letter : memLoad k (flagPtr v m+1) 8=f.letter := by simpa [Flag.argument] using text.2.2 1 (by change 1<3; decide)
  have target : memLoad k f.address 64=memLoad m f.address 64 := fr.load_disj p.injective p.table.1 (fun cell h => by obtain rfl := List.mem_singleton.mp h; exact ⟨p.retRead.1,p.tableApart⟩)
  obtain ⟨w,dispatch,k',_,fpAfter⟩ := handlerScoped f o.values k two (r14 ▸ bytes 1 (by decide)) (r14 ▸ letter)
    (fr.readable p.table) (target.trans p.target)
  have all := (front.trans run).trans dispatch
  exact ⟨w,all.mono (by change 5+(max 1 (counts 6).length + (5*2+18+1))+8 ≤ 44; decide),kept.trans (carry.trans (Saved.ofKeep k')),((fpFront.trans fpCall).trans fpLen).trans fpAfter,Basic.Direction.steps Basic.Direction.frozen lookup (b:=4) rfl all.steps⟩

theorem flagHandler (f : Flag) (v : Regs) (m : KernelData) (p : FlagInput f v m) :
    ∃ w, StepsLe Img.image 44 (block 4 (b4 Img.place_main) v m) (block f.label f.body w (pushed (word v 4) m)) ∧
      Saved v w ∧ FPKept v w ∧ w[22]=v[22] := by
  obtain ⟨w,run,saved,fp,df⟩ := flagHandlerScoped f v m p
  exact ⟨w,run.steps,saved,fp,df⟩

end ProvableZdr.Llama2c.Main.Argv
