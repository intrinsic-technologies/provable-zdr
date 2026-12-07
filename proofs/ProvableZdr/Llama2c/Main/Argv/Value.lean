import ProvableZdr.Llama2c.Main.Argv.State
import ProvableZdr.Llama2c.Main.ScopedParser

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 18000

abbrev argPtr (v : Regs) (m : KernelData) := memLoad m (word v 15+24) 64

inductive IntFlag where | seed | steps
namespace IntFlag
def flag : IntFlag → Flag | .seed => .seed | .steps => .steps
def pc : IntFlag → BitVec 64 | .seed => 0x401309 | .steps => 0x401341
def next : IntFlag → Nat | .seed => 35 | .steps => 39
noncomputable def body : IntFlag → Body KernelData | .seed => b35 Img.place_main | .steps => b39 Img.place_main
def first : IntFlag → Fin 10 | .seed => 1 | .steps => 5
def rest : IntFlag → List (Fin 10) | .seed => [] | .steps => [1,2]
def value : IntFlag → BitVec 64 | .seed => 1 | .steps => 512
end IntFlag

/-- The only option registers changed by the handlers are the seed and step
    count. All five handlers resume at the same argv increment. -/
structure Changed (f : Flag) (v w : Regs) : Prop where
  bx : word w 3=word v 3
  sp : word w 4=word v 4
  bp : word w 5=word v 5
  steps : word w 12=(if f=.steps then 512 else word v 12)
  seed : word w 13=(if f=.seed then 1 else word v 13)
  ptr : word w 15=word v 15
  ctrl : savedControls w=savedControls v

structure IntInput (f : IntFlag) (v : Regs) (m : KernelData) : Prop where
  argv : Readable m (word v 15+24) 8
  slot : Readable m (word v 4-8) 8
  write : Writable Img.image.code m (word v 4-8) 8
  digits : Atoi.Digits (memStore m (word v 4-8) f.pc) (argPtr v m) (f.first::f.rest)

private theorem intPC : Img.place_main.pc code 141=IntFlag.seed.pc ∧ Img.place_main.pc code 151=IntFlag.steps.pc := by decide +kernel

private theorem intCall (f : IntFlag) (v : Regs) (m : KernelData) (h : IntInput f v m) :
    ∃ a : Regs, (block f.flag.label f.flag.body v m).blockStep Img.image=.ofOption
        (Thread.enterFn Img.image "atoi" a (memStore m (word v 4-8) f.pc) [.call "main" f.next (some ⟨64,f.pc⟩)]) ∧
      word a 7=argPtr v m ∧ word a 4=word v 4-8 ∧ CalleeSavedKept v a ∧ FPKept v a := by
  have rd := h.argv; have wr := h.write
  unfold word at rd wr
  cases f <;> simp only [IntFlag.flag,Flag.body,Flag.label,block,Thread.blockStep_enter lookup]
  all_goals first | rw [b34_eval] | rw [b38_eval]
  all_goals dsimp only
  all_goals rw [ite_eq_left rd,ite_eq_left wr,Thread.transfer_call_fn]
  all_goals first | rw [intPC.1] | rw [intPC.2]
  all_goals exact ⟨_,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

theorem intValueScoped (f : IntFlag) (v : Regs) (m : KernelData) (h : IntInput f v m) :
    let k := memStore m (word v 4-8) f.pc
    ∃ w, ScopedLe Img.image parserFns 53 (block f.flag.label f.flag.body v m) (block 11 (b11 Img.place_main) w k) ∧
      Changed f.flag v w ∧ FPKept v w := by
  let k := memStore m (word v 4-8) f.pc
  obtain ⟨a,call,ptr,sp,abi,fpCall⟩ := intCall f v m h
  let c : Atoi.Context := ⟨⟨a,k⟩,f.first,f.rest⟩
  have rsp : c.rsp=word v 4-8 := sp
  have pc : c.ret=f.pc := by
    unfold Call.ret; rw [rsp]; exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ h.write
  have rd : Readable k (word v 4-8) 8 := (KeptBytes.store m (word v 4-8) f.pc).readable h.slot
  have pre : Atoi.spec.pre c a k := ⟨⟨rfl,rfl⟩,⟨rsp ▸ rd,pc ▸ (by cases f <;> decide +kernel : f.pc.toNat<Memory.userLimit)⟩,ptr ▸ h.digits⟩
  obtain ⟨o,⟨⟨ret,store,res⟩,fpFn⟩,back⟩ := ScopedLeaf.call (names:=parserFns) (S:=atoiFP) (c:=c)
    (t:=block f.flag.label f.flag.body v m) (args:=a) (m:=k) atoiFPWithin ScopedLeaf.atoi
    (by change "main"∈parserFns; decide) (by decide) lookup call pre
  have ent : Thread.enter Img.image "main" f.next o.values o.store []=some (block f.next f.body o.values o.store) := by
    rw [Thread.enter_of_func lookup]; cases f <;> rfl
  have run := back _ (by rw [ret.1,pc]; simp) ent
  change o.store=k at store; rw [store] at run
  have carry := abi.trans ret.2.2
  have stack : word o.values 4=word v 4 := by rw [ret.2.1,rsp,BitVec.sub_add_cancel]
  have val : o.values[0].get 64=f.value := res.trans (by
    change (-(f.first::f.rest).foldl Atoi.accum 0).setWidth 64=f.value
    cases f <;> decide +kernel)
  obtain ⟨w,go,shape,fp⟩ : ∃ w : Regs,
      (block f.next f.body o.values k).blockStep Img.image=.next (block 11 (b11 Img.place_main) w k) ∧ Changed f.flag v w ∧ FPKept o.values w := by
    cases f <;> simp only [IntFlag.next,IntFlag.body,block,Thread.blockStep_enter lookup]
    all_goals first | rw [b35_eval] | rw [b39_eval]
    all_goals rw [val,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    · exact ⟨_,rfl,⟨carry.1,stack,carry.2.1,carry.2.2.1,rfl,carry.2.2.2.2.2.1,carry.2.2.2.2.2.2⟩,⟨rfl,rfl,rfl,rfl⟩⟩
    · exact ⟨_,rfl,⟨carry.1,stack,carry.2.1,rfl,carry.2.2.2.1,carry.2.2.2.2.2.1,carry.2.2.2.2.2.2⟩,⟨rfl,rfl,rfl,rfl⟩⟩
  have last := ScopedLe.block lookup go (by cases f <;> decide : max 1 (counts f.next).length≤2)
    (by change "main"∈parserFns; decide)
  exact ⟨w,(run.trans last).mono (by
    change max 1 (counts f.flag.label).length+(8*(f.first::f.rest).length+24+1)+2 ≤ 53
    cases f <;> decide),shape,(fpCall.trans fpFn).trans fp⟩

theorem intValue (f : IntFlag) (v : Regs) (m : KernelData) (h : IntInput f v m) :
    let k := memStore m (word v 4-8) f.pc
    ∃ w, StepsLe Img.image 53 (block f.flag.label f.flag.body v m) (block 11 (b11 Img.place_main) w k) ∧
      Changed f.flag v w ∧ FPKept v w := by
  obtain ⟨w,path,shape,fp⟩ := intValueScoped f v m h
  exact ⟨w,path.steps,shape,fp⟩

inductive PointerFlag where | tokenizer | mode
def PointerFlag.flag : PointerFlag → Flag | .tokenizer => .tokenizer | .mode => .mode
def PointerFlag.offset : PointerFlag → Nat | .tokenizer => 16 | .mode => 8

theorem pointerValueScoped (f : PointerFlag) (v : Regs) (m : KernelData) (src : Readable m (word v 15+24) 8)
    (wr : Writable Img.image.code m (word v 4+BitVec.ofNat 64 f.offset) 8) :
    let k := memStore m (word v 4+BitVec.ofNat 64 f.offset) (argPtr v m)
    ∃ w, ScopedLe Img.image flagFns 4 (block f.flag.label f.flag.body v m) (block 11 (b11 Img.place_main) w k) ∧ Changed f.flag v w ∧ FPKept v w := by
  let k := memStore m (word v 4+BitVec.ofNat 64 f.offset) (argPtr v m)
  obtain ⟨w,go,kept,fp⟩ : ∃ w : Regs, (block f.flag.label f.flag.body v m).blockStep Img.image=
      .next (block 11 (b11 Img.place_main) w k) ∧ Changed f.flag v w ∧ FPKept v w := by
    unfold word at src wr
    cases f <;> simp only [PointerFlag.flag,Flag.label,Flag.body,block,Thread.blockStep_enter lookup]
    all_goals first | rw [b10_eval] | rw [b40_eval]
    all_goals dsimp only
    all_goals erw [ite_eq_left src,ite_eq_left wr,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩
  have cap : max 1 (counts f.flag.label).length≤4 := by cases f <;> decide
  exact ⟨w,ScopedLe.block lookup go cap (by change "main"∈flagFns; decide),kept,fp⟩

theorem pointerValue (f : PointerFlag) (v : Regs) (m : KernelData) (src : Readable m (word v 15+24) 8)
    (wr : Writable Img.image.code m (word v 4+BitVec.ofNat 64 f.offset) 8) :
    let k := memStore m (word v 4+BitVec.ofNat 64 f.offset) (argPtr v m)
    ∃ w, StepsLe Img.image 4 (block f.flag.label f.flag.body v m) (block 11 (b11 Img.place_main) w k) ∧ Changed f.flag v w ∧ FPKept v w := by
  obtain ⟨w,run,changed,fp⟩ := pointerValueScoped f v m src wr
  exact ⟨w,run.steps,changed,fp⟩

end ProvableZdr.Llama2c.Main.Argv
