import ProvableZdr.Llama2c.BuildTokenizer.EncodeLookup
import ProvableZdr.Llama2c.Img.Evals108
import LinuxUserProofs.VM.BlockTactics

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng SortTree Img.Fn.encode
set_option maxRecDepth 16000

theorem encodeFn : Img.image.func "encode"=some (ir Img.place_encode) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨fn,Img.place_encode⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="encode")) rfl

abbrev Frames := List (Frame KernelData)
noncomputable abbrev block (i : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData) (s : Frames) :
    Thread KernelData := ⟨"encode",i,0,⟨v,b Img.place_encode,m⟩,s⟩

structure IndexRoom (m : KernelData) (t : Tables) (dst : BitVec 64) : Prop where
  vocab : Readable m t.vocab 256000
  read : Readable m dst 512000
  index : Writable Img.image.code m dst 512000
  apart : NumDisjoint (t.vocab,256000) (dst,512000)
  injective : AllInjective m

theorem IndexRoom.kept {m k t dst W} (r : IndexRoom m t dst) (h : KeptBytes m k W) : IndexRoom k t dst :=
  ⟨h.readable r.vocab,h.readable r.read,h.writable r.index,r.apart,r.injective.of_space h.space⟩

theorem IndexRoom.loc {m t dst i} (r : IndexRoom m t dst) (hi : i<32000) :
    (cell dst i).toNat=dst.toNat+16*i ∧ (cell dst i+8).toNat=dst.toNat+16*i+8 ∧
    (t.cell i).toNat=t.vocab.toNat+8*i := by
  have a := toNat_add_ofNat (a:=dst) r.index.1 (by omega : 16*i<512000)
  change (cell dst i).toNat=_ at a
  have b := toNat_add_ofNat (a:=cell dst i) (n:=16) (by have := r.index.1; omega) (by decide : 8<16)
  exact ⟨a,b.trans (by rw [a]),toNat_add_ofNat r.vocab.1 (by omega : 8*i<256000)⟩

def install (t : Tables) (dst : BitVec 64) (i : Nat) (m : KernelData) :=
  memStore (memStore m (cell dst i+8) (BitVec.ofNat 32 i)) (cell dst i) (t.ptr m i)

def indexWrites (dst : BitVec 64) (i : Nat) : List Range := [(cell dst i+8,4),(cell dst i,8)]

theorem installFrame (m : KernelData) (t : Tables) (dst : BitVec 64) (i : Nat) :
    KeptBytes m (install t dst i m) (indexWrites dst i) :=
  (KeptBytes.store m (cell dst i+8) (BitVec.ofNat 32 i)).trans (KeptBytes.store _ (cell dst i) (t.ptr m i))

structure IndexRegs (v : Regs) (t : Tables) (dst : BitVec 64) (i : Nat) : Prop where
  ax : word v 0=BitVec.ofNat 64 i
  dx : word v 2=cell dst i
  si : word v 6=t.vocab
  di : word v 7=dst
  count : word v 12=32000

private theorem scaled (i : Nat) : BitVec.ofNat 64 i <<< 3=BitVec.ofNat 64 (8*i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 3=BitVec.ofNat 64 8 by rfl,←BitVec.ofNat_mul,Nat.mul_comm]

private theorem nextCell (dst : BitVec 64) (i : Nat) : cell dst i+16=cell dst (i+1) := by
  unfold cell
  rw [Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,←BitVec.add_assoc]; rfl

/-- 0x404a00 reads the vocabulary pointer, stores the ID at offset 8,
    then stores the pointer at offset 0 and branches on the incremented ID. -/
theorem indexStep {i v t dst m} (r : IndexRoom m t dst) (reg : IndexRegs v t dst i)
    (s : Frames) (hi : i<32000) :
    ∃ w, (block 48 b48 v m s).blockStep Img.image=.next
      (if i+1=32000 then block 49 b49 w (install t dst i m) s else block 48 b48 w (install t dst i m) s) ∧
      IndexRegs w t dst (i+1) ∧ RegistersKeptBut [0,1,2,19] v w := by
  obtain ⟨addr,idAddr,source⟩ := r.loc hi
  have rd : Readable m (t.cell i) 8 := r.vocab.sub (by omega) (by omega)
  have wr : Writable Img.image.code m (cell dst i) 8 := r.index.sub (by omega) (by omega)
  have wi : Writable Img.image.code m (cell dst i+8) 4 := r.index.sub (by omega) (by omega)
  have load : Value.get 64 v[6]+(Value.get 64 v[0] <<< 3)=t.cell i := by change word v 6+(word v 0 <<< 3)=_; rw [reg.si,reg.ax,scaled]; rfl
  have ax : Value.get 64 v[0]+1=BitVec.ofNat 64 (i+1) := by change word v 0+1=_; rw [reg.ax,BitVec.ofNat_add]; rfl
  have low : (Value.get 64 v[0]).setWidth 32=BitVec.ofNat 32 i := by
    change (word v 0).setWidth 32=_; rw [reg.ax]; simp
  have dx : Value.get 64 v[2]=cell dst i := reg.dx
  have count : Value.get 64 v[12]=32000 := reg.count
  rw [Thread.blockStep_enter encodeFn,b48_eval]
  dsimp only
  rw [load,dx,low,ite_eq_left rd,ite_eq_left wi,ite_eq_left ((KeptBytes.store _ (cell dst i+8) (BitVec.ofNat 32 i)).writable wr),cmpSpec_ZF,ax,count]
  have eq : ((32000:BitVec 64)==BitVec.ofNat 64 (i+1))=decide (i+1=32000) := by
    by_cases stop : i+1=32000
    · rw [stop]; rfl
    · rw [decide_eq_false stop]
      apply beq_eq_false_iff_ne.mpr
      intro e
      have nat := congrArg BitVec.toNat e
      change 32000=HMod.hMod (i+1) (2^64) at nat
      rw [Nat.mod_eq_of_lt (by omega)] at nat
      exact stop nat.symm
  by_cases stop : i+1=32000
  · simp only [eq,decide_eq_true stop,Bool.not_true,Bool.false_eq_true,↓reduceIte,ite_eq_left stop,
      Thread.transfer_jump_local,Thread.enter_of_func encodeFn,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,nextCell dst i,reg.si,reg.di,reg.count⟩,by program_kept_but⟩
  · simp only [eq,decide_eq_false stop,Bool.not_false,↓reduceIte,ite_eq_right stop,
      Thread.transfer_jump_local,Thread.enter_of_func encodeFn,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,nextCell dst i,reg.si,reg.di,reg.count⟩,by program_kept_but⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
