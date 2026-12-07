import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Img.Evals30
import ProvableZdr.Llama2c.Img.Evals31
import ProvableZdr.Llama2c.Img.Evals32
import ProvableZdr.Llama2c.Img.Evals33
import ProvableZdr.Llama2c.Img.Evals34
import X86Proofs.Refine.Lemma.Norm
import LinuxUserProofs.VM.BlockTactics

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.read_checkpoint
set_option maxRecDepth 18000

theorem lookup : Img.image.func "read_checkpoint" = some (ir Img.place_read_checkpoint) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨fn,Img.place_read_checkpoint⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "read_checkpoint")) rfl

def block (i : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"read_checkpoint",i,0,⟨v,body,m⟩,s⟩

/-- The 96 bytes below RSP: six pushes, the 40-byte frame and the call's return word. -/
structure Room (c : Call) : Prop where
  low : 96 ≤ c.rsp.toNat
  write : Writable Img.image.code c.mem (c.rsp-BitVec.ofNat 64 96) 96

theorem subAddr (x : BitVec 64) (k : Nat) (h : k ≤ x.toNat) (hk : k < 2^64) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt hk]; omega

theorem Room.word {c} (r : Room c) (k : Nat) (lo : 8 ≤ k) (hi : k ≤ 96) :
    Writable Img.image.code c.mem (c.rsp - BitVec.ofNat 64 k) 8 := by
  have l := r.low
  apply r.write.sub
  · rw [subAddr _ 96 l (by decide), subAddr _ k (by omega) (by omega)]; omega
  · rw [subAddr _ 96 l (by decide), subAddr _ k (by omega) (by omega)]; omega

/-- The six pushes and the spill of RDX (the weights pointer) at RSP+8 after `sub $0x28`. -/
def saved (c : Call) : KernelData :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore c.mem
    (c.rsp-8) (word c.args 15)) (c.rsp-16) (word c.args 14)) (c.rsp-24) (word c.args 13))
    (c.rsp-32) (word c.args 12)) (c.rsp-40) (word c.args 5)) (c.rsp-48) (word c.args 3))
    (c.rsp-80) (word c.args 2)

/-- `fopen(path, "rb")`: RDI = path, RSI = 0x413010; RBP, R12–R15 hold path, config, file size,
data and fd pointers. -/
def fopenArgs (v : Regs) : Regs :=
  #v[v[0], v[1], v[2], v[3], ⟨64,word v 4-96⟩, ⟨64,word v 7⟩, ⟨64,4272144⟩, v[7], v[8],
     v[9], v[10], v[11], ⟨64,word v 6⟩, ⟨64,word v 9⟩, ⟨64,word v 8⟩,
     ⟨64,word v 1⟩, v[16], v[17], v[18], v[19], v[20],
     v[21], v[22], v[23], v[24], v[25], v[26], v[27],
     v[28], v[29], v[30], v[31], v[32], v[33], v[34],
     v[35], v[36], v[37], v[38], v[39], v[40], v[41],
     v[42], v[43], v[44], v[45], v[46], v[47], v[48],
     v[49], v[50], v[51], v[52], v[53], v[54]]

abbrev frames (i : Nat) (pc : BitVec 64) (s : List (Frame KernelData)) : List (Frame KernelData) :=
  .call "read_checkpoint" i (some ⟨64,pc⟩) :: s

theorem retFopen : Img.place_read_checkpoint.pc code 15 = 0x401f8c := by decide +kernel

theorem fopenCall (c : Call) (r : Room c) (s : List (Frame KernelData)) :
    (block 0 (b0 Img.place_read_checkpoint) c.args c.mem s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fopen" (fopenArgs c.args)
        (memStore (saved c) (c.rsp-96) (0x401f8c : BitVec 64)) (frames 1 0x401f8c s)) := by
  unfold block
  rw [Thread.blockStep_enter lookup,b0_eval]
  dsimp only
  simp only [writable_memStore_iff]
  have w (k : Nat) (lo : 8 ≤ k) (hi : k ≤ 96) : Writable Img.image.code c.mem (Value.get 64 c.args[4] - BitVec.ofNat 64 k) 8 :=
    r.word k lo hi
  erw [ite_eq_left (w 8 (by decide) (by decide)), ite_eq_left (w 16 (by decide) (by decide)),
    ite_eq_left (w 24 (by decide) (by decide)), ite_eq_left (w 32 (by decide) (by decide)),
    ite_eq_left (w 40 (by decide) (by decide)), ite_eq_left (w 48 (by decide) (by decide)),
    ite_eq_left (w 80 (by decide) (by decide)), ite_eq_left (w 96 (by decide) (by decide))]
  rw [Thread.transfer_call_fn, retFopen]
  rfl

abbrev Out := Output Value KernelData Reg.count

theorem retTo {i : Nat} {pc : BitVec 64} {body : Body KernelData} {o : Out} {s : List (Frame KernelData)}
    (hb : (ir Img.place_read_checkpoint).blocks i = some body) (tag : o.tag = some ⟨64,pc⟩) :
    Thread.ret Img.image (frames i pc s) o = .next (block i body o.values o.store s) := by
  unfold frames
  rw [Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]
  simp only [hb]
  rfl

theorem fopenNull (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (z : word v 0 = 0) :
    ∃ w, (block 1 (b1 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 25 (b25 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0] = 0 at z
  unfold block
  rw [Thread.blockStep_enter lookup,b1_eval]
  simp only [BitVec.and_self,Refine.testFlags_ZF,z,beq_self_eq_true,Option.getD_some,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem fopenOk (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (z : word v 0 ≠ 0) :
    ∃ w, (block 1 (b1 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 2 (b2 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0] ≠ 0 at z
  unfold block
  rw [Thread.blockStep_enter lookup,b1_eval]
  simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,z,decide_false,Option.getD_some,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem retFread1 : Img.place_read_checkpoint.pc code 23 = 0x401faf := by decide +kernel

/-- `fread(&magic, 4, 1, f)` at block 2: RDI = RSP+0x14, RSI = 4, RDX = 1, RCX = RBX = the FILE. -/
theorem fread1Call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 2 (b2 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fread" w (memStore m (word v 4 - 8) (0x401faf : BitVec 64)) (frames 3 0x401faf s)) ∧
      word w 7 = word v 4 + 20 ∧ word w 6 = 4 ∧ word w 2 = 1 ∧ word w 1 = word v 0 ∧ word w 3 = word v 0 ∧
      word w 4 = word v 4 - 8 ∧ RegistersKeptBut [1,2,3,4,6,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b2_eval]
  dsimp only
  rw [ite_eq_left wr,Thread.transfer_call_fn,retFread1]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩


theorem count3Short (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (z : word v 0 ≠ 1) :
    ∃ w, (block 3 (b3 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 24 (b24 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0] ≠ 1 at z
  have zb : (Value.get 64 v[0] == 1) = false := beq_eq_false_iff_ne.mpr z
  unfold block
  rw [Thread.blockStep_enter lookup,b3_eval]
  simp only [cmpSpec_ZF,zb,Bool.not_false,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem count3Full (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (z : word v 0 = 1) :
    ∃ w, (block 3 (b3 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 4 (b4 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0] = 1 at z
  unfold block
  rw [Thread.blockStep_enter lookup,b3_eval]
  simp only [z,cmpSpec_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem count6Short (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (z : word v 0 ≠ 1) :
    ∃ w, (block 6 (b6 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 24 (b24 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0] ≠ 1 at z
  have zb : (Value.get 64 v[0] == 1) = false := beq_eq_false_iff_ne.mpr z
  unfold block
  rw [Thread.blockStep_enter lookup,b6_eval]
  simp only [cmpSpec_ZF,zb,Bool.not_false,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem count6Full (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (z : word v 0 = 1) :
    ∃ w, (block 6 (b6 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 7 (b7 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0] = 1 at z
  unfold block
  rw [Thread.blockStep_enter lookup,b6_eval]
  simp only [z,cmpSpec_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem count9Short (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (z : word v 0 ≠ 1) :
    ∃ w, (block 9 (b9 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 24 (b24 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0] ≠ 1 at z
  have zb : (Value.get 64 v[0] == 1) = false := beq_eq_false_iff_ne.mpr z
  unfold block
  rw [Thread.blockStep_enter lookup,b9_eval]
  simp only [cmpSpec_ZF,zb,Bool.not_false,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem count9Full (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (z : word v 0 = 1) :
    ∃ w, (block 9 (b9 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 10 (b10 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0] = 1 at z
  unfold block
  rw [Thread.blockStep_enter lookup,b9_eval]
  simp only [z,cmpSpec_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem count11Short (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (z : word v 0 ≠ 1) :
    ∃ w, (block 11 (b11 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 24 (b24 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0] ≠ 1 at z
  have zb : (Value.get 64 v[0] == 1) = false := beq_eq_false_iff_ne.mpr z
  unfold block
  rw [Thread.blockStep_enter lookup,b11_eval]
  simp only [cmpSpec_ZF,zb,Bool.not_false,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem count11Full (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (z : word v 0 = 1) :
    ∃ w, (block 11 (b11 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 12 (b12 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0] = 1 at z
  unfold block
  rw [Thread.blockStep_enter lookup,b11_eval]
  simp only [z,cmpSpec_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem count13Short (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (z : word v 0 ≠ 1) :
    ∃ w, (block 13 (b13 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 24 (b24 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0] ≠ 1 at z
  have zb : (Value.get 64 v[0] == 1) = false := beq_eq_false_iff_ne.mpr z
  unfold block
  rw [Thread.blockStep_enter lookup,b13_eval]
  simp only [cmpSpec_ZF,zb,Bool.not_false,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem count13Full (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (z : word v 0 = 1) :
    ∃ w, (block 13 (b13 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 14 (b14 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0] = 1 at z
  unfold block
  rw [Thread.blockStep_enter lookup,b13_eval]
  simp only [z,cmpSpec_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem retFread5 : Img.place_read_checkpoint.pc code 32 = 0x401fde := by decide +kernel

theorem fread5Call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 5 (b5 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fread" w (memStore m (word v 4 - 8) (0x401fde : BitVec 64)) (frames 6 0x401fde s)) ∧
      word w 7 = word v 4 + 24 ∧ word w 6 = 4 ∧ word w 2 = 1 ∧ word w 1 = word v 3 ∧
      word w 4 = word v 4 - 8 ∧ RegistersKeptBut [1,2,4,6,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b5_eval]
  dsimp only
  rw [ite_eq_left wr,Thread.transfer_call_fn,retFread5]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

theorem retFread8 : Img.place_read_checkpoint.pc code 42 = 0x40200a := by decide +kernel

theorem fread8Call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 8 (b8 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fread" w (memStore m (word v 4 - 8) (0x40200a : BitVec 64)) (frames 9 0x40200a s)) ∧
      word w 7 = word v 12 ∧ word w 6 = 28 ∧ word w 2 = 1 ∧ word w 1 = word v 3 ∧
      word w 4 = word v 4 - 8 ∧ RegistersKeptBut [1,2,4,6,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b8_eval]
  dsimp only
  rw [ite_eq_left wr,Thread.transfer_call_fn,retFread8]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

theorem retFread10 : Img.place_read_checkpoint.pc code 49 = 0x40202b := by decide +kernel

theorem fread10Call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 10 (b10 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fread" w (memStore m (word v 4 - 8) (0x40202b : BitVec 64)) (frames 11 0x40202b s)) ∧
      word w 7 = word v 4 + 19 ∧ word w 6 = 1 ∧ word w 2 = 1 ∧ word w 1 = word v 3 ∧
      word w 4 = word v 4 - 8 ∧ RegistersKeptBut [1,2,4,6,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b10_eval]
  dsimp only
  rw [ite_eq_left wr,Thread.transfer_call_fn,retFread10]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

theorem retFread12 : Img.place_read_checkpoint.pc code 56 = 0x40204c := by decide +kernel

theorem fread12Call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 12 (b12 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fread" w (memStore m (word v 4 - 8) (0x40204c : BitVec 64)) (frames 13 0x40204c s)) ∧
      word w 7 = word v 4 + 28 ∧ word w 6 = 4 ∧ word w 2 = 1 ∧ word w 1 = word v 3 ∧
      word w 4 = word v 4 - 8 ∧ RegistersKeptBut [1,2,4,6,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b12_eval]
  dsimp only
  rw [ite_eq_left wr,Thread.transfer_call_fn,retFread12]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

theorem magicOk (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (rd : Readable m (word v 4 + 20) 4) (z : memLoad m (word v 4 + 20) 32 = 0x616b3432) :
    ∃ w, (block 4 (b4 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 5 (b5 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [19] v w := by
  change Readable m (Value.get 64 v[4] + 20) 4 at rd
  change memLoad m (Value.get 64 v[4] + 20) 32 = 0x616b3432 at z
  unfold block
  rw [Thread.blockStep_enter lookup,b4_eval,ite_eq_left rd,z]
  simp only [cmpSpec_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem versionOk (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (rd : Readable m (word v 4 + 24) 4) (z : memLoad m (word v 4 + 24) 32 = 2) :
    ∃ w, (block 7 (b7 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 8 (b8 Img.place_read_checkpoint) w m s) ∧ RegistersKeptBut [2,19] v w := by
  change Readable m (Value.get 64 v[4] + 24) 4 at rd
  change memLoad m (Value.get 64 v[4] + 24) 32 = 2 at z
  unfold block
  rw [Thread.blockStep_enter lookup,b7_eval,ite_eq_left rd,z]
  simp only [cmpSpec_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

/-- The linked address of `GS`. -/
theorem gsAddr : Img.place_read_checkpoint.pc code 62 + 6 +
    BitVec.signExtend 64 (Img.place_read_checkpoint.rel32 code 6) = 0x417324 := by decide +kernel

theorem retFseek : Img.place_read_checkpoint.pc code 64 = 0x40206f := by decide +kernel

/-- Block 14: `GS = group size` (the word at RSP+0x1c), then `fseek(f, 0, SEEK_END)`. -/
theorem fseekCall (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (rd : Readable m (word v 4 + 28) 4) (wg : Writable Img.image.code m 0x417324 4)
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 14 (b14 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fseek" w
        (memStore (memStore m (0x417324 : BitVec 64) (memLoad m (word v 4 + 28) 32)) (word v 4 - 8) (0x40206f : BitVec 64))
        (frames 15 0x40206f s)) ∧
      word w 7 = word v 3 ∧ word w 6 = 0 ∧ word w 2 = 2 ∧ word w 4 = word v 4 - 8 ∧
      RegistersKeptBut [0,2,4,6,7] v w := by
  change Readable m (Value.get 64 v[4] + 28) 4 at rd
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b14_eval]
  dsimp only
  rw [gsAddr,ite_eq_left rd,ite_eq_left wg,
    ite_eq_left ((writable_memStore_iff _).mpr wr),Thread.transfer_call_fn,retFseek]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

theorem retFtell : Img.place_read_checkpoint.pc code 66 = 0x402077 := by decide +kernel
theorem retFclose : Img.place_read_checkpoint.pc code 69 = 0x402083 := by decide +kernel

/-- Block 15: `ftell(f)`. -/
theorem ftellCall (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 15 (b15 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "ftell" w (memStore m (word v 4 - 8) (0x402077 : BitVec 64)) (frames 16 0x402077 s)) ∧
      word w 7 = word v 3 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [4,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b15_eval]
  dsimp only
  rw [ite_eq_left wr,Thread.transfer_call_fn,retFtell]
  exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩

/-- Block 16: `*file_size = ftell(f)` through R13, then `fclose(f)`. -/
theorem fcloseCall (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wz : Writable Img.image.code m (word v 13) 8) (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 16 (b16 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fclose" w
        (memStore (memStore m (word v 13) (word v 0)) (word v 4 - 8) (0x402083 : BitVec 64)) (frames 17 0x402083 s)) ∧
      word w 7 = word v 3 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [4,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[13]) 8 at wz
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b16_eval]
  dsimp only
  rw [ite_eq_left wz,ite_eq_left ((writable_memStore_iff _).mpr wr),Thread.transfer_call_fn,retFclose]
  exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩

theorem retOpen : Img.place_read_checkpoint.pc code 73 = 0x40208f := by decide +kernel

/-- Block 17: `open(path, O_RDONLY)` with EAX = 0 (variadic). -/
theorem openCall (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 17 (b17 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "open" w (memStore m (word v 4 - 8) (0x40208f : BitVec 64)) (frames 18 0x40208f s)) ∧
      word w 7 = word v 5 ∧ word w 6 = 0 ∧ word w 0 = 0 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [0,4,6,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b17_eval]
  dsimp only
  rw [ite_eq_left wr,Thread.transfer_call_fn,retOpen]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

/-- Block 18 on success: `*fd = open(...)` through R15, not -1, on to the mmap call. -/
theorem openOk (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wf : Writable Img.image.code m (word v 15) 4) (ok : (word v 0).setWidth 32 ≠ 0xffffffff) :
    ∃ w, (block 18 (b18 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 19 (b19 Img.place_read_checkpoint) w (memStore m (word v 15) ((word v 0).setWidth 32)) s) ∧
      word w 8 = ((word v 0).setWidth 32).setWidth 64 ∧ RegistersKeptBut [8,19] v w := by
  change Writable Img.image.code m (Value.get 64 v[15]) 4 at wf
  change BitVec.setWidth 32 (Value.get 64 v[0]) ≠ 0xffffffff at ok
  have zb : (BitVec.setWidth 32 (Value.get 64 v[0]) == 4294967295) = false := beq_eq_false_iff_ne.mpr ok
  unfold block
  rw [Thread.blockStep_enter lookup,b18_eval]
  dsimp only
  rw [ite_eq_left wf]
  simp only [cmpSpec_ZF,zb,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,rfl,by program_kept_but⟩

/-- Block 18 on failure: `*fd = -1`, to the "open failed" diagnostic. -/
theorem openFail (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wf : Writable Img.image.code m (word v 15) 4) (bad : (word v 0).setWidth 32 = 0xffffffff) :
    ∃ w, (block 18 (b18 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 29 (b29 Img.place_read_checkpoint) w (memStore m (word v 15) (0xffffffff : BitVec 32)) s) ∧
      RegistersKeptBut [8,19] v w := by
  change Writable Img.image.code m (Value.get 64 v[15]) 4 at wf
  change BitVec.setWidth 32 (Value.get 64 v[0]) = 0xffffffff at bad
  unfold block
  rw [Thread.blockStep_enter lookup,b18_eval]
  dsimp only
  rw [ite_eq_left wf,bad]
  simp only [cmpSpec_ZF,beq_self_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem retMmap : Img.place_read_checkpoint.pc code 83 = 0x4020b6 := by decide +kernel

/-- Block 19: `__mmap(0, *file_size, PROT_READ, MAP_PRIVATE, fd, 0)` with the fd in R8. -/
theorem mmapCall (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (rz : Readable m (word v 13) 8) (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 19 (b19 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "__mmap" w (memStore m (word v 4 - 8) (0x4020b6 : BitVec 64)) (frames 20 0x4020b6 s)) ∧
      word w 7 = 0 ∧ word w 6 = memLoad m (word v 13) 64 ∧ word w 2 = 1 ∧ word w 1 = 2 ∧ word w 8 = word v 8 ∧
      word w 9 = 0 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [1,2,4,6,7,9] v w := by
  change Readable m (Value.get 64 v[13]) 8 at rz
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b19_eval]
  dsimp only
  rw [ite_eq_left rz,ite_eq_left wr,Thread.transfer_call_fn,retMmap]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

/-- Block 20 on success: `*data = map` through R14, not `MAP_FAILED`. -/
theorem mmapOk (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wd : Writable Img.image.code m (word v 14) 8) (ok : word v 0 ≠ -1) :
    ∃ w, (block 20 (b20 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 21 (b21 Img.place_read_checkpoint) w (memStore m (word v 14) (word v 0)) s) ∧
      RegistersKeptBut [19] v w := by
  change Writable Img.image.code m (Value.get 64 v[14]) 8 at wd
  change Value.get 64 v[0] ≠ -1 at ok
  have zb : (Value.get 64 v[0] == 18446744073709551615) = false := beq_eq_false_iff_ne.mpr ok
  unfold block
  rw [Thread.blockStep_enter lookup,b20_eval]
  dsimp only
  rw [ite_eq_left wd]
  simp only [cmpSpec_ZF,zb,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

/-- Block 20 on failure: to the "mmap failed" diagnostic. -/
theorem mmapFail (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wd : Writable Img.image.code m (word v 14) 8) (bad : word v 0 = -1) :
    ∃ w, (block 20 (b20 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .next (block 27 (b27 Img.place_read_checkpoint) w (memStore m (word v 14) (-1 : BitVec 64)) s) ∧
      RegistersKeptBut [19] v w := by
  change Writable Img.image.code m (Value.get 64 v[14]) 8 at wd
  change Value.get 64 v[0] = -1 at bad
  unfold block
  rw [Thread.blockStep_enter lookup,b20_eval]
  dsimp only
  rw [ite_eq_left wd,bad]
  simp only [cmpSpec_ZF,(by decide : ((-1 : BitVec 64) == 18446744073709551615) = true),↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

theorem retWeights : Img.place_read_checkpoint.pc code 91 = 0x4020d8 := by decide +kernel

/-- Block 21: `memory_map_weights(weights, config, data + 256, shared_classifier)`. -/
theorem weightsCall (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r19 : Readable m (word v 4 + 19) 1) (r8 : Readable m (word v 4 + 8) 8)
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 21 (b21 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "memory_map_weights" w (memStore m (word v 4 - 8) (0x4020d8 : BitVec 64))
        (frames 22 0x4020d8 s)) ∧
      word w 7 = memLoad m (word v 4 + 8) 64 ∧ word w 6 = word v 12 ∧ word w 2 = word v 0 + 256 ∧
      word w 1 = (memLoad m (word v 4 + 19) 8).setWidth 64 ∧ word w 4 = word v 4 - 8 ∧
      RegistersKeptBut [1,2,4,6,7] v w := by
  change Readable m (Value.get 64 v[4] + 19) 1 at r19
  change Readable m (Value.get 64 v[4] + 8) 8 at r8
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b21_eval]
  dsimp only
  rw [ite_eq_left r19,ite_eq_left r8,ite_eq_left wr,Thread.transfer_call_fn,retWeights]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

/-- Block 22: the epilogue pops RBX, RBP, R12–R15 and returns. -/
theorem epilogue (v : Regs) (m : KernelData)
    (rd : ∀ k ∈ [40,48,56,64,72,80,88], Readable m (word v 4 + BitVec.ofNat 64 k) 8)
    (low : (memLoad m (word v 4 + 88) 64).toNat < Memory.userLimit) :
    ∃ o, (block 22 (b22 Img.place_read_checkpoint) v m []).blockStep Img.image = .done o ∧
      o.store = m ∧ o.tag = some ⟨64,memLoad m (word v 4 + 88) 64⟩ ∧ word o.values 4 = word v 4 + 96 ∧
      word o.values 3 = memLoad m (word v 4 + 40) 64 ∧ word o.values 5 = memLoad m (word v 4 + 48) 64 ∧
      word o.values 12 = memLoad m (word v 4 + 56) 64 ∧ word o.values 13 = memLoad m (word v 4 + 64) 64 ∧
      word o.values 14 = memLoad m (word v 4 + 72) 64 ∧ word o.values 15 = memLoad m (word v 4 + 80) 64 ∧
      word o.values 0 = word v 0 ∧ savedControls o.values = savedControls v ∧ o.values[22] = v[22] := by
  have r (k : Nat) (hk : k ∈ [40,48,56,64,72,80,88]) : Readable m (Value.get 64 v[4] + BitVec.ofNat 64 k) 8 := rd k hk
  change (memLoad m (Value.get 64 v[4] + 88) 64).toNat < Memory.userLimit at low
  unfold block
  rw [Thread.blockStep_enter lookup,b22_eval]
  erw [ite_eq_left (r 40 (by decide)),ite_eq_left (r 48 (by decide)),ite_eq_left (r 56 (by decide)),
    ite_eq_left (r 64 (by decide)),ite_eq_left (r 72 (by decide)),ite_eq_left (r 80 (by decide)),
    ite_eq_left ⟨r 88 (by decide),low⟩]
  simp only [Thread.transfer_returned,Thread.ret_nil]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem retExit24 : Img.place_read_checkpoint.pc code 106 = 0x40210c := by decide +kernel

/-- Block 24: `exit(1)`. -/
theorem exit24Call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 24 (b24 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "exit" w (memStore m (word v 4 - 8) (0x40210c : BitVec 64)) (frames 25 0x40210c s)) ∧
      word w 7 = 1 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [4,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b24_eval]
  dsimp only
  rw [ite_eq_left wr,Thread.transfer_call_fn,retExit24]
  exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩

theorem retExit26 : Img.place_read_checkpoint.pc code 113 = 0x40212c := by decide +kernel

/-- Block 26: `exit(1)`. -/
theorem exit26Call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 26 (b26 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "exit" w (memStore m (word v 4 - 8) (0x40212c : BitVec 64)) (frames 27 0x40212c s)) ∧
      word w 7 = 1 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [4,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b26_eval]
  dsimp only
  rw [ite_eq_left wr,Thread.transfer_call_fn,retExit26]
  exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩

theorem retExit28 : Img.place_read_checkpoint.pc code 120 = 0x402151 := by decide +kernel

/-- Block 28: `exit(1)`. -/
theorem exit28Call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 28 (b28 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "exit" w (memStore m (word v 4 - 8) (0x402151 : BitVec 64)) (frames 29 0x402151 s)) ∧
      word w 7 = 1 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [4,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b28_eval]
  dsimp only
  rw [ite_eq_left wr,Thread.transfer_call_fn,retExit28]
  exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩

theorem retExit30 : Img.place_read_checkpoint.pc code 127 = 0x402176 := by decide +kernel

/-- Block 30: `exit(1)`. -/
theorem exit30Call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 30 (b30 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "exit" w (memStore m (word v 4 - 8) (0x402176 : BitVec 64)) (frames 31 0x402176 s)) ∧
      word w 7 = 1 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [4,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b30_eval]
  dsimp only
  rw [ite_eq_left wr,Thread.transfer_call_fn,retExit30]
  exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩

theorem stderr25 : Img.place_read_checkpoint.pc code 106 + 7 +
    BitVec.signExtend 64 (Img.place_read_checkpoint.rel32 code 16) = 0x416fc0 := by decide +kernel
theorem retFprintf25 : Img.place_read_checkpoint.pc code 111 = 0x402122 := by decide +kernel

/-- Block 25: `fprintf(stderr, "Couldn't open file %s\n", path)` with AL = 0. -/
theorem fprintf25Call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (re : Readable m 0x416fc0 8) (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 25 (b25 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fprintf" w (memStore m (word v 4 - 8) (0x402122 : BitVec 64)) (frames 26 0x402122 s)) ∧
      word w 7 = memLoad m 0x416fc0 64 ∧ word w 6 = 0x413013 ∧ word w 2 = word v 5 ∧ word w 0 = 0 ∧
      word w 4 = word v 4 - 8 ∧ RegistersKeptBut [0,2,4,6,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b25_eval]
  dsimp only
  rw [stderr25,ite_eq_left re,ite_eq_left wr,Thread.transfer_call_fn,retFprintf25]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

theorem stderr27 : Img.place_read_checkpoint.pc code 116 + 7 +
    BitVec.signExtend 64 (Img.place_read_checkpoint.rel32 code 19) = 0x416fc0 := by decide +kernel
theorem retFwrite27 : Img.place_read_checkpoint.pc code 118 = 0x402147 := by decide +kernel

/-- Block 27: `fwrite("mmap failed!\n", 1, 13, stderr)`. -/
theorem fwrite27Call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (re : Readable m 0x416fc0 8) (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 27 (b27 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fwrite" w (memStore m (word v 4 - 8) (0x402147 : BitVec 64)) (frames 28 0x402147 s)) ∧
      word w 7 = 0x41304a ∧ word w 6 = 1 ∧ word w 2 = 13 ∧ word w 1 = memLoad m 0x416fc0 64 ∧
      word w 4 = word v 4 - 8 ∧ RegistersKeptBut [1,2,4,6,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b27_eval]
  dsimp only
  rw [stderr27,ite_eq_left re,ite_eq_left wr,Thread.transfer_call_fn,retFwrite27]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

theorem stderr29 : Img.place_read_checkpoint.pc code 123 + 7 +
    BitVec.signExtend 64 (Img.place_read_checkpoint.rel32 code 22) = 0x416fc0 := by decide +kernel
theorem retFwrite29 : Img.place_read_checkpoint.pc code 125 = 0x40216c := by decide +kernel

/-- Block 29: `fwrite("open failed!\n", 1, 13, stderr)`. -/
theorem fwrite29Call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (re : Readable m 0x416fc0 8) (wr : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ w, (block 29 (b29 Img.place_read_checkpoint) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fwrite" w (memStore m (word v 4 - 8) (0x40216c : BitVec 64)) (frames 30 0x40216c s)) ∧
      word w 7 = 0x41303c ∧ word w 6 = 1 ∧ word w 2 = 13 ∧ word w 1 = memLoad m 0x416fc0 64 ∧
      word w 4 = word v 4 - 8 ∧ RegistersKeptBut [1,2,4,6,7] v w := by
  change Writable Img.image.code m (Value.get 64 v[4] - 8) 8 at wr
  unfold block
  rw [Thread.blockStep_enter lookup,b29_eval]
  dsimp only
  rw [stderr29,ite_eq_left re,ite_eq_left wr,Thread.transfer_call_fn,retFwrite29]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

end ProvableZdr.Llama2c.ReadCheckpoint
