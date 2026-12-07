import ProvableZdr.Mallocng.Free.Public
import ProvableZdr.Mallocng.Calloc.LiveBytes
import ProvableZdr.Llama2c.Musl.Fn.StackWords
import ProvableZdr.Llama2c.Img.Evals150
import ProvableZdr.Llama2c.Img.Evals151

/-! The three saved words and the machine's unsigned multiplication overflow check. -/

namespace ProvableZdr.Mallocng.Calloc

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call Range StepsLe KeptBytes NumDisjoint image_code)
open ProvableZdr.Llama2c.StackWords

theorem lookup : image.func "calloc" = some (Fn.calloc.ir place_calloc) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.calloc.fn,place_calloc⟩)
    (i := entries.findIdx (fun e => e.fn.name == "calloc")) rfl

noncomputable abbrev blk (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"calloc",b,0,⟨v,body place_calloc,m⟩,s⟩

macro "calloc_jump" : tactic => `(tactic| (simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,
  Fn.calloc.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]; rfl))

abbrev SlotId := Fin 5
def saveList (c : Call) : List (SlotId × BitVec 64) := [(1,word c.args 12),(2,word c.args 5),(3,word c.args 3)]
abbrev prologue (c : Call) := save c (saveList c) c.mem
def controls (v : Regs) := (word v 13,word v 14,word v 15,ProvableZdr.Llama2c.savedControls v)
def incoming (v : Regs) := (word v 7,word v 6,word v 12,word v 4,controls v,v[22])
def first (c : Call) := (word c.args 7,word c.args 6,word c.args 6,c.rsp-24,controls c.args,c.args[22])
def count (c : Call) := (word c.args 7).toNat * (word c.args 6).toNat

theorem inside {c : HeapCall} {v m} (hp : HeapPre c v m callocScratch (some (count c.call))) {i n : Nat} (le : i ≤ callocScratch) (size : n ≤ i) :
    Within (c.call.rsp - BitVec.ofNat 64 i,n) (scratchBase c callocScratch,callocScratch) := by
  have low := hp.stack.1
  simp only [Within,scratchBase,ProvableZdr.Llama2c.rsp_sub_toNat low,ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans le low)]
  omega

theorem stack_room {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) : Room 4 c.call := by
  have loc (i : SlotId) : (slot c.call i).toNat = c.call.rsp.toNat - 8*i.val :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by have := i.isLt; unfold callocScratch stackScratch; omega) hp.stack.1)
  have sub (i : SlotId) (nz : i ≠ 0) : Within (slot c.call i,8) (scratchBase c callocScratch,callocScratch) := by
    have pos : i.val ≠ 0 := fun eq => nz (Fin.ext eq)
    exact inside hp (by have := i.isLt; unfold callocScratch stackScratch; omega) (by omega)
  have read (i : SlotId) : Readable c.call.mem (slot c.call i) 8 := by
    by_cases z : i = 0
    · subst i; simpa [slot] using hp.ret.1
    · exact hp.stack.2.1.sub (sub i z).1 (sub i z).2
  refine ⟨read,fun i nz => ?_,fun i j ne => hp.inj.apart (read i).1 (read j).1 ?_⟩
  · rw [← image_code,← hp.code]; exact hp.stack.2.2.sub (sub i nz).1 (sub i nz).2
  · have values : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    have hi := i.isLt; have hj := j.isLt; have low := hp.stack.1
    unfold callocScratch stackScratch at low
    simp only [NumDisjoint,loc]; omega

theorem b0 {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) :
    ∃ u, (blk 0 Fn.calloc.b0 c.call.args c.call.mem []).blockStep image =
        .next (if word c.call.args 6 = 0 then blk 2 Fn.calloc.b2 u (prologue c.call) [] else blk 1 Fn.calloc.b1 u (prologue c.call) []) ∧
      incoming u = first c.call := by
  let v := c.call.args
  have room := stack_room hp
  have one := room.write 1 (by decide)
  have two := (room.write 2 (by decide)).memStore (word v 4-8) (word v 12)
  have three := ((room.write 3 (by decide)).memStore (word v 4-8) (word v 12)).memStore (word v 4-16) (word v 5)
  change Writable code c.call.mem (v[4].get 64-8) 8 at one
  change Writable code _ (v[4].get 64-16) 8 at two
  change Writable code _ (v[4].get 64-24) 8 at three
  rw [Thread.blockStep_enter lookup,Fn.calloc.b0_eval]
  dsimp only
  dsimp only [v,word] at one two three
  rw [image_code,ite_eq_left one,ite_eq_left two,ite_eq_left three]
  simp only [X86Proofs.Refine.testFlags_ZF,BitVec.and_self]
  by_cases z : word c.call.args 6 = 0
  · simp only [word] at z ⊢; simp only [z,beq_self_eq_true,↓reduceIte]
    refine ⟨?_,?jump,?_⟩
    case jump => calloc_jump
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext z.symm rfl))
  · simp only [word] at z ⊢; simp only [beq_eq_false_iff_ne.mpr z,Bool.false_eq_true,z,↓reduceIte]
    refine ⟨?_,?jump,?_⟩
    case jump => calloc_jump
    rfl

theorem upper_zero (x y : BitVec 64) : (mulResult x y).2 = 0 ↔ x.toNat*y.toNat < 2^64 := by
  have bound : x.toNat*y.toNat < 2^128 := by
    calc _ < 2^64 * 2^64 := Nat.mul_lt_mul'' x.isLt y.isLt
         _ = _ := by decide
  have quot : x.toNat*y.toNat / 2^64 < 2^64 := by omega
  rw [← BitVec.toNat_inj]
  simp only [mulResult,BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt quot]
  change x.toNat*y.toNat / 2^64 = 0 ↔ _
  omega

theorem b1 (v : Regs) (m : KernelData) :
    ∃ w, (blk 1 Fn.calloc.b1 v m []).blockStep image = .next
      (if (word v 7).toNat * (word v 6).toNat < 2^64 then blk 2 Fn.calloc.b2 w m [] else blk 7 Fn.calloc.b7 w m []) ∧
      incoming w = incoming v := by
  rw [Thread.blockStep_enter lookup,Fn.calloc.b1_eval]
  by_cases mul : (word v 7).toNat * (word v 6).toNat < 2^64
  · have z := (upper_zero (word v 6) (word v 7)).mpr (Nat.mul_comm _ _ ▸ mul)
    simp only [word] at z mul ⊢; simp only [z,mul,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?jump,?_⟩
    case jump => calloc_jump
    rfl
  · have nz := fun h => mul ((Nat.mul_comm _ _ ) ▸ (upper_zero (word v 6) (word v 7)).mp h)
    simp only [word] at nz mul ⊢; simp only [bne_iff_ne.mpr nz,mul,↓reduceIte]
    refine ⟨?_,?jump,?_⟩
    case jump => calloc_jump
    rfl

theorem entry_path {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) :
    ∃ v, StepsLe image 9 (blk 0 Fn.calloc.b0 c.call.args c.call.mem [])
        (if count c.call < 2^64 then blk 2 Fn.calloc.b2 v (prologue c.call) [] else blk 7 Fn.calloc.b7 v (prologue c.call) []) ∧
      incoming v = first c.call := by
  obtain ⟨u,entry,iu⟩ := b0 hp
  by_cases nil : word c.call.args 6 = 0
  · have zero : count c.call = 0 := by simp [count,nil]
    rw [ite_eq_left nil] at entry
    have bound : count c.call < 2^64 := zero ▸ (by decide : (0 : Nat) < 2^64)
    simp only [bound,ite_true]
    exact ⟨u,StepsLe.blockAt lookup entry (by decide),iu⟩
  · rw [ite_eq_right nil] at entry
    obtain ⟨v,step,iv⟩ := b1 u (prologue c.call)
    have ns : (word u 7).toNat * (word u 6).toNat = count c.call :=
      congrArg (fun p => p.1.toNat*p.2.1.toNat) iu
    rw [ns] at step
    exact ⟨v,(StepsLe.blockAt lookup entry (n := 6) (by decide)).trans (StepsLe.blockAt lookup step (n := 3) (by decide)),iv.trans iu⟩

end ProvableZdr.Mallocng.Calloc
