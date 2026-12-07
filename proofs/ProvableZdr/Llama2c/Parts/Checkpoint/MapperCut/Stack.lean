import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut.Files
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFclose
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words

namespace ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

open Llama2c.Main.BuildTokenizerSampler (wordOfLoad loadOfWord)
open Llama2c.ReadCheckpoint.FileReader

theorem preservedLoad {l ds0 H0 ph ds s} (f : ReaderFrame l ds0 H0 ph ds s)
    (n : Nat) (hi : n + 8 ≤ 1048) (apart : n + 8 ≤ 104 ∨ 392 ≤ n) :
    let a := readerSp l ds0 + BitVec.ofNat 64 n
    Readable (atPrefix l ds0).external a 8 ∧ Readable s.external a 8 ∧
      a.toNat + 8 ≤ AddressSpace.userAddressLimit ∧
      memLoad s.external a 64 = memLoad (atPrefix l ds0).external a 64 := by
  intro a
  let sp := readerSp l ds0
  obtain ⟨_,_,floor,stack,top,_⟩ := checkpointStackRange f.cut0 f.statics.top
  have limit : sp.toNat + 1049 ≤ Memory.userLimit := by
    have := f.statics.top
    have : AddressSpace.userAddressLimit + 1049 ≤ Memory.userLimit := by decide
    dsimp [sp]; omega
  have addr (k : Nat) (hk : k < 1049) := toNat_add_ofNat limit hk
  have an : a.toNat = sp.toNat + n := addr n (by omega)
  have win := f.cut0.extra.locals.heap.window
  have base : (reg (atPrefix l ds0) .rsp + 24 + 968).toNat = sp.toNat + 992 := by
    change (sp + 24 + 968).toNat = _
    rw [show sp+24+968=sp+992 by bv_omega]; exact addr 992 (by decide)
  have rd : Readable (atPrefix l ds0).external a 8 := by
    apply win.read.sub
    · rw [win.base]
      change (reg (atPrefix l ds0) .rsp + 24 + 968).toNat - 32712 ≤ a.toNat
      rw [base,an]; omega
    · rw [win.base]
      change a.toNat + 8 ≤ (reg (atPrefix l ds0) .rsp + 24 + 968).toNat - 32712 + (32712 + 56)
      rw [base,an]
      change 31720 + 0x419000 ≤ sp.toNat at floor
      omega
  obtain ⟨rd',bytes⟩ := checkpointProtectedBytes f rd (an ▸ Nat.le_add_right _ _) (by
    intro i h
    change (sp-BitVec.ofNat 64 48).toNat ≤ _ ∧ _ < _ ∧ ¬ ((sp+BitVec.ofNat 64 104).toNat ≤ _ ∧ _ < (sp+BitVec.ofNat 64 392).toNat)
    rw [rsp_sub_toNat (by dsimp [sp]; omega : 48 ≤ sp.toNat), toNat_add_ofNat rd.1 h,
      an, addr 104 (by decide), addr 392 (by decide)]
    change sp.toNat + 1048 ≤ _ at stack
    exact ⟨by omega,by omega,by omega⟩)
  change sp.toNat + 1048 ≤ _ at stack
  exact ⟨rd,rd',by omega,memLoad_congr (fun i hi => bytes _ (List.mem_singleton_self _) i hi)⟩

theorem preservedWord {l ds0 H0 ph ds s} (f : ReaderFrame l ds0 H0 ph ds s)
    (n : Nat) (hi : n + 8 ≤ 1048) (apart : n + 8 ≤ 104 ∨ 392 ≤ n)
    {v : BitVec 64} (old : Word (atPrefix l ds0) (readerSp l ds0 + BitVec.ofNat 64 n) 8 v.toNat) :
    Word s (readerSp l ds0 + BitVec.ofNat 64 n) 8 v.toNat := by
  obtain ⟨rd,rd',bound,eq⟩ := preservedLoad f n hi apart
  apply wordOfLoad rd' (by decide) bound
  have h := loadOfWord rd (by decide) bound old v.isLt
  change memLoad _ _ 64 = BitVec.ofNat 64 v.toNat at h
  simpa using eq.trans h

abbrev readerSaves : List (Syntax.Reg × Nat) :=
  [(.r15,8),(.r14,16),(.r13,24),(.r12,32),(.rbp,40),(.rbx,48)]

theorem pushes {l ds0 H0 ph ds s} (f : ReaderFrame l ds0 H0 ph ds s)
    (save) (hs : save ∈ readerSaves) :
    Word s (readerSp l ds0 - BitVec.ofNat 64 save.2) 8 (reg (atPrefix l ds0) save.1).toNat := by
  let sp := readerSp l ds0
  let c := checkpointReaderCall (atPrefix l ds0)
  have rsp : c.rsp = sp := (checkpointReaderCall_regs f.cut0).1
  have w := f.cut0.extra.locals.heap.window.lower (d := 992) (by decide)
  change Llama2c.Calls.Window _ (sp+24+968-BitVec.ofNat 64 992) _ _ at w
  rw [show sp+24+968-BitVec.ofNat 64 992 = sp by bv_omega] at w
  have room : StackWords.Room 12 c := w.room c rsp rfl (by decide) (by decide)
  let xs : List (Fin 13 × BitVec 64) := [(1,word c.args 15),(2,word c.args 14),
    (3,word c.args 13),(4,word c.args 12),(5,word c.args 5),(6,word c.args 3),
    (10,word c.args 2),(12,0x401f8c)]
  have push (i : Fin 13) := StackWords.save_load c room i xs c.mem rfl (by
    intro pair h
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide)
  have result : memLoad (readerEntryStore l ds0) (sp - BitVec.ofNat 64 save.2) 64 =
      reg (atPrefix l ds0) save.1 := by
    rw [←rsp]
    simp only [readerSaves,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (push 1).trans (by simp only [xs,StackWords.readSaved]; simp +decide [c,checkpointReaderCall,word,argsOf_get,reg] <;> rfl)
    · exact (push 2).trans (by simp only [xs,StackWords.readSaved]; simp +decide [c,checkpointReaderCall,word,argsOf_get,reg] <;> rfl)
    · exact (push 3).trans (by simp only [xs,StackWords.readSaved]; simp +decide [c,checkpointReaderCall,word,argsOf_get,reg] <;> rfl)
    · exact (push 4).trans (by simp only [xs,StackWords.readSaved]; simp +decide [c,checkpointReaderCall,word,argsOf_get,reg] <;> rfl)
    · exact (push 5).trans (by simp only [xs,StackWords.readSaved]; simp +decide [c,checkpointReaderCall,word,argsOf_get,reg] <;> rfl)
    · exact (push 6).trans (by simp only [xs,StackWords.readSaved]; simp +decide [c,checkpointReaderCall,word,argsOf_get,reg] <;> rfl)
  let a := sp - BitVec.ofNat 64 save.2
  have off : 8 ≤ save.2 ∧ save.2 ≤ 48 := (show ∀ k ∈ readerSaves, 8 ≤ k.2 ∧ k.2 ≤ 48 by decide) save hs
  have rd : Readable c.mem a 8 := w.readAt (k:=save.2) (by omega) (by omega)
  obtain ⟨_,_,floor,stack,top,_⟩ := checkpointStackRange f.cut0 f.statics.top
  change 31720 + 0x419000 ≤ sp.toNat at floor
  change sp.toNat + 1048 ≤ _ at stack
  have an : a.toNat = sp.toNat - save.2 := rsp_sub_toNat (by omega)
  have lim : sp.toNat + 1048 ≤ Memory.userLimit := Nat.le_trans (Nat.le_trans stack top) (by decide)
  have byte (i : Nat) (hi : i < 8) :
      let b := a + BitVec.ofNat 64 i
      (Memory.space s.external).mappingAt? b.toNat = (Memory.space (readerEntryStore l ds0)).mappingAt? b.toNat ∧
      memByte s.external b = memByte (readerEntryStore l ds0) b := by
    let b := a + BitVec.ofNat 64 i
    have bn : b.toNat = a.toNat+i := toNat_add_ofNat rd.1 hi
    obtain ⟨mp,found,perm⟩ := rd.2 i hi
    have e : (Memory.space (readerEntryStore l ds0)).mappingAt? b.toNat = some mp := by
      change (Memory.space (entryStore c)).mappingAt? b.toNat = _
      rw [(entryFrame c).space,bn]; exact found
    have pr : ReaderProtected l ds0 b := by
      change (sp-BitVec.ofNat 64 48).toNat ≤ b.toNat ∧ b.toNat < readerStackTop l ∧ ¬ ((sp+BitVec.ofNat 64 104).toNat ≤ b.toNat ∧ b.toNat < (sp+BitVec.ofNat 64 392).toNat)
      rw [rsp_sub_toNat (by omega : 48 ≤ sp.toNat),toNat_add_ofNat lim (by decide : 104 < 1048)]
      exact ⟨by omega,by omega,by omega⟩
    exact f.kept b pr (by rw [e]; exact Option.some_ne_none mp)
  have rd' : Readable s.external a 8 := by
    refine ⟨rd.1,fun i h => ?_⟩
    obtain ⟨mp,found,perm⟩ := rd.2 i h
    have eq := (byte i h).1
    change _ = (Memory.space (entryStore c)).mappingAt? _ at eq
    rw [(entryFrame c).space,toNat_add_ofNat rd.1 h,found] at eq
    exact ⟨mp,eq,perm⟩
  exact wordOfLoad rd' (by decide) (by change a.toNat + 8 ≤ _; omega) ((memLoad_congr (fun i h => (byte i h).2)).trans result)

end ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut
