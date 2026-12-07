import ProvableZdr.Llama2c.BuildTokenizer.EncodeScore
import ProvableZdr.Llama2c.BuildTokenizer.EncodeCodepoint
import ProvableZdr.Llama2c.Img.Evals102

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Calls.Tokenizer Img.Fn.encode

/-- The merged-string lookup reaches score comparison only after loading
    an ID below 32,000. A null result skips directly to the scan increment. -/
theorem scanLookup {key v m} (s : Frames) (found : Lookup m (word v 0) key) :
    (∃ w, StepsLe Img.image 2 (block 10 b10 v m s) (block 13 b13 w m s) ∧
      RegistersKeptBut [19] v w ∧ ∀ i<32000, key≠piece i) ∨
    (∃ w id, StepsLe Img.image 5 (block 10 b10 v m s) (block 12 b12 w m s) ∧
      RegistersKeptBut [0,19] v w ∧ word w 0=BitVec.ofNat 64 id ∧ id<32000 ∧ key=piece id) := by
  have front : ∃ x, (block 10 b10 v m s).blockStep Img.image=.next
      (if word v 0=0 then block 13 b13 x m s else block 11 b11 x m s) ∧ RegistersKeptBut [19] v x := by
    rw [Thread.blockStep_enter encodeFn,b10_eval]
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,word]
    split <;> simp_all only [↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn] <;>
      exact ⟨_,rfl,by program_kept_but⟩
  obtain ⟨x,step,held⟩ := front
  have path := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 10).length≤2)
  rcases found with ⟨zero,miss⟩|⟨nz,read,id,lim,eq,val⟩
  · rw [ite_eq_left zero] at path; exact .inl ⟨x,path,held,miss⟩
  · rw [ite_eq_right nz] at path
    have ax : word x 0=word v 0 := congrArg (Value.get 64) (held.get 0 (by decide) (by decide))
    have rd : Readable m (word x 0+8) 4 := ax ▸ read
    have cell : memLoad m (word x 0+8) 32=BitVec.ofNat 32 id := ax ▸ val
    unfold word at rd cell
    have ne : (BitVec.ofNat 32 id==0xffffffff)=false := by
      apply beq_eq_false_iff_ne.mpr; intro h
      have n := congrArg BitVec.toNat h
      change id%(2^32)=4294967295 at n; omega
    have hit : ∃ w, (block 11 b11 x m s).blockStep Img.image=.next (block 12 b12 w m s) ∧
        RegistersKeptBut [0,19] x w ∧ word w 0=BitVec.ofNat 64 id := by
      rw [Thread.blockStep_enter encodeFn,b11_eval]
      simp only [rd,cell,cmpSpec_ZF,ne,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
      refine ⟨_,rfl,by program_kept_but,?_⟩
      exact BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32≤64) (by omega : id<2^32)
    obtain ⟨w,back,kept,num⟩ := hit
    exact .inr ⟨w,id,path.trans (StepsLe.blockAt (F:=ir Img.place_encode) encodeFn back (by decide : max 1 (counts 11).length≤3)),
      fun i hi => (kept i hi).trans (held i (by intro e; apply hi; simp_all)),num,lim,eq⟩

/-- Each saved candidate names both operands of an actual adjacent pair. -/
structure Candidate (ids : List Nat) where
  index : Nat
  id : Nat
  pair : index+1<ids.length
  valid : id<32000
  joined : piece id=piece (ids.get ⟨index,by omega⟩)++piece (ids.get ⟨index+1,pair⟩)

def winId {ids} (w : Option (Candidate ids)) : BitVec 32 :=
  match w with | none => 0xffffffff | some c => BitVec.ofNat 32 c.id

def winIndex {ids} (w : Option (Candidate ids)) : BitVec 32 :=
  match w with | none => 0xffffffff | some c => BitVec.ofNat 32 c.index

structure WinnerAt {ids : List Nat} (winner : Option (Candidate ids)) (v : Regs) (m : KernelData) : Prop where
  pos : (word v 3).setWidth 32=winIndex winner
  id : memLoad m (word v 4+4) 32=winId winner

/-- Following both conditional moves and both spills keeps one and the same
    candidate selected by the machine's floating-point comparison. -/
theorem scoreWinner {ids win v m} (s : Frames) (old : WinnerAt (ids:=ids) win v m)
    (c : Candidate ids) (ax : (word v 0).setWidth 32=BitVec.ofNat 32 c.id)
    (i : (word v 15).setWidth 32=BitVec.ofNat 32 c.index) (r : ScoreRoom v m)
    (sep : Apart m (word v 4+4) 4 (word v 4+8) 4) :
    let pick := scoreChoice v m
    let k := scoreStore pick v m
    ∃ w, (block 12 b12 v m s).blockStep Img.image=.next (block 13 b13 w k s) ∧
      WinnerAt (if pick.won then some c else win) w k ∧
      memLoad k (word w 4+8) 32=pick.maximum ∧ savedControls w=savedControls v ∧
      RegistersKeptBut [0,1,2,3,16,19,23,24,39] v w ∧ KeptBytes m k [(word v 4+4,4),(word v 4+8,4)] := by
  dsimp only
  let pick := scoreChoice v m
  obtain ⟨w,step,idx,ctrl,held⟩ := scoreStep v m s r
  have sp : word w 4=word v 4 := congrArg (Value.get 64) (held.get 4 (by decide) (by decide))
  have a := KeptBytes.store m (word v 4+4) (pick.id v m)
  have b := KeptBytes.store (memStore m (word v 4+4) (pick.id v m)) (word v 4+8) pick.maximum
  have newID : memLoad (scoreStore pick v m) (word v 4+4) 32=pick.id v m :=
    (b.load r.id.1 (fun x hx => List.mem_singleton.mp hx ▸ Apart.of_space' a.space sep)).trans
      (memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ r.saveId)
  refine ⟨w,step,⟨?_,?_⟩,?_,ctrl,held,a.trans b⟩
  · have narrow (a : BitVec 32) : (a.setWidth 64).setWidth 32=a := by simp
    rw [idx,narrow,ScoreChoice.position,i,old.pos]
    cases (scoreChoice v m).won <;> rfl
  · rw [sp,newID]
    change (if pick.won then _ else _)=winId (if pick.won then some c else win)
    rw [ax,old.id]; cases pick.won <;> rfl
  · rw [sp]; exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ (a.writable r.saveScore)

end ProvableZdr.Llama2c.BuildTokenizer.Encode
