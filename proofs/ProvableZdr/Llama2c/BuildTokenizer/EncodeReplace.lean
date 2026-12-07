import ProvableZdr.Llama2c.BuildTokenizer.EncodeScanTest
import ProvableZdr.Llama2c.BuildTokenizer.EncodeScanEdges
import ProvableZdr.Llama2c.BuildTokenizer.EncodeEmit

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.ChatLoop Llama2c.ChatLoop.Assistant Img.Fn.encode

def Candidate.replace {ids} (c : Candidate ids) : List Nat := ids.take c.index++c.id::ids.drop (c.index+2)

theorem Candidate.replacement {ids} (c : Candidate ids) (h : Sequence ids) :
    Sequence c.replace ∧ c.replace.length+1=ids.length := by
  have inside := c.pair
  have len : c.index<ids.length := by omega
  have dec : ids.take c.index++ids[c.index]::ids[c.index+1]::ids.drop (c.index+2)=ids := by
    rw [List.getElem_cons_drop inside,List.getElem_cons_drop len,List.take_append_drop]
  have before : Sequence (ids.take c.index++ids[c.index]::ids[c.index+1]::ids.drop (c.index+2)) := by rw [dec]; exact h
  have seq := Sequence.merge before c.valid c.joined
  exact ⟨seq.1,seq.2.trans (congrArg List.length dec)⟩

theorem Candidate.cell {ids} (c : Candidate ids) (j : Nat) (h : j<c.replace.length) :
    c.replace[j]=(if a : j<c.index then ids[j]'(by have := c.pair; omega)
      else if j=c.index then c.id else ids[j+1]'(by
        have pair := c.pair; unfold Candidate.replace at h
        simp only [List.length_append,List.length_take,List.length_cons,List.length_drop] at h; omega)) := by
  have inside := c.pair
  have pre : (ids.take c.index).length=c.index := by simp; omega
  by_cases early : j<c.index
  · simp only [early,↓reduceDIte,Candidate.replace,List.getElem_append_left (pre ▸ early),List.getElem_take]
  · simp only [early,↓reduceDIte,Candidate.replace,List.getElem_append_right (by omega : (ids.take c.index).length≤j),pre]
    by_cases eq : j=c.index
    · subst j; simp
    · rw [ite_eq_right eq]
      simp only [List.getElem_cons,show j-c.index≠0 by omega,↓reduceDIte,List.getElem_drop]
      congr 1; omega

def replaceWord (m : KernelData) (base : BitVec 64) {ids} (c : Candidate ids) :=
  memStore m (cell base c.index) (BitVec.ofNat 32 c.id)

structure ReplaceArea (m : KernelData) (base num : BitVec 64) (n : Nat) : Prop where
  room : ShiftRoom m base num n
  count : Writable Img.image.code m num 4
  inj : AllInjective m

theorem ReplaceArea.storedId {m base num ids} (r : ReplaceArea m base num ids.length) (c : Candidate ids) :
    ShiftRoom (replaceWord m base c) base num ids.length ∧
    KeptBytes m (replaceWord m base c) [(base,4608)] := by
  have pair := c.pair
  have cap := r.room.fits
  have where_ : (cell base c.index).toNat=base.toNat+4*c.index := toNat_add_ofNat r.room.array.1 (by omega : 4*c.index<4608)
  have fr := (KeptBytes.refl m [(base,4608)]).extend (KeptBytes.store _ (cell base c.index) (BitVec.ofNat 32 c.id))
    (List.mem_singleton_self _) (by change base.toNat≤(cell base c.index).toNat; omega)
    (by change (cell base c.index).toNat+4≤base.toNat+4608; omega) r.room.array.1
  refine ⟨⟨fr.readable r.room.array,fr.writable r.room.write,fr.readable r.room.readCount,Apart.of_space' fr.space r.room.separate,
    (fr.load r.room.readCount.1 (fun z hz => List.mem_singleton.mp hz ▸ r.room.separate)).trans r.room.length,cap⟩,fr⟩

theorem ReplaceArea.word {m base num ids} (r : ReplaceArea m base num ids.length) (c : Candidate ids)
    (st : Stored m base num ids) {j} (hi : j<ids.length) :
    memLoad (replaceWord m base c) (cell base j) 32=BitVec.ofNat 32 (if j=c.index then c.id else ids[j]) := by
  have inside := c.pair
  have cap := r.room.fits
  have loc (i : Nat) (h : i<ids.length) : (cell base i).toNat=base.toNat+4*i := toNat_add_ofNat r.room.array.1 (by omega : 4*i<4608)
  have p := loc c.index (by omega)
  have q := loc j hi
  have low := r.room.array.1
  by_cases eq : j=c.index
  · simp only [eq,↓reduceIte]
    exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ (r.room.write.sub (by omega) (by omega))
  · rw [ite_eq_right eq]
    apply Eq.trans _ (st.cells j hi)
    exact (KeptBytes.store m (cell base c.index) (BitVec.ofNat 32 c.id)).load_disj r.inj
      (by change (cell base j).toNat+4≤_; omega)
      (fun w hw => List.mem_singleton.mp hw ▸
        (show (cell base c.index).toNat+4≤Memory.userLimit ∧
          ((cell base j).toNat+4≤(cell base c.index).toNat ∨ (cell base c.index).toNat+4≤(cell base j).toNat) by omega))

def compacted (m : KernelData) (base : BitVec 64) {ids} (c : Candidate ids) :=
  shiftMany base (replaceWord m base c) (c.index+1) (ids.length-1-(c.index+1))

def counted (m : KernelData) (base num : BitVec 64) {ids} (c : Candidate ids) :=
  memStore (compacted m base c) num (BitVec.ofNat 32 (ids.length-1))

/-- The stored array after replacement, suffix compaction and the final
    count decrement is exactly the sequence obtained by merging the pair. -/
theorem ReplaceArea.complete {m base num ids} (r : ReplaceArea m base num ids.length) (c : Candidate ids)
    (st : Stored m base num ids) (valid : Sequence ids) :
    let k := counted m base num c
    Sequence c.replace ∧ Stored k base num c.replace ∧ KeptBytes m k [(num,4),(base,4608)] := by
  dsimp only
  obtain ⟨seq,length⟩ := c.replacement valid
  obtain ⟨room,first⟩ := r.storedId c
  have pair := c.pair
  have cap := r.room.fits
  let n := ids.length-1
  let rem := n-(c.index+1)
  have end_ : c.index+1+rem=n := by dsimp [rem,n]; omega
  have wide : n<ids.length := by dsimp [n]; omega
  have mid : KeptBytes (replaceWord m base c) (compacted m base c) [(base,4608)] :=
    shiftManyFrame room rem (by omega : c.index+1+rem≤ids.length)
  have short : KeptBytes m (compacted m base c) [(base,4608)] :=
    first.extend mid (List.mem_singleton_self _) (Nat.le_refl _) (Nat.le_refl _) r.room.array.1
  have last := KeptBytes.store (compacted m base c) num (BitVec.ofNat 32 n)
  have fr : KeptBytes m (counted m base num c) [(num,4),(base,4608)] := by
    apply ((KeptBytes.refl m [(num,4),(base,4608)]).extend short (by simp) (Nat.le_refl _) (Nat.le_refl _) r.room.array.1).extend last
      (by simp) (Nat.le_refl _) (Nat.le_refl _) r.count.1
  refine ⟨seq,⟨fr.readable st.read,?_,?_⟩,fr⟩
  · have mem := memLoad_memStore_kernel Img.image.code (compacted m base c) num (by decide) (by decide) (BitVec.ofNat 32 n) (short.writable r.count)
    have eq : n=c.replace.length := by unfold n; omega
    exact eq ▸ mem
  · intro j hj
    have inOld : j<ids.length := by omega
    have loc : (cell base j).toNat=base.toNat+4*j := toNat_add_ofNat r.room.array.1 (by omega : 4*j<4608)
    have rd : Readable m (cell base j) 4 := r.room.array.sub (by omega) (by omega)
    have apart := (r.room.separate.sub r.room.array.1 (by omega : base.toNat≤(cell base j).toNat)
      (by omega : (cell base j).toNat+4≤base.toNat+4608)).symm
    change memLoad (memStore (compacted m base c) num (BitVec.ofNat 32 n)) (cell base j) 32=_
    rw [last.load (n:=32) rd.1 (fun w hw => List.mem_singleton.mp hw ▸ Apart.of_space' short.space apart)]
    change memLoad (shiftMany base (replaceWord m base c) (c.index+1) rem) (cell base j) 32=_
    rw [shiftManyLoads room (r.inj.of_space first.space) rem (by omega : c.index+1+rem<ids.length) inOld]
    let src := if c.index+1≤j ∧ j<c.index+1+rem then j+1 else j
    have source : src<ids.length := by unfold src n rem at *; split <;> omega
    rw [r.word c st source,c.cell j hj]
    dsimp only [src]
    by_cases before : j<c.index
    · simp only [show ¬(c.index+1≤j ∧ j<c.index+1+rem) by omega,↓reduceIte,
        show j≠c.index by omega,before,↓reduceDIte]
    · by_cases at_ : j=c.index
      · subst j; simp [show ¬c.index+1≤c.index by omega]
      · have shift : c.index+1≤j ∧ j<c.index+1+rem := by dsimp [n,rem] at *; omega
        simp [shift.1,shift.2,show j+1≠c.index by omega,before,at_]

/-- The minus-one test at the end of a pass releases the scratch buffer
    when no pair won, and otherwise enters the replacement stores. -/
theorem winnerBranch {ids v m} (s : Frames) (win : Option (Candidate ids)) (saved : WinnerAt win v m)
    (cap : ids.length≤1152) :
    ∃ w, (block 14 b14 v m s).blockStep Img.image=.next
      (match win with | none => block 19 b19 w m s | some _ => block 15 b15 w m s) ∧ RegistersKeptBut [19] v w := by
  cases win with
  | none =>
    have pos : (Value.get 64 v[3]).setWidth 32=0xffffffff := saved.pos
    rw [Thread.blockStep_enter encodeFn,b14_eval]
    simp only [pos,cmpSpec_ZF,BitVec.reduceBEq,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,by program_kept_but⟩
  | some c =>
    have pos : (Value.get 64 v[3]).setWidth 32=BitVec.ofNat 32 c.index := saved.pos
    have ne : (BitVec.ofNat 32 c.index == 0xffffffff)=false := by
      apply beq_eq_false_iff_ne.mpr; intro eq
      have n := congrArg BitVec.toNat eq
      change c.index%(2^32)=4294967295 at n; have := c.pair; omega
    rw [Thread.blockStep_enter encodeFn,b14_eval]
    simp only [pos,cmpSpec_ZF,ne,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,by program_kept_but⟩

set_option maxRecDepth 12000 in
/-- Store the chosen ID before moving the following cells. Both the last
    pair and a pair with a nonempty suffix produce count minus one in EDX. -/
theorem startShift {m v base num ids} (s : Frames) (r : ReplaceArea m base num ids.length) (c : Candidate ids)
    (win : WinnerAt (some c) v m) (rd : Readable m (word v 4+4) 4)
    (bp : word v 5=base) (rc : word v 14=num) :
    let k := replaceWord m base c
    let n := ids.length-1
    ∃ w, StepsLe Img.image 10 (block 15 b15 v m s) (if c.index+1<n then block 17 b17 w k s else block 18 b18 w k s) ∧
      word w 0=BitVec.ofNat 64 (c.index+1) ∧ word w 2=BitVec.ofNat 64 n ∧ RegistersKeptBut [0,2,3,7,19,20,21] v w := by
  dsimp only
  let n := ids.length-1
  have pair := c.pair
  have cap := r.room.fits
  have length : ids.length=n+1 := by dsimp [n]; omega
  have len : n≤1152 := by omega
  have index : c.index+1≤1152 := by omega
  have pos : (Value.get 64 v[3]).setWidth 32=BitVec.ofNat 32 c.index := win.pos
  have id : memLoad m (Value.get 64 v[4]+4) 32=BitVec.ofNat 32 c.id := win.id
  have target : Value.get 64 v[5]+(((Value.get 64 v[3]).setWidth 32).signExtend 64 <<< 2)=cell base c.index := by
    rw [pos,(tokenIndex (by omega : c.index≤1152)).1,(tokenIndex (by omega : c.index≤1152)).2]; exact congrArg (·+_) bp
  have where_ : (cell base c.index).toNat=base.toNat+4*c.index := toNat_add_ofNat r.room.array.1 (by omega : 4*c.index<4608)
  have wr : Writable Img.image.code m (cell base c.index) 4 := r.room.write.sub (by omega) (by omega)
  have numEq : Value.get 64 v[14]=num := rc
  have ⟨after,_⟩ := r.storedId c
  have number : memLoad (replaceWord m base c) num 32=BitVec.ofNat 32 (n+1) := after.length.trans (congrArg (BitVec.ofNat 32) length)
  have next : (Value.get 64 v[3]+1).setWidth 32=BitVec.ofNat 32 (c.index+1) := by
    rw [BitVec.setWidth_add _ _ (by decide : 32≤64),pos,BitVec.ofNat_add]; rfl
  have ins : memStore m (cell base c.index) (BitVec.ofNat 32 c.id)=replaceWord m base c := rfl
  have first : ∃ x, (block 15 b15 v m s).blockStep Img.image=.next
      (if n≤c.index+1 then block 18 b18 x (replaceWord m base c) s else block 16 b16 x (replaceWord m base c) s) ∧
      word x 0=BitVec.ofNat 64 (c.index+1) ∧ word x 2=BitVec.ofNat 64 n ∧ RegistersKeptBut [0,2,3,7,19,20,21] v x := by
    unfold word at rd
    rw [Thread.blockStep_enter encodeFn,b15_eval]
    simp only [rd,target,id,wr,ins,numEq,after.readCount,number,countWide (by omega : n+1≤1152),countPrev,
      BitVec.setWidth_ofNat_of_le (by decide : 32≤64),next,compareCounters (c.index+1) n (by omega) (by omega),↓reduceIte]
    by_cases done_ : n≤c.index+1 <;> simp only [done_,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func encodeFn] <;>
      exact ⟨_,rfl,countWide index,countWide len,by program_kept_but⟩
  obtain ⟨x,step,ax,dx,held⟩ := first
  have path := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 15).length≤8)
  by_cases more : c.index+1<n
  · rw [ite_eq_right (Nat.not_le.mpr more)] at path
    have resume : ∃ w, (block 16 b16 x (replaceWord m base c) s).blockStep Img.image=.next (block 17 b17 w (replaceWord m base c) s) ∧
        word w 0=BitVec.ofNat 64 (c.index+1) ∧ RegistersKeptBut [0] x w := by
      rw [Thread.blockStep_enter encodeFn,b16_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
      refine ⟨_,rfl,?_,by program_kept_but⟩
      change ((word x 0).setWidth 32).signExtend 64=_
      rw [ax,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]; exact (tokenIndex index).1
    obtain ⟨w,back,word_,keep⟩ := resume
    simp only [show c.index+1<ids.length-1 from more,↓reduceIte]
    exact ⟨w,path.trans (StepsLe.blockAt (F:=ir Img.place_encode) encodeFn back (by decide : max 1 (counts 16).length≤2)),
      word_,(congrArg (Value.get 64) (keep.get 2 (by decide) (by decide))).trans dx,
      fun j hj => (keep j (by intro e; apply hj; simp_all)).trans (held j hj)⟩
  · rw [ite_eq_left (Nat.le_of_not_gt more)] at path
    simp only [show ¬c.index+1<ids.length-1 from more,↓reduceIte]; exact ⟨x,path.mono (by decide),ax,dx,held⟩

theorem finishShift {v m n num} (s : Frames) (rc : word v 14=num) (dx : word v 2=BitVec.ofNat 64 n)
    (wr : Writable Img.image.code m num 4) (two : 2≤n) (cap : n≤1152) :
    ∃ w, (block 18 b18 v m s).blockStep Img.image=.next (block 7 b7 w (memStore m num (BitVec.ofNat 32 n)) s) ∧
      RegistersKeptBut [19,20,21] v w := by
  have count : (Value.get 64 v[2]).setWidth 32=BitVec.ofNat 32 n := by change (word v 2).setWidth 32=_; rw [dx,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
  have addr : Value.get 64 v[14]=num := rc
  have test := greater32 cap (by decide : 1≤1152)
  simp only [show 1<n by omega,decide_true] at test
  change (!( (cmpSpec (BitVec.ofNat 32 n) 1).ZF || ((cmpSpec (BitVec.ofNat 32 n) 1).SF != (cmpSpec (BitVec.ofNat 32 n) 1).OF)))=true at test
  rw [Thread.blockStep_enter encodeFn,b18_eval]
  simp only [addr,wr,count,test,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
  exact ⟨_,rfl,by program_kept_but⟩

/-- A successful merge executes the replacement, copies its entire suffix
    and stores the shortened count before beginning the next score scan. -/
theorem replaceRun {m v base num ids} (s : Frames) (r : ReplaceArea m base num ids.length) (c : Candidate ids)
    (win : WinnerAt (some c) v m) (rd : Readable m (word v 4+4) 4) (bp : word v 5=base) (rc : word v 14=num)
    (st : Stored m base num ids) (valid : Sequence ids) :
    let k := counted m base num c
    ∃ w, StepsLe Img.image (13+7*(ids.length-1-(c.index+1))) (block 15 b15 v m s) (block 7 b7 w k s) ∧
      RegistersKeptBut [0,2,3,7,19,20,21] v w ∧ Stored k base num c.replace ∧ Sequence c.replace ∧
      c.replace.length+1=ids.length ∧ KeptBytes m k [(num,4),(base,4608)] := by
  dsimp only
  let n := ids.length-1
  let todo := n-(c.index+1)
  have pair := c.pair
  have cap := r.room.fits
  have before : n+1=ids.length := by unfold n; omega
  have end_ : c.index+1+todo=n := by unfold todo n; omega
  obtain ⟨x,first,ax,dx,keep⟩ := startShift s r c win rd bp rc
  have bp' := (congrArg (Value.get 64) (keep.get 5 (by decide) (by decide))).trans bp
  have rc' := (congrArg (Value.get 64) (keep.get 14 (by decide) (by decide))).trans rc
  obtain ⟨room,fr⟩ := r.storedId c
  have shift : ShiftRoom (replaceWord m base c) base num (n+1) := before ▸ room
  obtain ⟨y,body,size,_,held⟩ := shiftLoop s todo shift end_ ax bp' rc' (fun _ => dx)
  have link : (if c.index+1<ids.length-1 then block 17 b17 x (replaceWord m base c) s else block 18 b18 x (replaceWord m base c) s)=
      (if todo=0 then block 18 b18 x (replaceWord m base c) s else block 17 b17 x (replaceWord m base c) s) := by
    by_cases z : todo=0
    · simp [z,show ¬c.index+1<ids.length-1 by unfold n todo at *; omega]
    · simp [z,show c.index+1<ids.length-1 by unfold n todo at *; omega]
  rw [link] at first
  obtain ⟨seq,out,writes⟩ := r.complete c st valid
  have len := (c.replacement valid).2
  have two : 2≤n := by have := seq.min; unfold n; omega
  have shifts := shiftManyFrame room todo (by omega : c.index+1+todo≤ids.length)
  have wr := shifts.writable (fr.writable r.count)
  have cy : word y 14=num := (congrArg (Value.get 64) (held.get 14 (by decide) (by decide))).trans rc'
  obtain ⟨w,last,kept⟩ := finishShift s cy size wr two (by omega)
  have tail := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn last (by decide : max 1 (counts 18).length≤3)
  exact ⟨w,((first.trans body).trans tail).mono (by unfold todo n; omega),
    fun j hj => (kept j (by intro e; apply hj; simp_all)).trans ((held j (by intro e; apply hj; simp_all)).trans (keep j hj)),
    out,seq,len,writes⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
