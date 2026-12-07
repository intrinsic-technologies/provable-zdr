import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Path

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

open X86.UserProcess Calls.Tokenizer Musl.Stdio.Formats Musl.Fmt Llama2c.ChatLoop.Assistant
open Prelude.Execution.CallingConvention (mxcsrControlBits)
open Llama2c.BuildTokenizer.Encode Llama2c.Main.BuildTokenizerSampler Img.Fn.encode

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace ScratchMergePath

private theorem appendSources {a b : Thread KernelData} {n m : Nat}
    (left : StepsN Img.image n a b)
    (first : ∀ {j v}, StepsN Img.image j a v → j < n → Instruction v)
    (second : ∀ {j v}, StepsN Img.image j b v → j < m → Instruction v) :
    ∀ {j v}, StepsN Img.image j a v → j < n + m → Instruction v := by
  induction left with
  | zero => exact fun path lt => second path (by omega)
  | @succ k t u z step rest ih =>
    intro j v part lt
    cases part with
    | zero => exact first (.zero _) (Nat.zero_lt_succ _)
    | succ edge tail =>
      cases step.symm.trans edge
      exact ih (fun p hp => first (.succ step p) (by omega)) second tail (by omega)

private theorem appendPath {a b c} (left : Path a b) (right : Path b c) : Path a c := by
  obtain ⟨n, front, hf⟩ := left
  obtain ⟨m, back, hb⟩ := right
  exact ⟨n+m, front.trans back, fun i u lt segment =>
    appendSources front (fun p h => hf _ _ h p) (fun p h => hb _ _ h p) segment lt⟩

/-- Advancing the cursor discards a prefix of the certified operations. -/
private theorem keepsResidual {n} {body : Body KernelData n} (hb : BodyKeeps body)
    {count scope m c} (go : body.advance (dialect Img.code) count scope m = some c) :
    BodyKeeps c.body := by
  induction count generalizing n m with
  | zero => cases go; exact hb
  | succ count ih =>
    cases body with
    | terminate => cases go; exact hb
    | letOp op operands tail =>
      simp only [Block.advance, dialect_eval] at go
      split at go
      · exact ih hb.2 go
      · cases go

private theorem sourceAt (cert : Code ["encode"]) {j t u}
    (segment : StepsN Img.image j t u) (fn : t.fn = "encode") (stack : ChatStack t.stack)
    (strict : j < max 1 (((ir Img.place_encode).counts t.label).length - t.index))
    (writes : BodyKeeps t.cursor.body) (locality : ExpiryLocal Img.code t.cursor.body) :
    Instruction u := by
  induction segment with
  | zero t =>
    have mem : t.fn ∈ ["encode"] := by simp [fn]
    have reachable : Certificates.ChatCode.ReachExt.chatReach t.fn t.label := fn ▸ True.intro
    exact ⟨fn ▸ Or.inl (by decide), reachable, stack, fn ▸ (by decide : "encode" ≠ "main"),
      writes, locality, fun {l x k} ag run => cert.observe (u := t.withStore k) mem reachable ag run⟩
  | @succ k t w v edge tail ih =>
    have lookup : Img.image.func t.fn = some (ir Img.place_encode) := fn ▸ encodeFn
    have inside : t.index + 1 < ((ir Img.place_encode).counts t.label).length := by omega
    rw [Thread.step_inside lookup inside] at edge
    split at edge
    · rename_i cursor moved
      cases edge
      apply ih fn stack (by change k < max 1 (((ir Img.place_encode).counts t.label).length - (t.index+1)); omega)
        (keepsResidual writes moved) (locality.advance moved 0 {} ⟨.monotonic,0⟩ default).2.1
    · cases edge

private theorem blockPath (cert : Code ["encode"]) {i b v m s u} (hs : ChatStack s)
    (found : (ir Img.place_encode).blocks i = some (b Img.place_encode))
    (step : (block i b v m s).blockStep Img.image = .next u) :
    Path (block i b v m s) u := by
  have entry : Img.image.entry "encode" = some ⟨Img.Fn.encode.fn, Img.place_encode⟩ := rfl
  obtain ⟨writes, loc⟩ := cert.bodies (by simp : "encode" ∈ ["encode"]) entry
    (show Certificates.ChatCode.ReachExt.chatReach "encode" i from True.intro) found
  exact ⟨_, StepsN.of_blockStep (F := ir Img.place_encode) encodeFn step,
    fun _ _ lt part => sourceAt cert part rfl hs lt writes loc⟩

private theorem reflPath (u : Thread KernelData) : Path u u :=
  ⟨0, .zero _, by intro _ _ h; omega⟩

/-- Blocks 5 and 6 enter the scan when the stored sequence has at least two IDs. -/
private theorem enterScanPath (cert : Code ["encode"]) {m v n} (s : Frames) (hs : ChatStack s) (rd : Readable m (word v 14) 4)
    (val : memLoad m (word v 14) 32=BitVec.ofNat 32 n) (min : 2≤n) (cap : n≤1152) :
    ∃ w, Path (block 5 b5 v m s) (block 7 b7 w m s) ∧
      word w 2=BitVec.ofNat 64 n ∧ RegistersKeptBut [2,19,20,21] v w := by
  have test := greater32 cap (by decide : 1≤1152)
  simp only [show 1<n by omega,decide_true,Bool.not_eq_true'] at test
  change ((cmpSpec (BitVec.ofNat 32 n) 1).ZF || ((cmpSpec (BitVec.ofNat 32 n) 1).SF != (cmpSpec (BitVec.ofNat 32 n) 1).OF))=false at test
  have first : ∃ x, (block 5 b5 v m s).blockStep Img.image=.next (block 6 b6 x m s) ∧
      word x 2=BitVec.ofNat 64 n ∧ RegistersKeptBut [2,19,20,21] v x := by
    unfold word at rd val
    rw [Thread.blockStep_enter encodeFn,b5_eval]
    simp only [rd,val,test,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,countWide cap,by program_kept_but⟩
  obtain ⟨x,step,dx,held⟩ := first
  have nop : ∃ w, (block 6 b6 x m s).blockStep Img.image=.next (block 7 b7 w m s) ∧ RegistersKeptBut [] x w := by
    rw [Thread.blockStep_enter encodeFn,b6_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,by program_kept_but⟩
  obtain ⟨w,back,last⟩ := nop
  exact ⟨w,appendPath (blockPath cert hs rfl step)
    (blockPath cert hs rfl back),(congrArg (Value.get 64) (last.get 2 (by decide) (by decide))).trans dx,
    fun i hi => (last i (by simp)).trans (held i hi)⟩

private theorem scanLookupPath (cert : Code ["encode"]) {key v m} (s : Frames) (hs : ChatStack s) (found : Lookup m (word v 0) key) :
    (∃ w, Path (block 10 b10 v m s) (block 13 b13 w m s) ∧
      RegistersKeptBut [19] v w ∧ ∀ i<32000, key≠piece i) ∨
    (∃ w id, Path (block 10 b10 v m s) (block 12 b12 w m s) ∧
      RegistersKeptBut [0,19] v w ∧ word w 0=BitVec.ofNat 64 id ∧ id<32000 ∧ key=piece id) := by
  have front : ∃ x, (block 10 b10 v m s).blockStep Img.image=.next
      (if word v 0=0 then block 13 b13 x m s else block 11 b11 x m s) ∧ RegistersKeptBut [19] v x := by
    rw [Thread.blockStep_enter encodeFn,b10_eval]
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,word]
    split <;> simp_all only [↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn] <;>
      exact ⟨_,rfl,by program_kept_but⟩
  obtain ⟨x,step,held⟩ := front
  have path := blockPath cert hs rfl step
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
    exact .inr ⟨w,id,appendPath path (blockPath cert hs rfl back),
      fun i hi => (kept i hi).trans (held i (by intro e; apply hi; simp_all)),num,lim,eq⟩

/-- Store the winning ID and enter the suffix-copy loop if any cells remain. -/
private theorem startShiftPath (cert : Code ["encode"]) {m v base num ids} (s : Frames) (hs : ChatStack s) (r : ReplaceArea m base num ids.length) (c : Candidate ids)
    (win : WinnerAt (some c) v m) (rd : Readable m (word v 4+4) 4)
    (bp : word v 5=base) (rc : word v 14=num) :
    let k := replaceWord m base c
    let n := ids.length-1
    ∃ w, Path (block 15 b15 v m s) (if c.index+1<n then block 17 b17 w k s else block 18 b18 w k s) ∧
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
  have path := blockPath cert hs rfl step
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
    exact ⟨w,appendPath path (blockPath cert hs rfl back),
      word_,(congrArg (Value.get 64) (keep.get 2 (by decide) (by decide))).trans dx,
      fun j hj => (keep j (by intro e; apply hj; simp_all)).trans (held j hj)⟩
  · rw [ite_eq_left (Nat.le_of_not_gt more)] at path
    simp only [show ¬c.index+1<ids.length-1 from more,↓reduceIte]; exact ⟨x,path,ax,dx,held⟩

private theorem shiftLoopPath (cert : Code ["encode"]) {n base count} (s : Frames) (hs : ChatStack s) (remaining : Nat) {m i v} (r : ShiftRoom m base count (n+1))
    (end_ : i+remaining=n) (ax : word v 0=BitVec.ofNat 64 i) (bp : word v 5=base) (num : word v 14=count)
    (empty : remaining=0 → word v 2=BitVec.ofNat 64 n) :
    ∃ w, let k := shiftMany base m i remaining
      Path (if remaining=0 then block 18 b18 v m s else block 17 b17 v m s)
        (block 18 b18 w k s) ∧ word w 2=BitVec.ofNat 64 n ∧ ShiftRoom k base count (n+1) ∧
      RegistersKeptBut [0,2,3,19,20,21] v w := by
  induction remaining generalizing i v m with
  | zero => exact ⟨v,reflPath _,empty rfl,r,fun _ _ => rfl⟩
  | succ j ih =>
    have inside : i<n := by omega
    obtain ⟨x,step,index,size,held⟩ := shiftStep r s inside ax bp num
    have bx := (congrArg (Value.get 64) (held.get 5 (by decide) (by decide))).trans bp
    have cx := (congrArg (Value.get 64) (held.get 14 (by decide) (by decide))).trans num
    obtain ⟨w,rest,last,room,keep⟩ := ih (r.next (i:=i) (by omega)) (by omega : i+1+j=n) index bx cx (fun _ => size)
    have first := blockPath cert hs rfl step
    have link : (if i+1<n then block 17 b17 x (shiftStore m base i) s else block 18 b18 x (shiftStore m base i) s) = (if j=0 then block 18 b18 x (shiftStore m base i) s else block 17 b17 x (shiftStore m base i) s) := by
      by_cases z : j=0
      · simp [z,show ¬i+1<n by omega]
      · simp [z,show i+1<n by omega]
    rw [link] at first
    exact ⟨w,appendPath first rest,last,room,fun l h => (keep l h).trans (held l h)⟩

private theorem replaceRunPath (cert : Code ["encode"]) {m v base num ids} (s : Frames) (hs : ChatStack s) (r : ReplaceArea m base num ids.length) (c : Candidate ids)
    (win : WinnerAt (some c) v m) (rd : Readable m (word v 4+4) 4) (bp : word v 5=base) (rc : word v 14=num)
    (st : Stored m base num ids) (valid : Sequence ids) :
    let k := counted m base num c
    ∃ w, Path (block 15 b15 v m s) (block 7 b7 w k s) ∧
      RegistersKeptBut [0,2,3,7,19,20,21] v w ∧ Stored k base num c.replace ∧ Sequence c.replace ∧
      c.replace.length+1=ids.length ∧ KeptBytes m k [(num,4),(base,4608)] := by
  dsimp only
  let n := ids.length-1
  let todo := n-(c.index+1)
  have pair := c.pair
  have cap := r.room.fits
  have before : n+1=ids.length := by unfold n; omega
  have end_ : c.index+1+todo=n := by unfold todo n; omega
  obtain ⟨x,first,ax,dx,keep⟩ := startShiftPath cert s hs r c win rd bp rc
  have bp' := (congrArg (Value.get 64) (keep.get 5 (by decide) (by decide))).trans bp
  have rc' := (congrArg (Value.get 64) (keep.get 14 (by decide) (by decide))).trans rc
  obtain ⟨room,fr⟩ := r.storedId c
  have shift : ShiftRoom (replaceWord m base c) base num (n+1) := before ▸ room
  obtain ⟨y,body,size,_,held⟩ := shiftLoopPath cert s hs todo shift end_ ax bp' rc' (fun _ => dx)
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
  have tail := blockPath cert hs rfl last
  exact ⟨w,appendPath (appendPath first body) tail,
    fun j hj => (kept j (by intro e; apply hj; simp_all)).trans ((held j (by intro e; apply hj; simp_all)).trans (keep j hj)),
    out,seq,len,writes⟩

/-- Join the formatter return to the merge lookup at the same buffer and store. -/
private theorem probeFramedPath (lookup : LookupPath) (fmt : FormatPath) (v : Regs) (m : KernelData) (s : Frames) (hs : ChatStack s) {a b src} (ha : a<32000) (hb : b<32000)
    (r : ProbeRoom v m a b src) :
    ∃ o : CFG.Output Value KernelData Reg.count,
      Path (block 8 b8 v m s) (block 10 b10 o.values o.store s) ∧
      Lookup o.store (word o.values 0) (piece a++piece b) ∧ CalleeSavedKept v o.values ∧
      word o.values 4=word v 4 ∧ o.values[22]=v[22] ∧
      KeptBytes m o.store (pairWrites (word v 4) (word v 12) (piece a++piece b)) := by
  obtain ⟨w,p,printedPath,args,abi,df,bytes,kept⟩ := fmt s a b hs ha hb r.slots r.format
  have printSaved : CalleeSavedKept v w := by
    refine ⟨?_,?_,?_,?_,?_,?_,savedControls_of_eq ?_ ?_⟩
    all_goals first | exact congrArg (Value.get 64) (args.kept.get _ (by decide) (by decide))
                    | exact congrArg (fun x : Value => mxcsrControlBits (x.get 32)) (args.kept.get 39 (by decide) (by decide))
  have printed := printSaved.trans abi.2.2
  have ptr : word p.values 12=word v 12 := printed.2.2.1
  have sp : word p.values 4=word v 4 := by
    rw [abi.2.1,show (pairCall v w m a b).rsp=word v 4-8 from args.stack]; exact BitVec.sub_add_cancel ..
  obtain ⟨o,find,hit,searchSaved,restored,sdf,searchFrame⟩ :=
    lookup .merge s hs (r.search w p args abi (ptr ▸ bytes) kept)
  have formatWrites : [(word v 4-8,8)]++[Print.output (pairCall v w m a b),Print.scratch (pairCall v w m a b)]=
      [(word v 4-8,8),(word v 12,(piece a++piece b).length+1),
        (word v 4-8-BitVec.ofNat 64 sprintfFrame,sprintfFrame)] := by
    change [(word v 4-8,8),(word w 7,(piece a++piece b).length+1),(word w 4-BitVec.ofNat 64 sprintfFrame,sprintfFrame)]=_
    rw [args.dst,args.stack]
  rw [formatWrites] at kept
  rw [sp] at searchFrame
  exact ⟨o, appendPath printedPath find, hit, printed.trans searchSaved, restored.trans sp, sdf.trans df, kept.trans searchFrame⟩

private theorem passKeptV5 {g ids win i v w m} (h : PassAt g ids win i v m) (held : RegistersKeptBut [0, 19] v w) :
    PassAt g ids win i w m := by
  have keep (j : Nat) (lt : j < Reg.count) (live : j ∉ ([0, 19] : List Nat)) : word w j lt = word v j lt :=
    congrArg (Value.get 64) (held.get j lt live)
  exact ⟨h.regs.pure (fun j hj => held j (by intro e; apply hj; simp_all)), h.frame, h.stored,
    ⟨by rw [keep 3 (by decide) (by decide)]; exact h.candidate.pos,
     by rw [keep 4 (by decide) (by decide)]; exact h.candidate.id⟩, (keep 15 (by decide) (by decide)).trans h.cursor⟩

private theorem testPairV5Path (cert : Code ["encode"]) (lookup : LookupPath) (fmt : FormatPath) {g ids win i v m} (r : MergeRoom g) (s : Frames) (hs : ChatStack s) (old : PassAt g ids win i v m)
    (valid : Sequence ids) (cap : ids.length ≤ 1152) (inside : i + 1 < ids.length) :
    ∃ w k winner, Path (block 8 b8 v m s) (block 13 b13 w k s) ∧ PassAt g ids winner i w k := by
  let a := ids.get ⟨i, by omega⟩
  let b := ids.get ⟨i + 1, inside⟩
  have ha : a < 32000 := valid.valid _ (List.getElem_mem (by omega : i < ids.length))
  have hb : b < 32000 := valid.valid _ (List.getElem_mem inside)
  obtain ⟨o, probe, found, saved, sp, df, writes⟩ :=
    probeFramedPath lookup fmt v m s hs ha hb (r.probe v m ids i inside cap old.regs old.frame old.stored valid old.cursor)
  rw [old.regs.sp, old.regs.buf] at writes
  have fr := r.probeFrame writes (Nat.le_trans (pairFits ha hb) (by decide))
  have sub : g.probeWrites ⊆ g.passWrites := fun _ hx => List.mem_append_left _ hx
  have pass : g.passWrites ⊆ g.mergeWrites := fun _ hx => List.mem_append_left _ hx
  obtain ⟨bx, bp, r12, r13, r14, r15, controls⟩ := saved
  have regs := old.regs.kept sp bp r12 r13 r14 controls df
  have id := old.candidate.id
  rw [old.regs.sp] at id
  have here : PassAt g ids win i o.values o.store :=
    ⟨regs, r.extend old.frame fr (fun _ hx => pass (sub hx)), r.stored old.frame fr sub old.stored cap,
      ⟨by rw [bx]; exact old.candidate.pos,
       by rw [regs.sp]; exact (fr.load r.id.1 (fun x hx => Apart.of_space' old.frame.space (r.idApart x hx))).trans id⟩,
      r15.trans old.cursor⟩
  rcases scanLookupPath cert s hs found with ⟨x, miss, held, _⟩ | ⟨x, id, hit, held, ax, hi, eq⟩
  · exact ⟨x, o.store, win, appendPath probe miss, passKeptV5 here (fun j hj => held j (by intro e; apply hj; simp_all))⟩
  · have current := passKeptV5 here held
    let candidate : Candidate ids := ⟨i, id, inside, hi, eq.symm⟩
    have room := r.score x o.store id current.regs current.frame hi ax
    have sep := Apart.of_space' current.frame.space r.scoreApart
    obtain ⟨w, score, next, _, ctrl, keep, fr'⟩ := scoreWinner s current.candidate candidate
      (by rw [ax, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)])
      (by rw [current.cursor, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]) room (current.regs.sp ▸ sep)
    have tail := blockPath cert hs rfl score
    have wr : KeptBytes o.store (scoreStore (scoreChoice x o.store) x o.store) g.scoreWrites := by
      change KeptBytes _ _ [(g.sp + 4, 4), (g.sp + 8, 4)]
      rw [← current.regs.sp]; exact fr'
    have subScore : g.scoreWrites ⊆ g.passWrites := fun _ hx => List.mem_append_right _ hx
    have after : g.RegsAt w := by
      apply current.regs.kept
      all_goals first | exact congrArg (Value.get 64) (keep.get _ (by decide) (by decide))
                      | exact ctrl | exact keep.get 22 (by decide) (by decide)
    exact ⟨w, _, _, appendPath (appendPath probe hit) tail, after, r.extend current.frame wr (fun _ hx => pass (subScore hx)),
      r.stored current.frame wr subScore current.stored cap, next,
      (congrArg (Value.get 64) (keep.get 15 (by decide) (by decide))).trans current.cursor⟩

/-- The loop visits each adjacent pair, carrying the machine-selected winner. -/
private theorem scanPassV5Path (cert : Code ["encode"]) (lookup : LookupPath) (fmt : FormatPath) {g ids} (r : MergeRoom g) (s : Frames) (hs : ChatStack s) (remaining : Nat) {win i v m}
    (old : PassAt g ids win i v m) (valid : Sequence ids) (cap : ids.length ≤ 1152)
    (end_ : i + remaining + 1 = ids.length) :
    ∃ w k winner, Path (if remaining = 0 then block 14 b14 v m s else block 8 b8 v m s) (block 14 b14 w k s) ∧
      PassAt g ids winner (ids.length - 1) w k := by
  induction remaining generalizing win i v m with
  | zero =>
    have last : ids.length - 1 = i := by omega
    exact ⟨v, m, win, reflPath _, last ▸ old⟩
  | succ n ih =>
    have inside : i + 1 < ids.length := by omega
    obtain ⟨x, m', pick, test, here⟩ := testPairV5Path cert lookup fmt r s hs old valid cap inside
    have len : ids.length - 1 + 1 = ids.length := by omega
    have count : memLoad m' (word x 14) 32 = BitVec.ofNat 32 (ids.length - 1 + 1) := by rw [here.regs.num, len, here.stored.number]
    have rd : Readable m' (word x 14) 4 := here.regs.num ▸ here.frame.readable r.count
    obtain ⟨y, step, cursor, held⟩ := advanceScan s rd count here.cursor (by omega) (by omega)
    have regs := here.regs.pure (fun j hj => held j (by intro e; apply hj; simp_all))
    have bx : word y 3 = word x 3 := congrArg (Value.get 64) (held.get 3 (by decide) (by decide))
    have sp : word y 4 = word x 4 := congrArg (Value.get 64) (held.get 4 (by decide) (by decide))
    have next : PassAt g ids pick (i + 1) y m' :=
      ⟨regs, here.frame, here.stored, ⟨bx ▸ here.candidate.pos, sp ▸ here.candidate.id⟩, cursor⟩
    obtain ⟨w, k, result, path, after⟩ := ih next (by omega)
    have check := blockPath cert hs rfl step
    by_cases done_ : n = 0
    · simp only [done_, ↓reduceIte] at path
      simp only [show ¬i + 1 < ids.length - 1 by omega, ↓reduceIte] at check
      exact ⟨w, k, result, appendPath (appendPath test check) path, after⟩
    · simp only [done_, ↓reduceIte] at path
      simp only [show i + 1 < ids.length - 1 by omega, ↓reduceIte] at check
      exact ⟨w, k, result, appendPath (appendPath test check) path, after⟩

private theorem fullScanV5Path (cert : Code ["encode"]) (lookup : LookupPath) (fmt : FormatPath) {g ids v m} (r : MergeRoom g) (s : Frames) (hs : ChatStack s) (regs : g.RegsAt v)
    (frame : KeptBytes g.seed m g.mergeWrites) (stored : Stored m g.array g.num ids)
    (valid : Sequence ids) (cap : ids.length ≤ 1152) :
    ∃ w k winner, Path (block 7 b7 v m s) (block 14 b14 w k s) ∧ PassAt g ids winner (ids.length - 1) w k := by
  obtain ⟨x, step, index, pos, held, wr⟩ := resetScan v m s (frame.readable r.rom)
    (regs.sp ▸ frame.writable r.idWrite) (regs.sp ▸ frame.writable r.scoreWrite)
  let k := startScores m (word v 4)
  have xregs : g.RegsAt x := by
    apply regs.kept
    all_goals first | exact congrArg (Value.get 64) (held.get _ (by decide) (by decide))
                    | apply savedControls_of_eq <;> first | exact congrArg (Value.get 64) (held.get _ (by decide) (by decide))
                                                          | exact congrArg (fun y : Value => mxcsrControlBits (y.get 32)) (held.get 39 (by decide) (by decide))
                    | exact held.get 22 (by decide) (by decide)
  have writes : KeptBytes m k g.scoreWrites := by change KeptBytes m k [(g.sp + 4, 4), (g.sp + 8, 4)]; rw [← regs.sp]; exact wr
  have score : g.scoreWrites ⊆ g.passWrites := fun _ hx => List.mem_append_right _ hx
  have all_ : g.passWrites ⊆ g.mergeWrites := fun _ hx => List.mem_append_left _ hx
  have num : memLoad k (g.sp + 4) 32 = 0xffffffff := by
    have first := KeptBytes.store m (g.sp + 4) (0xffffffff#32)
    have second := KeptBytes.store (memStore m (g.sp + 4) (0xffffffff#32)) (g.sp + 8) (initialScore m)
    unfold k startScores; rw [regs.sp]
    exact (second.load r.id.1 (fun x hx => List.mem_singleton.mp hx ▸ Apart.of_space' (first.space.trans frame.space) r.scoreApart)).trans
      (memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ (frame.writable r.idWrite))
  have at0 : PassAt g ids none 0 x k := ⟨xregs, r.extend frame writes (fun _ hx => all_ (score hx)),
    r.stored frame writes score stored cap, ⟨pos, xregs.sp ▸ num⟩, index⟩
  have two := valid.min
  obtain ⟨w, k', result, path, after⟩ := scanPassV5Path cert lookup fmt r s hs (ids.length - 1) at0 valid cap (by omega)
  simp only [show ids.length - 1 ≠ 0 by omega, ↓reduceIte] at path
  exact ⟨w, k', result, appendPath (blockPath cert hs rfl step) path, after⟩

private theorem mergePassV5Path (cert : Code ["encode"]) (lookup : LookupPath) (fmt : FormatPath) {g v m ids} (s : Frames) (hs : ChatStack s) (r : MergeArea g) (old : MergeState g ids v m) :
    (∃ w k, Path (block 7 b7 v m s) (block 19 b19 w k s) ∧ MergeState g ids w k ∧
      WinnerAt (ids := ids) none w k) ∨
    (∃ w k, ∃ c : Candidate ids, Path (block 7 b7 v m s) (block 7 b7 w k s) ∧
      MergeState g c.replace w k ∧ c.replace.length + 1 = ids.length) := by
  obtain ⟨x, k, win, scan, here⟩ := fullScanV5Path cert lookup fmt r.scan s hs old.regs old.frame old.stored old.valid old.cap
  obtain ⟨y, branch, held⟩ := winnerBranch s win here.candidate old.cap
  have next := blockPath cert hs rfl branch
  have regs := here.regs.pure (fun j hj => held j (by intro e; apply hj; simp_all))
  have bx : word y 3 = word x 3 := congrArg (Value.get 64) (held.get 3 (by decide) (by decide))
  have sp : word y 4 = word x 4 := congrArg (Value.get 64) (held.get 4 (by decide) (by decide))
  have candidate : WinnerAt win y k := ⟨bx ▸ here.candidate.pos, sp ▸ here.candidate.id⟩
  have cap := old.cap
  cases win with
  | none =>
    exact .inl ⟨y, k, appendPath scan next,
      ⟨regs, here.frame, here.stored, old.valid, cap⟩, candidate⟩
  | some c =>
    have area : ReplaceArea k g.array g.num ids.length :=
      ⟨⟨here.stored.read, here.frame.writable r.array, here.frame.readable r.scan.count,
        Apart.of_space' here.frame.space r.separate, here.stored.number, cap⟩,
        here.frame.writable r.count, r.injective.of_space here.frame.space⟩
    obtain ⟨w, body, kept, out, seq, len, wr⟩ := replaceRunPath cert s hs area c candidate (regs.sp ▸ here.frame.readable r.scan.id)
      regs.array regs.num here.stored old.valid
    have regs' : g.RegsAt w := by
      apply regs.kept
      all_goals first | exact congrArg (Value.get 64) (kept.get _ (by decide) (by decide))
                      | apply savedControls_of_eq <;> first | exact congrArg (Value.get 64) (kept.get _ (by decide) (by decide))
                                                            | exact congrArg (fun z : Value => mxcsrControlBits (z.get 32)) (kept.get 39 (by decide) (by decide))
                      | exact kept.get 22 (by decide) (by decide)
    have frame := r.scan.extend here.frame wr (fun _ hx => List.mem_append_right g.passWrites hx)
    exact .inr ⟨w, _, c, appendPath (appendPath scan next) body,
      ⟨regs', frame, out, seq, by omega⟩, len⟩

/-- A successful replacement shortens the sequence by one, bounding the restarts. -/
private theorem mergeLoopV5Path (cert : Code ["encode"]) (lookup : LookupPath) (fmt : FormatPath) {g} (s : Frames) (hs : ChatStack s) (r : MergeArea g) (fuel : Nat) {ids v m}
    (old : MergeState g ids v m) (bound : ids.length ≤ fuel) :
    ∃ w k out, Path (block 7 b7 v m s) (block 19 b19 w k s) ∧
      MergeState g out w k ∧ out.length ≤ ids.length ∧ WinnerAt (ids := out) none w k := by
  induction fuel generalizing ids v m with
  | zero => have := old.valid.min; omega
  | succ n ih =>
    rcases mergePassV5Path cert lookup fmt s hs r old with ⟨w, k, step, fin, miss⟩ | ⟨x, m', c, step, after, len⟩
    · exact ⟨w, k, ids, step, fin, Nat.le_refl _, miss⟩
    · obtain ⟨w, k, out, path, fin, le, miss⟩ := ih after (by omega)
      exact ⟨w, k, out, appendPath step path, fin, by omega, miss⟩

private theorem mergeToReleaseV5Path (cert : Code ["encode"]) (lookup : LookupPath) (fmt : FormatPath) {g ids v m} (s : Frames) (hs : ChatStack s) (r : MergeArea g) (old : MergeState g ids v m)
    (eos : ∀ k, KeptBytes g.seed k g.mergeWrites → Readable k (g.sp + 12) 1 ∧ memLoad k (g.sp + 12) 8 = 0) :
    ∃ w k out, Path (block 5 b5 v m s) (block 21 b21 w k s) ∧
      MergeState g out w k ∧ out.length ≤ ids.length := by
  obtain ⟨x, entry, _, held⟩ := enterScanPath cert s hs (old.regs.num ▸ old.frame.readable r.scan.count)
    (old.regs.num ▸ old.stored.number) old.valid.min old.cap
  have regs := old.regs.pure (fun j hj => held j (by intro e; apply hj; simp_all))
  obtain ⟨y, k, out, body, fin, len, _⟩ := mergeLoopV5Path cert lookup fmt s hs r ids.length { old with regs := regs } (Nat.le_refl _)
  obtain ⟨rd, zero⟩ := eos k fin.frame
  obtain ⟨w, step, keep⟩ := noEos (v := y) s (fin.regs.sp ▸ rd) (fin.regs.sp ▸ zero)
  have end_ := blockPath cert hs rfl step
  exact ⟨w, k, out, appendPath (appendPath entry body) end_,
    { fin with regs := fin.regs.pure (fun j hj => keep j (by intro e; apply hj; simp_all)) }, len⟩

end ScratchMergePath

/-- Follow merge candidates, formatting, search and restart through the release block. -/
theorem scratchMergePath (code : Code ["encode"]) (lookup : LookupPath) (format : FormatPath) : MergePath := by
  intro g ids v m st hs area state eos
  obtain ⟨w, k, out, path, after, _⟩ :=
    ScratchMergePath.mergeToReleaseV5Path code lookup format st hs area state eos
  exact ⟨w, k, out, path, after⟩

end ProvableZdr.Llama2c.Parts.Encode
