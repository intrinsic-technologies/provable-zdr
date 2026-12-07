import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Path

namespace ProvableZdr.Llama2c.Parts.Encode

open LinuxUser Llama2c.ChatLoop
open Parts.Chat (ChatStack)
open Parts.Chat.NativeEncode
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUserProofs LinuxUserProofs.VM Llama2c.BuildTokenizer.Encode Img.Fn.encode Llama2c.Main.BuildTokenizerSampler

namespace ScratchInputPath

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

private theorem prepend {a b c} (here : Instruction a) (go : a.step Img.image = .next b) (rest : Path b c) :
    Path a c := by
  obtain ⟨n,p,h⟩ := rest
  refine ⟨n+1,.succ go p,?_⟩
  intro i u lt walk
  cases walk with
  | zero => exact here
  | succ edge tail =>
    cases Thread.Outcome.next.inj (go.symm.trans edge)
    exact h _ _ (by omega) tail

private theorem join {a b c} (first : Path a b) (rest : Path b c) : Path a c := by
  obtain ⟨n,steps,src⟩ := first
  induction steps with
  | zero => exact rest
  | succ go _ ih =>
    apply prepend (src 0 _ (by omega) (.zero _)) go
    apply ih <;> first | exact rest | exact fun i u lt path => src (i+1) u (by omega) (.succ go path)

private theorem stays {n} {bd : Body KernelData n} (hb : BodyKeeps bd)
    {k scope m c} (go : bd.advance (dialect Img.code) k scope m = some c) : BodyKeeps c.body := by
  induction k generalizing n m with
  | zero => cases go; exact hb
  | succ k ih =>
    cases bd with
    | terminate => cases go; trivial
    | letOp op operands tail =>
      simp only [Block.advance,dialect_eval] at go
      split at go
      · exact ih hb.2 go
      · cases go

private theorem withinBlock (cert : Code ["encode"]) {n t u} (p : StepsN Img.image n t u)
    (name : t.fn = "encode") (stack : ChatStack t.stack)
    (cap : n ≤ max 1 ((counts t.label).length-t.index)) (keeps : BodyKeeps t.cursor.body)
    (local_ : ExpiryLocal Img.code t.cursor.body) : Path t u := by
  induction p with
  | zero => exact ⟨0,.zero _,fun _ _ lt _ => by omega⟩
  | @succ j t mid last go tail ih =>
    have here : Instruction t := by
      refine ⟨?_,?_,stack,?_,keeps,local_,?_⟩
      · rw [name]; left; decide +kernel
      · rw [name]; trivial
      · rw [name]; decide
      · intro l x k ag run
        exact cert.observe (u := t.withStore k) (show t.fn ∈ ["encode"] by simp [name])
          (show Certificates.ChatCode.ReachExt.chatReach t.fn t.label by rw [name]; trivial) ag run
    apply prepend here go
    cases j with
    | zero => cases tail; exact ⟨0,.zero _,fun _ _ lt _ => by omega⟩
    | succ j =>
      have found : Img.image.func t.fn = some (ir Img.place_encode) := name ▸ encodeFn
      have lt : t.index + 1 < ((ir Img.place_encode).counts t.label).length := by
        change t.index+1 < (counts t.label).length
        omega
      rw [Thread.step_inside found lt] at go
      split at go
      · rename_i cur adv
        cases go
        exact ih name stack (by change j+1 ≤ max 1 ((counts t.label).length-(t.index+1)); omega)
          (stays keeps adv) (local_.advance adv 0 {} ⟨.monotonic,0⟩ default).2.1
      · contradiction

private structure Segment (n : Nat) (a b : Thread KernelData) : Prop where
  steps : StepsLe Img.image n a b
  path : Path a b

private theorem Segment.trans {a b c n m} (p : Segment n a b) (q : Segment m b c) :
    Segment (n+m) a c := ⟨p.steps.trans q.steps,join p.path q.path⟩

private theorem Segment.mono {a b n m} (p : Segment n a b) (le : n ≤ m) :
    Segment m a b := ⟨p.steps.mono le,p.path⟩

private theorem blockAt (cert : Code ["encode"]) {s : Frames} (stack : ChatStack s)
    {b body v m u n} (step : (block b body v m s).blockStep Img.image = .next u)
    (cap : max 1 (counts b).length ≤ n)
    (hit : (ir Img.place_encode).blocks b = some (body Img.place_encode) := by rfl) :
    Segment n (block b body v m s) u := by
  obtain ⟨e,found,eqn⟩ := Image.func_eq_some encodeFn
  have linked : e.func.blocks b = some (body Img.place_encode) := by simpa only [eqn] using hit
  obtain ⟨keeps,local_⟩ := cert.bodies (show "encode" ∈ ["encode"] by decide) found
    (show Certificates.ChatCode.ReachExt.chatReach "encode" b from trivial) linked
  exact ⟨StepsLe.blockAt encodeFn step cap,
    withinBlock cert (StepsN.of_blockStep (t := block b body v m s) encodeFn step) rfl stack (Nat.le_refl _) keeps local_⟩

private theorem extendGroupTrace (cert : Code ["encode"]) (v : Regs) (m : KernelData) (s : Frames) (stack : ChatStack s) :
    ∃ w, Segment 6 (block 37 b37 v m s) (block 35 b35 w m s) ∧
      word w 3=word v 3+1 ∧ word w 15=word v 15+1 ∧ word w 2=word v 12+word v 15 ∧
      (word w 1).setWidth 8=(if word v 15+1=4 then 0 else 1) ∧ RegistersKeptBut [1,2,3,15,19] v w := by
  have adv : ∃ x, (block 37 b37 v m s).blockStep Img.image=.next (block 38 b38 x m s) ∧
      word x 3=word v 3+1 ∧ RegistersKeptBut [3] v x := by
    rw [Thread.blockStep_enter encodeFn,b37_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,rfl,by program_kept_but⟩
  obtain ⟨x,step,cur,held⟩ := adv
  have more : ∃ w, (block 38 b38 x m s).blockStep Img.image=.next (block 35 b35 w m s) ∧
      word w 15=word x 15+1 ∧ word w 2=word x 12+word x 15 ∧
      (word w 1).setWidth 8=(if word x 15+1=4 then 0 else 1) ∧ RegistersKeptBut [1,2,15,19] x w := by
    rw [Thread.blockStep_enter encodeFn,b38_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    refine ⟨_,rfl,rfl,rfl,?_,by program_kept_but⟩
    change (mergeGPR 8 _ _).setWidth 8=_
    rw [setWidth_mergeGPR8,cmpSpec_ZF]
    change (if (!(word x 15+1 == 4#64)) then (1#8) else 0)=(if word x 15+1=4 then 0 else 1)
    simp
  obtain ⟨w,last,n,dst,flag,kept⟩ := more
  have r12 := congrArg (Value.get 64) (held.get 12 (by decide) (by decide))
  have r15 := congrArg (Value.get 64) (held.get 15 (by decide) (by decide))
  change word x 12=word v 12 at r12
  change word x 15=word v 15 at r15
  refine ⟨w,(blockAt cert stack step (by decide : max 1 (counts 37).length≤1)).trans
    (blockAt cert stack last (by decide : max 1 (counts 38).length≤5)),
    (congrArg (Value.get 64) (kept.get 3 (by decide) (by decide))).trans cur,r15 ▸ n,r12 ▸ r15 ▸ dst,r15 ▸ flag,?_⟩
  intro i hi
  exact (kept i (by intro h; apply hi; simp_all)).trans (held i (by intro h; apply hi; simp_all))


private theorem proj {v w : Regs} {l : List Nat} (keep : RegistersKeptBut l v w) (i : Nat) (hi : i<Reg.count) (hl : i∉l) :
    word w i hi=word v i hi := congrArg (Value.get 64) (keep.get i hi hl)

set_option maxRecDepth 8000 in
/-- Consume exactly the next group of one to four bytes and arrive at the
    code-point search. Bytes in the tail need not be well-formed UTF-8. -/
private theorem gatherLoopTrace (cert : Code ["encode"]) (s : Frames) (stack : ChatStack s) {m v pre b rest} (h : GatherState m v pre b rest) :
    ∃ w k taken tail, Segment (15*(4-pre.length)) (block 35 b35 v m s) (block 28 b28 w k s) ∧
      Gathered m v pre (b::rest) taken tail k w := by
  generalize fuelEq : 4-pre.length=fuel
  induction fuel generalizing m v pre b rest with
  | zero => have := h.short; omega
  | succ n ih =>
    let k := gatherStore m (word v 12) pre.length b
    have fr : KeptBytes m k [(word v 12,57)] := gatherFrame h.scratch h.short
    obtain ⟨x,step,ax,kept,key,tail⟩ := h.step s
    have first := blockAt cert stack step (by decide : max 1 (counts 35).length≤7)
    have cap := h.short
    have single (w : Regs) (held : RegistersKeptBut [0,2,19] v w)
        (stop : continuation (rest.headD 0).toBitVec=false ∨ pre.length+1=4) :
        Gathered m v pre (b::rest) [b] rest k w := by
      have ptr := proj held 12 (by decide) (by decide)
      have cur := proj held 3 (by decide) (by decide)
      exact ⟨rfl,by simp,by simp; omega,ptr ▸ key,cur ▸ tail,
        by rw [proj held 15 (by decide) (by decide),h.size]; simp,
        by simpa using cur,fun i hi => held i (by intro e; apply hi; simp_all),fr,by simpa using stop⟩
    by_cases cont : continuation (rest.headD 0).toBitVec=true
    · rw [ite_eq_left cont] at first
      obtain ⟨y,gate,gkeep⟩ := lengthGate x k s
      have second := blockAt cert stack gate (by decide : max 1 (counts 36).length≤2)
      have held : RegistersKeptBut [0,2,19] v y := fun i hi =>
        (gkeep i (by intro e; apply hi; simp_all)).trans (kept i hi)
      have flag := congrArg (BitVec.setWidth 8) (proj kept 1 (by decide) (by decide))
      rw [flag,h.flag] at second
      by_cases full : pre.length+1=4
      · simp only [full,↓reduceIte] at second
        exact ⟨y,k,[b],rest,(first.trans second).mono (by omega),single y held (.inr full)⟩
      · simp only [full,↓reduceIte] at second
        cases rest with
        | nil => contradiction
        | cons c cs =>
          obtain ⟨z,third,cursor,size,dest,flag',more⟩ := extendGroupTrace cert y k s stack
          have cur : word z 3=word v 3+1 := cursor.trans (congrArg (·+1) (proj held 3 (by decide) (by decide)))
          have buf : word z 12=word v 12 := (proj more 12 (by decide) (by decide)).trans (proj held 12 (by decide) (by decide))
          have prev : word y 15=BitVec.ofNat 64 (pre.length+1) := (proj held 15 (by decide) (by decide)).trans h.size
          have len : (pre++[b]).length=pre.length+1 := by simp
          have idx : word y 15+1=BitVec.ofNat 64 ((pre++[b]).length+1) := by rw [prev,len,BitVec.ofNat_add (pre.length+1) 1]; rfl
          have neg : BitVec.ofNat 64 ((pre++[b]).length+1)=4 ↔ (pre++[b]).length+1=4 := by
            constructor
            · intro eq
              have n := congrArg BitVec.toNat eq
              change ((pre++[b]).length+1)%(2^64)=4 at n
              omega
            · rintro eq; rw [eq]; rfl
          have after : GatherState k z (pre++[b]) c cs := by
            refine ⟨buf ▸ h.scratch.ofSpace fr.space,h.injective.of_space fr.space,buf ▸ Llama2c.BuildTokenizer.Encode.Prefix.ofString key,
              cur ▸ tail,?_,?_,?_,size.trans idx,?_,by omega⟩
            · rw [cur,buf]
              have a : (word v 3+1).toNat=(word v 3).toNat+1 :=
                toNat_add_ofNat h.text.2.1.1 (show 1<(b::c::cs).length+1 by simp)
              exact Apart.of_space' fr.space (h.apart.symm.sub h.text.2.1.1 (by omega) (by simp at *; omega)).symm
            · rw [proj more 0 (by decide) (by decide),proj gkeep 0 (by decide) (by decide),ax]
              simp
            · rw [dest,buf,proj held 12 (by decide) (by decide),prev,len]
            · rw [flag',idx]; simp only [neg]
          obtain ⟨w,k',t,rest,path,out⟩ := ih after (by omega)
          have keepAll : RegistersKeptBut [0,1,2,3,15,19] v w := by
            intro i hi
            exact (out.kept i hi).trans ((more i (by intro e; apply hi; simp_all)).trans (held i (by intro e; apply hi; simp_all)))
          have mem' := out.frame
          rw [buf] at mem'
          have post : Gathered m v pre (b::c::cs) (b::t) rest k' w := by
            have eq : pre++b::t=(pre++[b])++t := by simp
            refine ⟨congrArg (b::·) out.split,by simp,eq ▸ out.length,eq ▸ out.key,out.tail,eq ▸ out.count,?_,keepAll,
              fr.extend mem' (List.mem_singleton_self _) (Nat.le_refl _) (Nat.le_refl _) h.scratch.low,eq ▸ out.stop⟩
            rw [out.cursor,cur]
            have pos := out.nonempty
            have dist : 1+(t.length-1)=(b::t).length-1 := by simp; omega
            change word v 3+BitVec.ofNat 64 1+BitVec.ofNat 64 (t.length-1)=_
            rw [BitVec.add_assoc,←BitVec.ofNat_add,dist]
          exact ⟨w,k',b::t,rest,(((first.trans second).trans third).trans path).mono (by omega),post⟩
    · rw [ite_eq_right cont] at first
      exact ⟨x,k,[b],rest,first.mono (by omega),single x kept (.inl (Bool.eq_false_iff.mpr cont))⟩

private def Begin (v w : Regs) : Prop := word w 2=word v 12 ∧ word w 15=1 ∧
  (word w 1).setWidth 8=1 ∧ RegistersKeptBut [1,2,15,19,20,21] v w

private theorem beginGroup (cert : Code ["encode"]) (v : Regs) (m : KernelData) (s : Frames) (stack : ChatStack s) :
    ∃ w, Segment 11 (block 33 b33 v m s) (block 35 b35 w m s) ∧ Begin v w := by
  have following : ∃ x, (block 33 b33 v m s).blockStep Img.image=.next
      (if ((word v 0).setWidth 32 &&& 192)==128 then block 44 b44 x m s else block 34 b34 x m s) ∧
      RegistersKeptBut [2,19] v x := by
    rw [Thread.blockStep_enter encodeFn,b33_eval]
    simp only [cmpSpec_ZF,word]
    by_cases h : (((Value.get 64 v[0]).setWidth 32 &&& 192) == 128)=true <;>
      simp only [h,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn] <;>
      exact ⟨_,rfl,by program_kept_but⟩
  obtain ⟨x,step,held⟩ := following
  have first := blockAt cert stack step (by decide : max 1 (counts 33).length≤4)
  have x12 := proj held 12 (by decide) (by decide)
  split at first
  · have reset : ∃ y, (block 44 b44 x m s).blockStep Img.image=.next (block 38 b38 y m s) ∧
        word y 15=0 ∧ RegistersKeptBut [15,19,20,21] x y := by
      rw [Thread.blockStep_enter encodeFn,b44_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
      exact ⟨_,rfl,rfl,by program_kept_but⟩
    obtain ⟨y,rst,count,keep⟩ := reset
    have start : ∃ w, (block 38 b38 y m s).blockStep Img.image=.next (block 35 b35 w m s) ∧ Begin y w := by
      change Value.get 64 y[15]=0 at count
      rw [Thread.blockStep_enter encodeFn,b38_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
      refine ⟨_,rfl,?_,?_,?_,by program_kept_but⟩
      · change Value.get 64 y[12]+Value.get 64 y[15]=Value.get 64 y[12]; rw [count]; exact BitVec.add_zero _
      · change Value.get 64 y[15]+1=_; rw [count]; rfl
      · change (mergeGPR 8 _ _).setWidth 8=1; rw [setWidth_mergeGPR8,count]; rfl
    obtain ⟨w,start,dx,n,flag,kept⟩ := start
    exact ⟨w,((first.trans (blockAt cert stack rst (by decide : max 1 (counts 44).length≤2))).trans
      (blockAt cert stack start (by decide : max 1 (counts 38).length≤5))),dx.trans ((proj keep 12 (by decide) (by decide)).trans x12),
      n,flag,fun i hi => (kept i hi).trans ((keep i (by intro e; apply hi; simp_all)).trans (held i (by intro e; apply hi; simp_all)))⟩
  · have start : ∃ w, (block 34 b34 x m s).blockStep Img.image=.next (block 35 b35 w m s) ∧ Begin x w := by
      rw [Thread.blockStep_enter encodeFn,b34_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
      exact ⟨_,rfl,rfl,rfl,rfl,by program_kept_but⟩
    obtain ⟨w,start,dx,n,flag,kept⟩ := start
    exact ⟨w,(first.trans (blockAt cert stack start (by decide : max 1 (counts 34).length≤3))).mono (by decide),
      dx.trans x12,n,flag,fun i hi => (kept i hi).trans (held i (by intro e; apply hi; simp_all))⟩



/-- The input-loop entry handles both a leading byte and a stray continuation.
    Both paths begin with an empty scratch prefix, as required after a lookup. -/
private theorem inputGroupTrace (cert : Code ["encode"]) (s : Frames) (stack : ChatStack s) {m v b rest} (buf : Musl.Fmt.Region m (word v 12) 57) (inj : AllInjective m)
    (str : CString m (word v 3) (b::rest)) (apart : Apart m (word v 3) ((b::rest).length+1) (word v 12) 57)
    (byte : (word v 0).setWidth 8=b.toBitVec) :
    ∃ w k taken tail, Segment 71 (block 33 b33 v m s) (block 28 b28 w k s) ∧
      taken++tail=b::rest ∧ 0<taken.length ∧ taken.length≤4 ∧ CString k (word w 12) taken ∧
      CString k (word w 3+1) tail ∧ word w 15=BitVec.ofNat 64 taken.length ∧
      word w 3=word v 3+BitVec.ofNat 64 (taken.length-1) ∧
      RegistersKeptBut [0,1,2,3,15,19,20,21] v w ∧ KeptBytes m k [(word v 12,57)] ∧
      (continuation (tail.headD 0).toBitVec=false ∨ taken.length=4) := by
  obtain ⟨x,start,dx,n,flag,held⟩ := beginGroup cert v m s stack
  have ptr := proj held 12 (by decide) (by decide)
  have cur := proj held 3 (by decide) (by decide)
  have state : GatherState m x [] b rest :=
    ⟨ptr ▸ buf,inj,⟨by simp,by simp⟩,cur ▸ str,ptr ▸ cur ▸ apart,
      (congrArg (BitVec.setWidth 8) (proj held 0 (by decide) (by decide))).trans byte,
      by simpa [ptr] using dx,n,flag,by decide⟩
  obtain ⟨w,k,t,r,body,out⟩ := gatherLoopTrace cert s stack state
  exact ⟨w,k,t,r,start.trans body,out.split,out.nonempty,out.length,out.key,out.tail,out.count,cur ▸ out.cursor,
    fun i hi => (out.kept i (by intro e; apply hi; simp_all)).trans (held i (by intro e; apply hi; simp_all)),ptr ▸ out.frame,out.stop⟩


private theorem pointerTest (v : Regs) (m : KernelData) (s : Frames) (rd : Readable m (word v 14) 4) :
    ∃ w, (block 29 b29 v m s).blockStep Img.image=.next
      (if word v 0=0 then block 39 b39 w m s else block 30 b30 w m s) ∧
      word w 0=word v 0 ∧ EmitRegs v w m := by
  unfold word at rd
  rw [Thread.blockStep_enter encodeFn,b29_eval]
  simp only [rd,↓reduceIte,BitVec.and_self,Refine.testFlags_ZF]
  by_cases zero : word v 0=0
  · have eq : (Value.get 64 v[0]==0)=true := beq_iff_eq.mpr zero
    simp only [eq,zero,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,zero,⟨rfl,rfl,by program_kept_but⟩⟩
  · have eq : (Value.get 64 v[0]==0)=false := beq_eq_false_iff_ne.mpr zero
    simp only [eq,zero,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,rfl,⟨rfl,rfl,by program_kept_but⟩⟩

/-- A non-null hit loads its live ID. The minus-one sentinel at the
    second branch is impossible for a member of the sorted vocabulary. -/
private theorem hitTest {v m} (s : Frames) {i : Nat} (bound : i<32000)
    (rd : Readable m (word v 0+8) 4) (id : memLoad m (word v 0+8) 32=BitVec.ofNat 32 i) :
    ∃ w, (block 30 b30 v m s).blockStep Img.image=.next (block 31 b31 w m s) ∧
      word w 0=BitVec.ofNat 64 i ∧ RegistersKeptBut [0,19] v w := by
  have ne : (BitVec.ofNat 32 i==0xffffffff)=false := by
    apply beq_eq_false_iff_ne.mpr
    intro h
    have e := congrArg BitVec.toNat h
    change i%(2^32)=4294967295 at e; omega
  unfold word at rd id
  rw [Thread.blockStep_enter encodeFn,b30_eval]
  simp only [rd,id,cmpSpec_ZF,ne,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
  refine ⟨_,rfl,?_,by program_kept_but⟩
  change (BitVec.ofNat 32 i).setWidth 64=_
  exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)

/-- The actual bsearch continuation reaches the unrolled fallback only
    when every frozen vocabulary entry differs from the buffered bytes. -/
private theorem codepointResultTrace (cert : Code ["encode"]) {key v m} (s : Frames) (stack : ChatStack s) (rd : Readable m (word v 14) 4) (found : Lookup m (word v 0) key) :
    (∃ w, Segment 5 (block 29 b29 v m s) (block 39 b39 w m s) ∧
      EmitRegs v w m ∧ ∀ i<32000, key≠Calls.Tokenizer.piece i) ∨
    (∃ w i, Segment 8 (block 29 b29 v m s) (block 31 b31 w m s) ∧
      EmitRegs v w m ∧ word w 0=BitVec.ofNat 64 i ∧ i<32000 ∧ key=Calls.Tokenizer.piece i) := by
  obtain ⟨x,step,ax,args⟩ := pointerTest v m s rd
  rcases found with ⟨zero,absent⟩|⟨nz,read,i,valid,eq,cell⟩
  · rw [ite_eq_left zero] at step
    exact .inl ⟨x,blockAt cert stack step (by decide),args,absent⟩
  · rw [ite_eq_right nz] at step
    obtain ⟨w,next,result,kept⟩ := hitTest s valid (ax ▸ read) (ax ▸ cell)
    have path := blockAt cert stack step (by decide : max 1 (counts 29).length≤5)
    have tail_ := blockAt cert stack next (by decide : max 1 (counts 30).length≤3)
    refine .inr ⟨w,i,path.trans tail_,⟨?_,?_,?_⟩,result,valid,eq⟩
    · exact (congrArg (Value.get 64) (kept.get 1 (by decide) (by decide))).trans args.count
    · exact (congrArg (Value.get 64) (kept.get 2 (by decide) (by decide))).trans args.dest
    · intro j hj
      exact (kept j (by intro h; apply hj; simp_all)).trans (args.held j hj)


private def successor : ByteSite → ByteSite
  | .first => .second | .second => .third | .third => .fourth | .fourth => .fourth

private theorem byteBranch (a : ByteSite) {v : Regs} {n : Nat} (inside : a.offset<n) (lim : n≤4)
    (size : word v 15=BitVec.ofNat 64 n) : a.more v=decide (a.offset+1<n) := by
  have cases_ : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases cases_ with rfl|rfl|rfl|rfl <;> cases a <;>
    simp_all only [ByteSite.offset,ByteSite.more] <;> first | rfl | omega

private theorem nextSite {a : ByteSite} (small : a.offset+1<4) :
    (successor a).offset=a.offset+1 ∧ (successor a).body=a.nextBody ∧ successor a≠.first := by
  cases a <;> simp_all [ByteSite.offset,ByteSite.body,ByteSite.nextBody,successor]

private def byteId (b : UInt8) := b.toNat+3

private theorem byteWalk (cert : Code ["encode"]) (s : Frames) (stack : ChatStack s) {base num buf key} (lim : key.length≤4) (rest : List UInt8)
    {m v} {a : ByteSite} {prefix_ b ids} (splitKey : key=prefix_++b::rest) (offset : a.offset=prefix_.length)
    (area : EmitArea m base num buf key) (reg : EmitAt v base num buf key) (st : Stored m base num ids)
    (fits : ids.length+(b::rest).length≤1152)
    (firstCount : a=.first → (word v 1).setWidth 32=BitVec.ofNat 32 (ids.length+1))
    (firstDest : a=.first → word v 2=Assistant.cell base ids.length) :
    ∃ w k, Segment (8*(b::rest).length) (block (39+a.offset) a.body v m s) (block 43 b43 w k s) ∧
      RegistersKeptBut [0,1,2,19] v w ∧ EmitArea k base num buf key ∧
      Stored k base num (ids++(b::rest).map byteId) ∧ KeptBytes m k [(num,4),(base,4608)] := by
  induction rest generalizing m v a prefix_ b ids
  all_goals
      have inside : a.offset<key.length := by simp [splitKey,offset]
      have cap : ids.length<1152 := by simp only [List.length_cons] at fits; omega
      have head : key[a.offset]=b := by
        simp only [splitKey,offset,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero]
      obtain ⟨x,path,held,area',out,fr⟩ := byteAppend area reg st s a inside cap firstCount firstDest
      simp only [head] at out
      have first := blockAt cert stack path
        (show max 1 (counts (39+a.offset)).length≤8 by cases a <;> decide) (by cases a <;> rfl)
      rw [byteBranch a inside lim reg.size] at first
  case nil =>
    have end_ : key.length=a.offset+1 := by simp [splitKey,offset]
    simp only [end_,Nat.lt_irrefl,decide_false,Bool.false_eq_true,↓reduceIte] at first
    exact ⟨x,_,first,held,area',out,fr⟩
  case cons c cs ih =>
    have onward : a.offset+1<key.length := by simp [splitKey,offset]
    simp only [onward,decide_true,↓reduceIte] at first
    obtain ⟨ix,body,notFirst⟩ := nextSite (by omega : a.offset+1<4)
    have continuationKey : key=(prefix_++[b])++c::cs := by simp [splitKey]
    obtain ⟨w,k,path',kept,done_,stored,frame⟩ := ih continuationKey
      (by simp [ix,offset] : (successor a).offset=(prefix_++[b]).length) area' (reg.kept held) out
      (by simp at fits ⊢; omega) (fun h => (notFirst h).elim) (fun h => (notFirst h).elim)
    have pathEq : 39+(successor a).offset=40+a.offset := by omega
    rw [pathEq,body] at path'
    have frame' := fr.absorb frame (fun r hr => ⟨r,hr,Nat.le_refl _,Nat.le_refl _,by
      rcases List.mem_cons.mp hr with rfl|hr
      · exact area.count.1
      · exact List.mem_singleton.mp hr ▸ area.array.1⟩)
    exact ⟨w,k,(first.trans path').mono (by simp; omega),fun i hi => (kept i hi).trans (held i hi),done_,
      by simpa [byteId,List.append_assoc] using stored,frame'⟩

/-- An entire fallback for a missed key reaches the input update after
    writing exactly its unsigned bytes plus three, in order. -/
private theorem fallbackRunTrace (cert : Code ["encode"]) {m v base num buf key ids} (s : Frames) (stack : ChatStack s) (area : EmitArea m base num buf key)
    (reg : EmitAt v base num buf key) (st : Stored m base num ids) (nonempty : 0<key.length)
    (cap : key.length≤4) (fits : ids.length+key.length≤1152)
    (firstCount : (word v 1).setWidth 32=BitVec.ofNat 32 (ids.length+1))
    (firstDest : word v 2=Assistant.cell base ids.length) :
    ∃ w k, Segment (8*key.length) (block 39 b39 v m s) (block 43 b43 w k s) ∧
      RegistersKeptBut [0,1,2,19] v w ∧ EmitArea k base num buf key ∧
      Stored k base num (ids++key.map (fun b => b.toNat+3)) ∧ KeptBytes m k [(num,4),(base,4608)] := by
  cases key with
  | nil => contradiction
  | cons b rest => exact byteWalk cert s stack cap rest (a:=.first) (prefix_:=[]) rfl rfl area reg st fits (fun _ => firstCount) (fun _ => firstDest)



private def Held (v w : Regs) := RegistersKeptBut [0,1,2,19] v w

private theorem heldWord {v w} (h : Held v w) (i : Nat) (hi : i<Reg.count) (live : i∉([0,1,2,19] : List Nat)) :
    word w i hi=word v i hi := congrArg (Value.get 64) (h.get i hi live)

private theorem compose {v x w} (first : Held v x) (last : RegistersKeptBut [0] x w) : Held v w :=
  fun i hi => (last i (by intro e; apply hi; simp_all)).trans (first i hi)

/-- Both results of a completed search reach the same input-cursor block.
    The footprint retains the NUL-terminated tail and the entire token prefix. -/
private theorem emitResultTrace (cert : Code ["encode"]) {m v base num buf key ids tail} (s : Frames) (stack : ChatStack s) (area : EmitArea m base num buf key)
    (reg : EmitAt v base num buf key) (st : Stored m base num ids) (found : Lookup m (word v 0) key)
    (positive : 0<key.length) (cap : key.length≤4) (fits : ids.length+key.length≤1152)
    (text : CString m (word v 3+1) tail) (apart : ∀ r∈emitWrites base num, Apart m (word v 3+1) (tail.length+1) r.1 r.2) :
    ∃ w k extra, Segment 42 (block 29 b29 v m s)
        (if tail=[] then block 5 b5 w k s else block 33 b33 w k s) ∧
      Emission key extra ∧ Stored k base num (ids++extra) ∧ CString k (word w 3) tail ∧
      word w 0=(tail.headD 0).toBitVec.setWidth 64 ∧ word w 3=word v 3+1 ∧
      RegistersKeptBut [0,1,2,3,19] v w ∧ KeptBytes m k (emitWrites base num) := by
  have reach : ∃ w k extra, Segment 39 (block 29 b29 v m s) (block 32 b32 w k s) ∧
      Emission key extra ∧ Stored k base num (ids++extra) ∧ Held v w ∧
      word w 0=(memLoad k (word w 3+1) 8).setWidth 64 ∧ KeptBytes m k (emitWrites base num) := by
    have rd : Readable m (word v 14) 4 := reg.count ▸ area.countRead
    rcases codepointResultTrace cert s stack rd found with ⟨x,path,args,absent⟩|⟨x,i,path,args,ax,hi,eq⟩
    · have rx := reg.kept args.held
      obtain ⟨n,ptr⟩ := args.slot st reg.array reg.count (by omega)
      obtain ⟨y,k,emit,held,_,out,fr⟩ := fallbackRunTrace cert s stack area rx st positive cap fits n ptr
      have keep : Held v y := fun j hj => (held j hj).trans (args.held j hj)
      have after : CString k (word y 3+1) tail := by
        rw [heldWord keep 3 (by decide) (by decide)]
        exact Trinkle.unchangedString text fr apart
      obtain ⟨w,step,peek,last⟩ := fallbackPeek y k s after.head.1
      have done_ := blockAt cert stack step (by decide : max 1 (counts 43).length≤2)
      have cur : word w 3=word y 3 := congrArg (Value.get 64) (last.get 3 (by decide) (by decide))
      exact ⟨w,k,_,((path.trans emit).trans done_).mono (by omega),.fallback absent,out,compose keep last,cur ▸ peek,fr⟩
    · obtain ⟨n,ptr⟩ := args.slot st reg.array reg.count (by omega)
      have rx := reg.kept args.held
      have xpos := heldWord args.held 3 (by decide) (by decide)
      have rd : Readable m (word x 3+1) 1 := xpos ▸ text.head.1
      obtain ⟨w,step,peek,last,out,fr⟩ := hitAppend s area st rx.count i (by omega) ax n ptr rd
      have done_ := blockAt cert stack step (by decide : max 1 (counts 31).length≤3)
      have cur : word w 3=word x 3 := congrArg (Value.get 64) (last.get 3 (by decide) (by decide))
      exact ⟨w,_,[i],(path.trans done_).mono (by decide),.hit i hi eq,out,compose args.held last,cur ▸ peek,fr⟩
  obtain ⟨x,k,extra,body,emitted,out,held,ax,fr⟩ := reach
  have cx := heldWord held 3 (by decide) (by decide)
  have str : CString k (word x 3+1) tail := cx ▸ Trinkle.unchangedString text fr apart
  obtain ⟨w,step,cur,al,last⟩ := advanceInput s str ax
  have done_ := blockAt cert stack step (by decide : max 1 (counts 32).length≤3)
  exact ⟨w,k,extra,body.trans done_,emitted,out,cur ▸ str,al,cx ▸ cur,
    fun i hi => (last i (by intro e; apply hi; simp_all)).trans (held i (by intro e; apply hi; simp_all)),fr⟩


private theorem inputStepV5Trace (cert : Code ["encode"]) (lookup : LookupPath) {g v m b bs ids} (room : InputRoom g) (s : Frames) (stack : ChatStack s) (old : InputState g v m (b :: bs) ids) :
    ∃ w k key tail extra,
      Path (block 33 b33 v m s) (if tail = [] then block 5 b5 w k s else block 33 b33 w k s) ∧
      key ++ tail = b :: bs ∧ 0 < key.length ∧ key.length ≤ 4 ∧ Emission key extra ∧ InputState g w k tail (ids ++ extra) := by
  have left : (g.buf, 57) ∈ g.collectWrites := List.mem_cons_self
  have collect : g.collectWrites ⊆ g.writes := fun _ hx => List.mem_append_left _ hx
  have scratch : [(g.buf, 57)] ⊆ g.collectWrites := fun _ hx => List.mem_singleton.mp hx ▸ left
  have stackWrites : g.lookupWrites ⊆ g.collectWrites := fun _ hx => List.mem_cons_of_mem _ hx
  have output : emitWrites g.array g.num ⊆ g.writes := fun _ hx => List.mem_append_right _ hx
  have buf := room.buf.ofSpace old.frame.space
  have cap := old.cap
  obtain ⟨x, n, key, tail, gather, cut, pos, limit, str, remaining, count, cursor, kept, writes, _⟩ :=
    inputGroupTrace cert s stack (old.regs.buf ▸ buf) (room.injective.of_space old.frame.space) old.text
      (old.regs.buf ▸ old.apart _ (collect left)) old.al
  rw [old.regs.buf] at writes
  have xt := old.regs.pure kept
  have nFrame := room.extend old.frame writes (fun _ hx => collect (scratch hx))
  have array := room.afterCollect old.frame writes scratch old.stored (by omega)
  have last := old.apart.suffix old.text cut pos cursor writes.space
  have xtKey : CString n g.buf key := xt.buf ▸ str
  have search := room.search x n key xt nFrame xtKey limit
  obtain ⟨o, look, found, saved, sp, df, searchWrites⟩ := lookup .codepoint s stack search
  change KeptBytes n o.store (SearchSite.codepoint.stackWrites (word x 4)) at searchWrites
  rw [xt.sp] at searchWrites
  have oFrame := room.extend nFrame searchWrites (fun _ hx => collect (stackWrites hx))
  obtain ⟨bx, bp, r12, r13, r14, r15, controls⟩ := saved
  have regs := xt.kept sp bp r12 r13 r14 controls df
  have stored := room.afterCollect nFrame searchWrites stackWrites array (by omega)
  have bufLow := room.buf.low
  have keyApart (target : BitVec 64) (n' : Nat) (away : Apart g.seed g.buf 57 target n') :
      Apart o.store g.buf (key.length + 1) target n' :=
    Apart.of_space' oFrame.space (away.symm.sub bufLow (Nat.le_refl _) (by omega)).symm
  have keyLive : CString o.store g.buf key := Trinkle.unchangedString xtKey searchWrites (fun x hx =>
    Apart.of_space' nFrame.space ((room.scratchAway x hx).symm.sub bufLow (Nat.le_refl _) (by omega)).symm)
  have area : EmitArea o.store g.array g.num g.buf key :=
    ⟨oFrame.writable room.num, oFrame.readable room.readCount, oFrame.writable room.array,
      Apart.of_space' oFrame.space room.countArray,
      keyLive, keyApart _ _ (room.numAway _ left).symm, keyApart _ _ (room.arrayAway _ left).symm,
      room.injective.of_space oFrame.space⟩
  have args : EmitAt o.values g.array g.num g.buf key := ⟨regs.array, regs.num, regs.buf, r15.trans count⟩
  have cutLen := congrArg List.length cut
  simp only [List.length_append] at cutLen
  have text := Trinkle.unchangedString remaining searchWrites (fun x hx => last _ (collect (stackWrites hx)))
  have safe : TextApart g o.store (word o.values 3 + 1) tail := by
    rw [bx]; exact fun r hr => Apart.of_space' searchWrites.space (last r hr)
  obtain ⟨w, k, extra, emit, made, out, ts, al, cur, held, writeIds⟩ := emitResultTrace cert s stack area args stored found pos limit
    (by omega) (bx ▸ text) (fun x hx => safe x (output hx))
  have state : InputState g w k tail (ids ++ extra) := by
    have roomLeft := made.bounds
    refine ⟨regs.pure (fun i hi => held i (by intro e; apply hi; simp_all)), room.extend oFrame writeIds output,
      ts, ?_, ?_, out, old.valid.append roomLeft.2, ?_⟩
    · rw [cur]; exact fun r hr => Apart.of_space' writeIds.space (safe r hr)
    · rw [al]; simp
    · rw [List.length_append]; omega
  exact ⟨w, k, key, tail, extra, join (join gather.path look) emit.path, cut, pos, limit, made, state⟩

private theorem inputLoopV5Trace (cert : Code ["encode"]) (lookup : LookupPath) {g} (room : InputRoom g) (s : Frames) (stack : ChatStack s) (fuel : Nat) {v m bs ids}
    (state : InputState g v m bs ids) (size : bs.length ≤ fuel) :
    ∃ w k out, Path
        (if bs = [] then block 5 b5 v m s else block 33 b33 v m s) (block 5 b5 w k s) ∧
      InputState g w k [] out ∧ out.length ≤ ids.length + bs.length := by
  induction fuel generalizing v m bs ids with
  | zero =>
    obtain rfl : bs = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨v, m, ids, ⟨0,.zero _,fun _ _ lt _ => by omega⟩, state, by simp⟩
  | succ n ih =>
    cases bs with
    | nil => exact ⟨v, m, ids, ⟨0,.zero _,fun _ _ lt _ => by omega⟩, state, by simp⟩
    | cons b bs =>
      obtain ⟨x, m', key, tail, extra, step, cut, pos, _, made, after⟩ := inputStepV5Trace cert lookup room s stack state
      have sizes := congrArg List.length cut
      simp only [List.length_append] at sizes
      obtain ⟨w, k, out, path, finish, le⟩ := ih after (by omega)
      have growth := made.bounds.1
      exact ⟨w, k, out, join step path, finish, by rw [List.length_append] at le; omega⟩


end ScratchInputPath

/-- Carry token storage through the input loop and each lookup to block 5. -/
theorem scratchInputPath (code : Code ["encode"]) (lookup : LookupPath) : InputPath := by
  intro g v m b bs ids st stack room state
  obtain ⟨w,k,out,path,after,_⟩ := ScratchInputPath.inputLoopV5Trace code lookup room st stack _ state (Nat.le_refl _)
  exact ⟨w,k,out,by simpa only [List.cons_ne_nil,↓reduceIte] using path,after⟩

end ProvableZdr.Llama2c.Parts.Encode
