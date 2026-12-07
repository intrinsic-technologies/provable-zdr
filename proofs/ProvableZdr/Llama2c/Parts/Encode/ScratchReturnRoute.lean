import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Stages

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

open Llama2c.BuildTokenizer.Encode Llama2c.Main.BuildTokenizerSampler Img.Fn.encode

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace ScratchReturnRoute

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

private theorem visitStack (v : Visit) : ChatStack v.stack := by
  refine ⟨_,rfl,?_⟩
  intro fr mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_,_,_,rfl,.inl (by decide),True.intro⟩

/-- The first instruction of block 22 writes the count. The following
    instruction in that same block attempts to store BOS in the null array. -/
private theorem bosCursor {v m s u} (path : StepsN Img.image 1 (block 22 b22 v m s) u) :
    u.fn = "encode" ∧ u.label = 22 := by
  cases path with
  | succ go tail =>
    cases tail
    rw [Thread.step_inside (F := ir Img.place_encode) encodeFn (by change 1 < 4; decide)] at go
    split at go <;> cases go
    exact ⟨rfl,rfl⟩

private theorem bosEnd {l : Launch} {v m s} (cert : Code ["encode"]) (hs : ChatStack s)
    (zero : word v 5 = 0) (wr : Writable Img.image.code m (word v 14) 4)
    (hole : (Memory.space m).mappingAt? 0 = none)
    (proc : Llama2c.BuildTokenizer.FaultProcess m l.tid)
    (low : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space m)) :
    ∃ u, Path (block 22 b22 v m s) u ∧ u.label = 22 ∧ NullEnd l u := by
  obtain ⟨u,steps,mem,stack,site⟩ := bosFaultWithStore v m s zero wr
  obtain ⟨fn,label⟩ := bosCursor steps
  have entry : Img.image.entry "encode" = some ⟨Img.Fn.encode.fn, Img.place_encode⟩ := rfl
  obtain ⟨writes,loc⟩ := cert.bodies (by simp : "encode" ∈ ["encode"]) entry
    (show Certificates.ChatCode.ReachExt.chatReach "encode" 22 from True.intro)
    (show (ir Img.place_encode).blocks 22 = some (b22 Img.place_encode) from rfl)
  refine ⟨u,⟨1,steps,?_⟩,label,fn,stack ▸ hs,?_⟩
  · intro j z lt part
    exact sourceAt cert part rfl hs (by change j < 4; omega) writes loc
  · intro k timers task
    rw [mem] at timers
    have space : Memory.space k = Memory.space (memStore m (word v 14) (1#32)) := congrArg (·.getD {}) timers.memory.1
    have first := site k (space ▸ (KeptBytes.store m (word v 14) (1#32)).space ▸ hole)
    exact ⟨bosCertificateWithTimers (word v 14) proc low (u.withStore k) timers first task,
      .inr (.inl first)⟩

/-- The seed loaded '[' (91), so the byte test selects the leading-byte
    branch, block 34. It puts the scratch base in RDX for block 35. -/
private theorem gatherNull {l : Launch} {v m s} (cert : Code ["encode"]) (hs : ChatStack s)
    (al : word v 0 = 91) (zero : word v 12 = 0)
    (hole : (Memory.space m).mappingAt? 0 = none)
    (proc : Llama2c.BuildTokenizer.FaultProcess m l.tid)
    (low : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space m)) :
    ∃ w, Path (block 33 b33 v m s) (block 35 b35 w m s) ∧ NullEnd l (block 35 b35 w m s) := by
  have branch : ∃ x, (block 33 b33 v m s).blockStep Img.image = .next (block 34 b34 x m s) ∧
      RegistersKeptBut [2,19] v x := by
    rw [Thread.blockStep_enter encodeFn,b33_eval]
    change Value.get 64 v[0] = 91 at al
    simp only [cmpSpec_ZF,al,BitVec.reduceSetWidth,BitVec.reduceAnd,BitVec.reduceBEq]
    exact ⟨_,rfl,by program_kept_but⟩
  obtain ⟨x,first,kept⟩ := branch
  have gather : ∃ w, (block 34 b34 x m s).blockStep Img.image = .next (block 35 b35 w m s) ∧
      word w 2 = word x 12 := by
    rw [Thread.blockStep_enter encodeFn,b34_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,rfl⟩
  obtain ⟨w,second,dx⟩ := gather
  have null : word w 2 = 0 :=
    dx.trans ((congrArg (Value.get 64) (kept.get 12 (by decide) (by decide))).trans zero)
  refine ⟨w,appendPath (blockPath cert hs rfl first) (blockPath cert hs rfl second),rfl,hs,?_⟩
  intro k timers task
  have space : Memory.space k = Memory.space m := congrArg (·.getD {}) timers.memory.1
  have site := scratchFault w k s null (space ▸ hole)
  exact ⟨scratchCertificateWithTimers proc low (block 35 b35 w k s) timers site task,.inr (.inr site)⟩

private theorem liveBody {ec entry J ptr v k bs src i s}
    (hs : ChatStack s) (input : InputPath) (merge : MergePath)
    (body : SelectedEncode.Body ec entry J ptr v k bs src)
    (str : CString k (word v 3) (91 :: bs)) (al : word v 0 = 91)
    (array : Stored k (word v 5) (word v 14) [1,i]) (seq : Sequence [1,i]) :
    ∃ z m, Path (block 33 b33 v k s) (block 21 b21 z m s) ∧ ReleaseData ec entry J ptr z m := by
  let g := activationLayout v k src
  have start : InputState g v k (91 :: bs) [1,i] := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,body.direction⟩,
    .refl _ _,str,body.text,by rw [al]; rfl,array,seq,by
      have bound := body.length
      change 2 + (91 :: bs).length ≤ 1152
      omega⟩
  obtain ⟨x,n,ids,read,done_⟩ := input s hs body.input start
  have broad := body.merge.scan.extend (KeptBytes.refl g.seed g.mergeWrites) done_.frame g.inputWritesWithin
  have forMerge : MergeState g ids x n := ⟨done_.regs,broad,done_.stored,done_.valid,by simpa using done_.cap⟩
  obtain ⟨z,m,out,path,fin⟩ := merge s hs body.merge forMerge body.eos
  exact ⟨z,m,appendPath read path,g,out,body.release z m out fin,fin.stored,fin.valid,fin.cap⟩

end ScratchReturnRoute

open ScratchReturnRoute

/-- Join scratch RET, BOS and scratch faults, seed, input and merge at the selected free. -/
theorem scratchReturnRoute (code : Code ["encode"]) (seed : SeedPath)
    (input : InputPath) (merge : MergePath) : ScratchRoute := by
  intro l ds H t J o _ after
  obtain ⟨_,returned⟩ := after
  let c : Call := ⟨o.values,o.store⟩
  have hs := visitStack t
  obtain ⟨v,step,ptr,held⟩ := scratchResult c t.stack returned.bos
  have head := blockPath code hs rfl step
  have ready := returned.seed v ptr held
  by_cases zero : word v 5 = 0
  · obtain ⟨wr,room,_⟩ := ready.bosNull zero
    obtain ⟨u,path,label,fault⟩ := bosEnd (l := l) code hs zero wr room.hole room.process room.low
    exact .inr ⟨u,appendPath head path,fun eqn =>
      (by decide : 3 ≠ 22) ((congrArg Thread.label eqn).trans label),fault⟩
  · obtain ⟨bs,src,area,_,next⟩ := ready.start zero
    obtain ⟨w,k,i,path,array,seq,str,al,saved,sp,df,bytes⟩ := seed t.stack hs area
    obtain ⟨null,live⟩ := next w k saved sp df bytes
    have first := appendPath head path
    by_cases miss : word w 12 = 0
    · have room := null miss
      obtain ⟨y,last,fault⟩ := gatherNull (l := l) code hs al miss room.hole room.process room.low
      exact .inr ⟨_,appendPath first last,fun eqn =>
        (by decide : 3 ≠ 35) (congrArg Thread.label eqn),fault⟩
    · rw [←saved.2.1,←saved.2.2.2.2.1] at array
      obtain ⟨z,m,last,release⟩ := liveBody hs input merge (live miss) str al array seq
      exact .inl ⟨z,m,appendPath first last,release⟩

end ProvableZdr.Llama2c.Parts.Encode
