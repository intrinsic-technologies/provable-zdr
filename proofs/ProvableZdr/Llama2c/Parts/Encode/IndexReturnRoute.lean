import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Stages

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

open Llama2c.BuildTokenizer.Encode Llama2c.Main.BuildTokenizerSampler Img.Fn.encode

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace IndexReturnRoute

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

private theorem returnPath (cert : Code ["encode"]) {c t} (s : Frames) (hs : ChatStack s)
    (r : IndexReturnRoom c t) :
    ∃ x, Path (block 46 b46 c.args c.mem s) (block 48 b48 x (installed c) s) ∧
      IndexRegs x t (word c.args 0) 0 ∧ x[2]=⟨64,word c.args 0⟩ ∧
      RegistersKeptBut [0,2,6,7,19,20,21] c.args x := by
  obtain ⟨y,set,arg,_,held⟩ := indexResult c s r.spill r.size r.slot
  have base : word y 13=word c.args 13 := congrArg (Value.get 64) (held.get 13 (by decide) (by decide))
  have ax : word y 0=word c.args 0 := congrArg (Value.get 64) (held.get 0 (by decide) (by decide))
  have frame := KeptBytes.store c.mem (word c.args 13+16) (word c.args 0)
  have rd := frame.readable r.table
  have val := (frame.load (n:=64) r.table.1 (fun z hz => List.mem_singleton.mp hz ▸ r.apart)).trans r.vocab
  obtain ⟨x,start,reg,dx,kept⟩ := beginIndex (v:=y) (m:=installed c) (dst:=word c.args 0) (t:=t) s (base ▸ rd) (base ▸ val) ax
    (by change Value.get 64 y[7]=_; rw [arg]; rfl) ((congrArg (Value.get 64) (held.get 12 (by decide) (by decide))).trans r.count)
  rw [ax] at dx
  exact ⟨x, appendPath (blockPath cert hs rfl set) (blockPath cert hs rfl start), reg, dx,
    fun j hj => (kept j (by intro e; apply hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at e ⊢; omega)).trans (held j (by intro e; apply hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at e ⊢; omega))⟩

private theorem faultPath (code : Code ["encode"]) {v m u s} (hs : ChatStack s)
    (step : StepsN Img.image 1 (block 48 b48 v m s) u) :
    Path (block 48 b48 v m s) u ∧ u.fn = "encode" ∧ u.label = 48 := by
  have entry : Img.image.entry "encode" = some ⟨Img.Fn.encode.fn, Img.place_encode⟩ := rfl
  obtain ⟨writes, loc⟩ := code.bodies (by simp : "encode" ∈ ["encode"]) entry
    (show Certificates.ChatCode.ReachExt.chatReach "encode" 48 from True.intro)
    (show (ir Img.place_encode).blocks 48 = some (b48 Img.place_encode) from rfl)
  refine ⟨⟨1, step, fun i z lt p => sourceAt code p rfl hs (by change i < max 1 (7-0); omega)
    writes loc⟩, ?_⟩
  cases step with
  | succ edge tail =>
    cases tail
    rw [Thread.step_inside (F := ir Img.place_encode) encodeFn (by change 1 < 7; decide)] at edge
    split at edge
    · cases edge; exact ⟨rfl,rfl⟩
    · contradiction

end IndexReturnRoute

open IndexReturnRoute

/-- Join the index RET to its typed block-2 success or null-store fault. -/
theorem indexReturnRoute (code : Code ["encode"]) (install : Install) : IndexRoute := by
  intro l ds H v J o ctx after
  obtain ⟨_, t, post⟩ := after
  let c : Call := ⟨o.values,o.store⟩
  have stack : ChatStack v.stack := by
    refine ⟨_,rfl,?_⟩
    intro fr h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_,_,_,rfl,Or.inl (by decide),True.intro⟩
  obtain ⟨x, path, regs, dx, held⟩ := returnPath code v.stack stack post.room
  by_cases zero : word c.args 0 = 0
  · obtain ⟨rd,room⟩ := post.failure zero
    have null : word x 2 = 0 := by change x[2].get 64 = _; rw [dx]; exact zero
    have source : Readable (installed c) (word x 6 + (word x 0 <<< 3)) 8 := by
      rw [regs.si,regs.ax]; simpa using rd
    obtain ⟨u,step,store,st,site⟩ := sortedFaultWithStore _ _ v.stack null source
    obtain ⟨last,fn,label⟩ := faultPath code stack step
    refine Or.inr ⟨u,appendPath path last,?_,fn,st ▸ stack,?_⟩
    · intro eqn
      have bad := (congrArg Thread.label eqn).trans label
      exact (by decide : 46 ≠ 48) bad
    · intro k elapsed task
      rw [store] at elapsed
      have space : Memory.space k = Memory.space (installed c) := congrArg (·.getD {}) elapsed.memory.1
      have at_ := site k (space ▸ room.hole)
      exact ⟨sortedCertificateWithTimers room.process room.low (u.withStore k) elapsed at_ task, Or.inl at_⟩
  · obtain ⟨geo,done_⟩ := post.sort x regs held zero
    obtain ⟨w,k,src,p,sorted,cells,saved,sp,df,kept⟩ := install v.stack stack geo regs
    exact Or.inl ⟨w,k,appendPath path p,done_ w k src sorted cells saved sp df kept⟩

end ProvableZdr.Llama2c.Parts.Encode
