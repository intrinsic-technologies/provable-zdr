import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Path

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

open Llama2c.BuildTokenizer.Encode Llama2c.Main.BuildTokenizerSampler Img.Fn.encode

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace IndexInstallPath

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

private theorem populate (cert : Code ["encode"]) {seed t dst} (r : IndexRoom seed t dst)
    (s : Frames) (hs : ChatStack s) (remaining : Nat) {i m v} (count : i+remaining=32000)
    (pre : Filled seed m t dst i) (reg : IndexRegs v t dst i) :
    ∃ w k, Path (if remaining=0 then block 49 b49 v m s else block 48 b48 v m s)
      (block 49 b49 w k s) ∧ Filled seed k t dst 32000 ∧ IndexRegs w t dst 32000 ∧
      RegistersKeptBut [0,1,2,19] v w := by
  induction remaining generalizing i m v with
  | zero =>
    simp only [Nat.add_zero] at count
    subst i
    exact ⟨v,m,⟨0,.zero _,by intro _ _ lt; omega⟩,pre,reg,fun _ _ => rfl⟩
  | succ n ih =>
    have within : i<32000 := by omega
    obtain ⟨x,step,regs,keep⟩ := indexStep (r.kept pre.frame) reg s within
    obtain ⟨w,k,tail,filled,after,later⟩ := ih (by omega : i+1+n=32000) (pre.succ r within) regs
    have end_ : i+1=32000 ↔ n=0 := by omega
    simp only [end_] at step
    exact ⟨w,k,appendPath (blockPath cert hs rfl step) tail,filled,after,
      fun j hj => (later j hj).trans (keep j hj)⟩

end IndexInstallPath

open IndexInstallPath

/-- Follow the block-48 initialization loop and sort to block 2 with the installed pointer table. -/
theorem indexInstallPath (code : Code ["encode"]) (sort : SortCall) : Install := by
  intro v m t dst E H s hs r reg
  have room := indexRoom r.heap r.code r.records r.owned r.inj
  obtain ⟨x, k, init, filled, regs, kept⟩ := populate code room s hs 32000 (i := 0) (by decide) (Filled.empty m t dst) reg
  have sp : word x 4 = word v 4 := congrArg (Value.get 64) (kept.get 4 (by decide) (by decide))
  have wr : Writable Img.image.code k (word x 4 - 8) 8 := sp ▸ filled.frame.writable r.push
  obtain ⟨w, site, args⟩ := sortCall x k s wr
  let c := indexCall x w k
  have base : (Qsort.header c.toCall).base = dst := args.base.trans regs.di
  obtain ⟨stack, array, strings⟩ := r.stack x k filled kept w args
  have push : KeptBytes k c.mem [(c.rsp, 8)] := by
    change KeptBytes k (sortPush x k) [(word w 4, 8)]
    rw [args.sp]; exact .store ..
  obtain ⟨voc, ids⟩ := sortInput filled r.heap r.code r.inj r.records r.owned push base stack array strings
  have guard : c.ret = 0x404a2a := by
    change memLoad (sortPush x k) (word w 4) 64 = _
    rw [args.sp]; exact memLoad_memStore_kernel Img.image.code k _ (by decide) (by decide) _ wr
  have direction : c.args[22].get 1 = 0 := by
    change w[22].get 1 = 0; rw [args.df, kept.get 22 (by decide) (by decide)]; exact r.df
  have pre : Qsort.publicSpec.pre c w c.mem :=
    ⟨⟨rfl, rfl⟩, args.count.trans regs.count, args.width, args.comparator, stack, voc,
      guard ▸ (by decide : (0x404a2a#64).toNat < Memory.userLimit), direction⟩
  obtain ⟨entry, o, enter, ⟨abi, df, src, result⟩, path⟩ := sort c pre
  have permutation : Sorted o.store (Qsort.header c.toCall).base src := afterSort result rfl ids
  have ptrs : ∀ i < 32000, memLoad o.store (SortTree.cell dst i) 64 = t.ptr m (src i) := by
    intro i hi
    have hi' := result.inside i hi
    have bot : (Qsort.bottom c.toCall).toNat = c.rsp.toNat - 2288 := stack.bot
    have low : 2288 ≤ c.rsp.toNat := stack.low
    have bound := stack.read.1
    have sub : Within (c.rsp, 8) (Qsort.bottom c.toCall, 2296) := by
      change (Qsort.bottom c.toCall).toNat ≤ c.rsp.toNat ∧ c.rsp.toNat + 8 ≤ (Qsort.bottom c.toCall).toNat + 2296; omega
    have loc := (room.loc hi').1
    have inside : Within (SortTree.cell dst (src i), 8) (dst, 512000) := by
      change dst.toNat ≤ (SortTree.cell dst (src i)).toNat ∧ (SortTree.cell dst (src i)).toNat + 8 ≤ dst.toNat + 512000; omega
    have inC : memLoad c.mem (SortTree.cell dst (src i)) 64 = memLoad k (SortTree.cell dst (src i)) 64 := by
      apply push.load_disj (r.inj.of_space filled.frame.space) (Nat.le_trans inside.2 room.index.1)
      intro z hz; obtain rfl := List.mem_singleton.mp hz
      exact ⟨Nat.le_trans sub.2 bound, NumDisjoint.within inside sub array⟩
    have cp : memLoad o.store (SortTree.cell dst i) 64 = memLoad c.mem (SortTree.cell dst (src i)) 64 := by
      have hcp := result.copies.pointer hi
      rwa [base] at hcp
    exact cp.trans (inC.trans (filled.pointer (src i) hi'))
  change Thread.enterFn Img.image "qsort" w c.mem [] = some entry at enter
  let st : Frames := .call "encode" 50 (some ⟨64, 0x404a2a⟩) :: s
  have entered : Thread.enterFn Img.image "qsort" w c.mem st = some (entry.withStack st) := by
    rw [Thread.enterFn_stack (stack := []) st, enter]; rfl
  change _ = Thread.Outcome.ofOption (Thread.enterFn Img.image "qsort" w c.mem st) at site
  rw [entered] at site
  have callStep := blockPath code hs rfl site
  have pc := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64, p⟩ : Value)) guard)
  have ret : Thread.ret Img.image st o = .next (block 50 b50 o.values o.store s) := by
    unfold st; rw [Thread.ret_call, pc, ite_eq_left (by simp [Frame.accepts]), Thread.enter_of_func encodeFn]; rfl
  have callerStack : ChatStack st := by
    obtain ⟨frames, rfl, framesOk⟩ := hs
    refine ⟨_ :: frames, rfl, ?_⟩
    intro fr member
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨_, _, _, rfl, Or.inl (by decide), True.intro⟩
    · exact framesOk fr rest
  have sortPath := path st _ callerStack ret
  have jump : ∃ y, (block 50 b50 o.values o.store s).blockStep Img.image = .next (block 2 b2 y o.store s) ∧
      RegistersKeptBut [] o.values y := by
    rw [Thread.blockStep_enter encodeFn, b50_eval, Thread.transfer_jump_local, Thread.enter_of_func encodeFn]
    exact ⟨_, rfl, by program_kept_but⟩
  obtain ⟨y, back, same⟩ := jump
  have initial : CalleeSavedKept v x := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, savedControls_of_eq ?_ ?_⟩
    all_goals first | exact congrArg (Value.get 64) (kept.get _ (by decide) (by decide))
                    | exact congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32)) (kept.get 39 (by decide) (by decide))
  have passed : CalleeSavedKept x w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, savedControls_of_eq ?_ ?_⟩
    all_goals first | exact congrArg (Value.get 64) (args.kept.get _ (by decide) (by decide))
                    | exact congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32)) (args.kept.get 39 (by decide) (by decide))
  have backSaved : CalleeSavedKept o.values y := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, savedControls_of_eq ?_ ?_⟩
    all_goals first | exact congrArg (Value.get 64) (same.get _ (by decide) (by decide))
                    | exact congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32)) (same.get 39 (by decide) (by decide))
  have restored : word o.values 4 = word v 4 := by
    rw [abi.2.1, show c.rsp = word x 4 - 8 from args.sp, BitVec.sub_add_cancel, sp]
  have frame := (filled.frame.trans push).trans result.frame
  have shape : ([(dst, 512000)] ++ [(c.rsp, 8)]) ++ Qsort.sortWrites c.toCall = indexWritesAll (word v 4) dst := by
    unfold Qsort.sortWrites Qsort.bottom
    rw [base, show c.rsp = word x 4 - 8 from args.sp, sp]; rfl
  exact ⟨y, o.store, src,
    appendPath init (appendPath callStep (appendPath sortPath (blockPath code hs rfl back))),
    base ▸ permutation, ptrs, ((initial.trans passed).trans abi.2.2).trans backSaved,
    (congrArg (Value.get 64) (same.get 4 (by decide) (by decide))).trans restored,
    by rw [same.get 22 (by decide) (by decide), df]; exact direction, shape ▸ frame⟩

end ProvableZdr.Llama2c.Parts.Encode
