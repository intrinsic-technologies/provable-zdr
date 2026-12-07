import ProvableZdr.Llama2c.ReadCheckpoint.Plan

/-! The control composition of `read_checkpoint` over the plan's obligations. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.read_checkpoint
set_option maxRecDepth 18000

theorem enter (c : Call) (s : List (Frame KernelData)) :
    Thread.enterFn Img.image "read_checkpoint" c.args c.mem s =
      some (block 0 (b0 Img.place_read_checkpoint) c.args c.mem s) := by
  rw [Thread.enterFn_of_func lookup,Thread.enter_of_func lookup]
  rfl

theorem taskStore {m : KernelData} {tid : Tid} (e : CallsTaskEntry m tid) (p : BitVec 64) {n : Nat} (x : BitVec n) :
    CallsTaskEntry (memStore m p x) tid := by
  obtain ⟨_,h⟩ := memStore_kernel_eq m p x
  rw [h]; exact e.of_tasks rfl rfl

private theorem history {α : Type} (obs : KernelState → Decision → List α) (acc : List α) (r s : Replies) :
    (acc ++ callsObserved obs r) ++ callsObserved obs s = acc ++ callsObserved obs (r++s) := by
  simp [callsObserved,List.flatMap_append]

/-! Budgets, from the callee budgets at a common limit. -/
section Budget
variable (S : Callees) (L : Nat)

noncomputable def nb (f : Sym) (T : CallsSpec true) : Nat := callsBudget Img.image f T L

noncomputable def BExit : Nat := 64 + (nb L "exit" S.exit + (0+1))
noncomputable def BMsg (f : Sym) (T : CallsSpec true) : Nat := 64 + (nb L f T + (BExit S L + 1))
noncomputable def B21 : Nat := 64 + (nb L "memory_map_weights" S.weights + (64+1))
noncomputable def B20 : Nat := 64 + (B21 S L + BMsg S L "fwrite" S.fwrite)
noncomputable def B19 : Nat := 64 + (nb L "__mmap" S.mmap + (B20 S L + 1))
noncomputable def B18 : Nat := 64 + (B19 S L + BMsg S L "fwrite" S.fwrite)
noncomputable def B17 : Nat := 64 + (nb L "open" S.open + (B18 S L + 1))
noncomputable def B16 : Nat := 64 + (nb L "fclose" S.fclose + (B17 S L + 1))
noncomputable def B15 : Nat := 64 + (nb L "ftell" S.ftell + (B16 S L + 1))
noncomputable def B14 : Nat := 64 + (nb L "fseek" S.fseek + (B15 S L + 1))
noncomputable def B13 : Nat := 64 + (B14 S L + BExit S L)
noncomputable def B12 : Nat := 64 + (nb L "fread" S.fread + (B13 S L + 1))
noncomputable def B11 : Nat := 64 + (B12 S L + BExit S L)
noncomputable def B10 : Nat := 64 + (nb L "fread" S.fread + (B11 S L + 1))
noncomputable def B9 : Nat := 64 + (B10 S L + BExit S L)
noncomputable def B8 : Nat := 64 + (nb L "fread" S.fread + (B9 S L + 1))
noncomputable def B6 : Nat := 64 + ((64 + B8 S L) + BExit S L)
noncomputable def B5 : Nat := 64 + (nb L "fread" S.fread + (B6 S L + 1))
noncomputable def B3 : Nat := 64 + ((64 + B5 S L) + BExit S L)
noncomputable def B2 : Nat := 64 + (nb L "fread" S.fread + (B3 S L + 1))
noncomputable def B1 : Nat := 64 + (B2 S L + BMsg S L "fprintf" S.fprintf)
noncomputable def B0 : Nat := 64 + (nb L "fopen" S.fopen + (B1 S L + 1))

end Budget

section Run
variable {S : Callees} {a : Plan S} {L : Nat} {K : Knows} {Lf : Lifting Img.image K} {tid : Tid} {α : Type}
  {obs : KernelState → Decision → List α} {acc0 : List α} {s : List (Frame KernelData)}

local notation "Ends" => CallsEnd (K := K) Img.image (spec S) a s tid obs acc0

/-- A pure block step into another block. -/
theorem pure {i j : Nat} {body bj : Body KernelData} {v w : Regs} {m m' : KernelData} {acc : List α} {b : Nat}
    (len : max 1 ((counts i).length - 0) ≤ 64) (hi : (ir Img.place_read_checkpoint).blocks i = some body)
    (step : (block i body v m s).blockStep Img.image = .next (block j bj w m' s))
    (next : CallsSegment Lf tid obs Ends b acc (block j bj w m' s)) :
    CallsSegment Lf tid obs Ends (64 + b) acc (block i body v m s) := by
  have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
  exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ i _ lookup hi) path next).mono (by
    change max 1 ((counts i).length - 0) + b ≤ 64 + b; omega)

/-- One call site: enter the callee within its contract, and continue at the return point. -/
theorem site {T : CallsSpec true} {f : Sym} (hf : SatisfiesCalls Img.image f T) (hlim : a.limit ≤ L)
    {i j : Nat} {body bj : Body KernelData} {v w : Regs} {m m' : KernelData} {pc : BitVec 64} {P : State}
    {rs0 : Replies} {b : Nat}
    (len : max 1 ((counts i).length - 0) ≤ 64) (hi : (ir Img.place_read_checkpoint).blocks i = some body)
    (hb : (ir Img.place_read_checkpoint).blocks j = some bj)
    (step : (block i body v m s).blockStep Img.image = .ofOption (Thread.enterFn Img.image f w m' (frames j pc s)))
    (task : CallsTaskEntry m' tid)
    (call : Calls a T w m' pc P rs0)
    (next : ∀ v m rs, P v m rs → CallsTaskEntry m tid →
      CallsSegment Lf tid obs Ends b (acc0 ++ callsObserved obs rs) (block j bj v m s)) :
    CallsSegment Lf tid obs Ends (64 + (nb L f T + (b+1))) (acc0 ++ callsObserved obs rs0) (block i body v m s) := by
  obtain ⟨x,ok⟩ := call
  obtain ⟨u,entered,run⟩ := Calls.budget hf L x w m' (Nat.le_trans ok.size hlim) ok.pre (frames j pc s)
  rw [entered] at step
  have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
  have store : u.cursor.store = m' := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have seg := Calls.resumeOrStop (b := b)
    (run K Lf tid task.current task.alone α obs (acc0 ++ callsObserved obs rs0)) (store ▸ task)
    (fun o rs post e => by
      obtain ⟨tag,p⟩ := ok.post o rs post
      refine ⟨_,retTo hb tag,?_⟩
      rw [history]; exact next _ _ _ p e)
    (fun u rs st ex => by
      refine .inl (.inr ⟨st,rs0++rs,ok.exit tid u rs ex,?_⟩)
      rw [history])
    (fun u rs cert fl => by
      refine .inr ⟨Calls.imageFaultEvidence ok.faultMap cert,rs0++rs,ok.fault K tid u rs fl,?_⟩
      rw [history])
  exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ i _ lookup hi) path seg).mono (by
    change max 1 ((counts i).length - 0) + _ ≤ _; unfold nb; omega)

/-- A call that never returns here. -/
theorem stop {T : CallsSpec true} {f : Sym} (hf : SatisfiesCalls Img.image f T) (hlim : a.limit ≤ L)
    {i j : Nat} {body : Body KernelData} {v w : Regs} {m m' : KernelData} {pc : BitVec 64} {rs0 : Replies}
    (len : max 1 ((counts i).length - 0) ≤ 64) (hi : (ir Img.place_read_checkpoint).blocks i = some body)
    (step : (block i body v m s).blockStep Img.image = .ofOption (Thread.enterFn Img.image f w m' (frames j pc s)))
    (task : CallsTaskEntry m' tid)
    (call : Stops a T w m' rs0) :
    CallsSegment Lf tid obs Ends (64 + (nb L f T + (0+1))) (acc0 ++ callsObserved obs rs0) (block i body v m s) := by
  obtain ⟨x,ok⟩ := call
  obtain ⟨u,entered,run⟩ := Calls.budget hf L x w m' (Nat.le_trans ok.size hlim) ok.pre (frames j pc s)
  rw [entered] at step
  have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
  have store : u.cursor.store = m' := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have seg := Calls.resumeOrStop (b := 0) (Q := CallsEnd (K := K) Img.image (spec S) a s tid obs acc0)
    (run K Lf tid task.current task.alone α obs (acc0 ++ callsObserved obs rs0)) (store ▸ task)
    (fun o rs post _ => (ok.post o rs post).elim)
    (fun u rs st ex => by
      refine .inl (.inr ⟨st,rs0++rs,ok.exit tid u rs ex,?_⟩)
      rw [history])
    (fun u rs cert fl => by
      refine .inr ⟨Calls.imageFaultEvidence ok.faultMap cert,rs0++rs,ok.fault K tid u rs fl,?_⟩
      rw [history])
  exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ i _ lookup hi) path seg).mono (by
    change max 1 ((counts i).length - 0) + _ ≤ _; unfold nb; omega)

end Run
end ProvableZdr.Llama2c.ReadCheckpoint
