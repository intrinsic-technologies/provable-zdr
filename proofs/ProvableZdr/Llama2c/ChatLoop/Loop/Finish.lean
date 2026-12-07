import ProvableZdr.Llama2c.ChatLoop.Loop.State

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Musl.Stdio Mallocng

/-- The final allocator call may change mappings. Its explicit keep list
    protects the three FILEs, and its kernel frame keeps the launch tty. -/
theorem freeStreams {c : HeapCall} {o H' s} (post : HeapPost c o H' freeScratch none)
    (keep : ∀ p ∈ [stdin,stdout,stderr], (p,Musl.Stdio.fileBytes) ∈ c.keep) :
    outputUsed s o.store = outputUsed s c.call.mem ∧
    (field c.call.mem stdin 8 64 = field c.call.mem stdin 16 64 →
      field o.store stdin 8 64 = field o.store stdin 16 64) := by
  have tty := FileHeap.ttyLookup post.frame s.pty
  have used : written s o.store = written s c.call.mem := by unfold written; rw [tty]
  refine ⟨?_, fun drained => ?_⟩
  · change written s o.store + Musl.Stdio.pending o.store stdout + Musl.Stdio.pending o.store stderr = _
    rw [used,FileHeap.pendingKept post.keep (keep stdout (by simp)),FileHeap.pendingKept post.keep (keep stderr (by simp))]
  · rw [FileHeap.fieldKept post.keep (keep stdin (by simp)) (show 8+64/8≤Musl.Stdio.fileBytes by decide),
      FileHeap.fieldKept post.keep (keep stdin (by simp)) (show 16+64/8≤Musl.Stdio.fileBytes by decide)]
    exact drained

/-- The last iteration hands its live allocation, saved registers and consumed
    input to the actual trailing putchar and tail call to free. Both reply
    histories and the release output budget reach chat's caller. -/
theorem finishGame {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {c : Context} {v m tp keep rule} (A : HeapContracts Img.image rule) (cover : HeapRuleAt (some c.tid) rule) (st : List (Frame KernelData))
    (state : State c 512 v m)
    (staticFiles : ∀ p ∈ [stdin,stdout,stderr], (p,Musl.Stdio.fileBytes) ∈ keep)
    (apart : StackApart m c.files [(Alloc.sp c.caller-8,8)])
    (file : ∀ H phase, MemoryAt c m H phase →
      ∀ p, Newline.Args .trailing v m p → InputWindow c.session H c.files phase p.mem →
      Newline.Layout p c.session c.files ∧ (∀ off ∈ [8,16], Newline.Protected p (stdin+off) 8) ∧
      (∀ off, Epilogue.watched off → Newline.Protected p (Alloc.sp c.caller+BitVec.ofNat 64 off) 8))
    (heap : ∀ H phase, MemoryAt c m H phase → ∀ p o rs a, Newline.Args .trailing v m p → Newline.Result p o rs →
      o.values[22]=v[22] → InputWindow c.session H c.files phase o.store → Epilogue.Tail c.caller a o.values o.store c.tokens →
      HeapPre ⟨a,c.env,H,tp,keep⟩ a.args a.mem freeScratch none)
    (next : ∀ H phase, MemoryAt c m H phase → ∀ p printed io a o rs u,
      Newline.Args .trailing v m p → Newline.Result p printed io → InputWindow c.session H c.files phase printed.store →
      outputUsed c.session printed.store ≤ Spec.Llama2c.outMax →
      Epilogue.Tail c.caller a printed.values printed.store c.tokens → ReturnThread Img.image st o u →
      c.caller.Returns o → (freeSpec rule).post ⟨a,c.env,H,tp,keep⟩ o rs →
      outputUsed c.session o.store ≤ Spec.Llama2c.outMax → field o.store stdin 8 64 = field o.store stdin 16 64 →
      Q ((acc++callsObserved obs io)++callsObserved obs rs) u) :
    CallsSegment L c.tid obs Q (161+(Epilogue.freeBudget rule+9)) acc (Limit.finalLine v m st) := by
  obtain ⟨H,phase,mem⟩ := state.memory
  exact Epilogue.trailing A cover st state.stack state.controls mem.room mem.saves mem.array mem.task mem.quiet mem.input state.spent
    apart (.inr ⟨4608,mem.allocated⟩) (file H phase mem) (heap H phase mem)
    (fun p printed io a o rs u args result input fee tail ret abi post => by
      obtain ⟨H',hp,_,_⟩ := post.2
      obtain ⟨used,drained⟩ := freeStreams (s:=c.session) hp staticFiles
      rw [tail.mem] at used drained
      have cap := Nat.le_trans fee (total (pos:=512) (by decide) state.spent (Nat.le_refl 1))
      exact next H phase mem p printed io a o rs u args result input cap tail ret abi post (used ▸ cap) (drained input.2))

end ProvableZdr.Llama2c.ChatLoop.Loop
