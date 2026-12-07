import ProvableZdr.Llama2c.ReadCheckpoint.Run
import ProvableZdr.Llama2c.Musl.Stdio.FreadTimer

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.read_checkpoint Musl.Stdio

/-- On a successful fopen return, blocks 1 and 2 enter the four-byte
    magic read. Resume block 3 with the actual timer-aware post and replies. -/
theorem checkpointFirstFread {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {v m} (nz : word v 0 ≠ 0) (task : CallsTaskEntry m tid)
    (write : Writable Img.image.code m (word v 4 - 8) 8)
    (ready : ∀ w args, RegistersKeptBut [19] v w → Fread1Args w args →
      Fread.Timer.RegularReady ⟨args,memStore m (word w 4 - 8) (0x401faf : BitVec 64)⟩)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (next : ∀ w args o rs, RegistersKeptBut [19] v w → Fread1Args w args →
      Fread.Timer.regularSpec.post ⟨args,memStore m (word w 4 - 8) (0x401faf : BitVec 64)⟩ o rs →
      CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) (block 3 (b3 Img.place_read_checkpoint) o.values o.store stack)) :
    CallsSegment L tid obs Q (64 + 64 + (144*4+100) + (b+1)) acc
      (block 1 (b1 Img.place_read_checkpoint) v m stack) := by
  obtain ⟨w,test,kept⟩ := fopenOk v m stack nz
  have sp := congrArg (Value.get 64) (kept.get 4 (by decide) (by decide))
  have wr : Writable Img.image.code m (word w 4 - 8) 8 := by simpa only [word,sp] using write
  obtain ⟨args,call,shape⟩ := fread1Call w m stack wr
  let c : Call := ⟨args,memStore m (word w 4 - 8) (0x401faf : BitVec 64)⟩
  have cap : (Fread.size c).toNat ≤ 4 := by change (word args 6).toNat ≤ 4; rw [shape.2.1]; decide
  obtain ⟨u,enter,run⟩ := Fread.Timer.regular_budget 4 c _ _ cap ⟨⟨rfl,rfl⟩,ready w args kept shape⟩ (frames 3 0x401faf stack)
  have stored := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr enter)
  have task' := taskStore task (word w 4 - 8) (0x401faf : BitVec 64)
  have pc : c.ret = 0x401faf := by
    change memLoad _ (word args 4) 64 = _
    rw [shape.2.2.2.2.2.1]
    exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ wr
  have segment := Calls.resumeOrStop (Q := Q) (b := b)
    (run K L tid task'.current task'.alone α obs acc) (stored ▸ task') (fun o rs post after_ => by
      have ⟨nom,abi,_,_,_,eq⟩ := post
      have tag := abi.1.trans (congrArg (fun p => some (⟨64,p⟩ : Value)) pc)
      refine ⟨_,retTo (i := 3) (by rfl) (by rw [eq]; exact tag),next w args o rs kept shape post after_⟩)
    (fun _ _ _ impossible => impossible.elim) (fun _ _ _ impossible => impossible.elim)
  rw [enter] at call
  have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup call
  have second := CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 2 _ lookup rfl) path segment
  have first := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup test
  exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 1 _ lookup rfl) first second).mono (by
    change max 1 ((counts 1).length - 0) + (max 1 ((counts 2).length - 0) + _) ≤ _
    have h₁ : max 1 ((counts 1).length - 0) ≤ 64 := by decide
    have h₂ : max 1 ((counts 2).length - 0) ≤ 64 := by decide
    omega)

end ProvableZdr.Llama2c.ReadCheckpoint
