import ProvableZdr.Llama2c.ReadCheckpoint.Run
import ProvableZdr.Llama2c.Musl.Stdio.FreadTimer

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.read_checkpoint Musl.Stdio

/-- The four header calls after the magic word, indexed by their two
    blocks, physical return address, destination and item size. -/
inductive HeaderCall (v : Regs) : Nat → Body KernelData → Body KernelData →
    BitVec 64 → BitVec 64 → Nat → Prop where
  | version : HeaderCall v 5 (b5 Img.place_read_checkpoint) (b6 Img.place_read_checkpoint) 0x401fde (word v 4+24) 4
  | config : HeaderCall v 8 (b8 Img.place_read_checkpoint) (b9 Img.place_read_checkpoint) 0x40200a (word v 12) 28
  | classifier : HeaderCall v 10 (b10 Img.place_read_checkpoint) (b11 Img.place_read_checkpoint) 0x40202b (word v 4+19) 1
  | group : HeaderCall v 12 (b12 Img.place_read_checkpoint) (b13 Img.place_read_checkpoint) 0x40204c (word v 4+28) 4

theorem HeaderCall.segment {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {v m i bi bj pc dst n} (site : HeaderCall v i bi bj pc dst n)
    (task : CallsTaskEntry m tid) (wr : Writable Img.image.code m (word v 4 - 8) 8)
    (ready : ∀ args, FreadArgs dst (BitVec.ofNat 64 n) v args →
      Fread.Timer.RegularReady ⟨args,memStore m (word v 4 - 8) pc⟩)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (next : ∀ args o rs, FreadArgs dst (BitVec.ofNat 64 n) v args →
      Fread.Timer.regularSpec.post ⟨args,memStore m (word v 4 - 8) pc⟩ o rs →
      CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) (block (i+1) bj o.values o.store stack)) :
    CallsSegment L tid obs Q (64 + (144*n+100) + (b+1)) acc (block i bi v m stack) := by
  have enterSite : ∃ args, (block i bi v m stack).blockStep Img.image = .ofOption
      (Thread.enterFn Img.image "fread" args (memStore m (word v 4-8) pc) (frames (i+1) pc stack)) ∧
      FreadArgs dst (BitVec.ofNat 64 n) v args := by
    cases site with
    | version => exact fread5Call v m stack wr
    | config => exact fread8Call v m stack wr
    | classifier => exact fread10Call v m stack wr
    | group => exact fread12Call v m stack wr
  obtain ⟨args,step,shape⟩ := enterSite
  let c : Call := ⟨args,memStore m (word v 4-8) pc⟩
  have cap : (Fread.size c).toNat ≤ n := by
    change (word args 6).toNat ≤ n
    rw [shape.2.1,BitVec.toNat_ofNat]
    exact Nat.mod_le ..
  have ret : c.ret = pc := by
    change memLoad _ (word args 4) 64 = _
    rw [shape.2.2.2.2.1]
    exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ wr
  have here : (ir Img.place_read_checkpoint).blocks i = some bi := by cases site <;> rfl
  have back : (ir Img.place_read_checkpoint).blocks (i+1) = some bj := by cases site <;> rfl
  obtain ⟨u,enter,run⟩ := Fread.Timer.regular_budget n c _ _ cap ⟨⟨rfl,rfl⟩,ready args shape⟩ (frames (i+1) pc stack)
  rw [enter] at step
  have stored := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr enter)
  have task' := taskStore task (word v 4-8) pc
  have seg := Calls.resumeOrStop (Q := Q) (b := b)
    (run K L tid task'.current task'.alone α obs acc) (stored ▸ task') (fun o rs post after_ => by
      have ⟨nom,abi,_,_,_,eq⟩ := post
      refine ⟨_,retTo back (by rw [eq]; exact abi.1.trans (congrArg (fun p => some (⟨64,p⟩ : Value)) ret)),
        next args o rs shape post after_⟩)
    (fun _ _ _ impossible => impossible.elim) (fun _ _ _ impossible => impossible.elim)
  have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
  exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ i _ lookup here) path seg).mono (by
    have length : max 1 ((counts i).length - 0) ≤ 64 := by cases site <;> decide
    change max 1 ((counts i).length - 0) + _ ≤ _
    omega)

end ProvableZdr.Llama2c.ReadCheckpoint
