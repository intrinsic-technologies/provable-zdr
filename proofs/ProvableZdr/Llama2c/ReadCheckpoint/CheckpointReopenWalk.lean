import ProvableZdr.Llama2c.ReadCheckpoint.Run
import ProvableZdr.Llama2c.ReadCheckpoint.Lift
import ProvableZdr.Llama2c.Registry.IO
import ProvableZdr.Llama2c.Musl.Stdio.RegistryBounds

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.read_checkpoint

private noncomputable abbrev rawOpen := relax (Musl.openSpec Img.code)

private theorem openContract : SatisfiesCalls Img.image "open" rawOpen := by
  apply relax_satisfies
  apply Registry.open__satisfies
  exact ⟨14,Musl.Stdio.RegistryProof.syscallRetBound Img.image Img.place___syscall_ret Img.place___errno_location
    (Image.ofList_entry Img.namesNodup (i:=37) rfl) (Image.ofList_entry Img.namesNodup (i:=111) rfl)⟩

private theorem openTag {c : Call} {o rs}
    (post : (Musl.openSpec Img.code).post (c.args,c.mem) o rs) : o.tag=some ⟨64,c.ret⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,rest⟩ := post.1
  rcases rest with ⟨_,_,_,_,_,_,_,_,wrapper⟩ | ⟨_,_,wrapper⟩ <;> exact wrapper.2.2.2.1

theorem TimerReader.checkpointReopen {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (s : List (Frame KernelData))
    {v m} (task : CallsTaskEntry m tid) (wr : Writable Img.code m (word v 4-8) 8)
    (ready : ∀ args, OpenArgs v args → (Musl.openSpec Img.code).pre
      (args,memStore m (word v 4-8) (0x40208f : BitVec 64)) args (memStore m (word v 4-8) (0x40208f : BitVec 64)))
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (next : ∀ args o rs, OpenArgs v args →
      (Musl.openSpec Img.code).post (args,memStore m (word v 4-8) (0x40208f : BitVec 64)) o rs →
      CallsTaskEntry o.store tid → CallsSegment L tid obs Q b (acc ++ callsObserved obs rs)
        (block 18 (b18 Img.place_read_checkpoint) o.values o.store s)) :
    CallsSegment L tid obs Q (64+(callsBudget Img.image "open" rawOpen 0+(b+1))) acc
      (block 17 (b17 Img.place_read_checkpoint) v m s) := by
  obtain ⟨args,call,shape⟩ := openCall v m s wr
  let c : Call := ⟨args,memStore m (word v 4-8) (0x40208f : BitVec 64)⟩
  obtain ⟨u,enter,run⟩ := Calls.budget openContract 0 (c.args,c.mem) _ _ (Nat.le_refl _) (ready args shape)
    (frames 18 0x40208f s)
  rw [enter] at call
  have pc : c.ret=0x40208f := by
    change memLoad _ (word args 4) 64=_
    rw [shape.2.2.2.1]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wr
  have task' := taskStore task (word v 4-8) (0x40208f : BitVec 64)
  have stored := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr enter)
  have tail := Calls.resumeOrStop (S:=rawOpen) (c:=(c.args,c.mem)) (Q:=Q) (b:=b)
    (run K L tid task'.current task'.alone α obs acc) (stored ▸ task') (fun o rs post after_ =>
      ⟨_,retTo (i:=18) (by rfl) ((openTag (c:=c) post).trans (congrArg (fun p => some (⟨64,p⟩ : Value)) pc)),
        next args o rs shape post after_⟩) (fun _ _ _ impossible => impossible.elim) (fun _ _ _ impossible => impossible.elim)
  have path := StepsN.of_blockStep (F:=ir Img.place_read_checkpoint) lookup call
  exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 17 _ lookup rfl) path tail).mono
    (Nat.add_le_add_right (by decide : max 1 ((counts 17).length-0)≤64) _)

end ProvableZdr.Llama2c.ReadCheckpoint
