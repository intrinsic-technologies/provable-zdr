import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Path

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

open Llama2c.BuildTokenizer.Encode Llama2c.Main.BuildTokenizerSampler Img.Fn.encode

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace EncodeLookupPath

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

theorem appendPath {a b c} (left : Path a b) (right : Path b c) : Path a c := by
  obtain ⟨n, front, hf⟩ := left
  obtain ⟨m, back, hb⟩ := right
  exact ⟨n+m, front.trans back, fun i u lt segment =>
    appendSources front (fun p h => hf _ _ h p) (fun p h => hb _ _ h p) segment lt⟩

/-- Advancing the cursor discards a prefix of the certified operations. -/
theorem keepsResidual {n} {body : Body KernelData n} (hb : BodyKeeps body)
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

theorem blockPath (cert : Code ["encode"]) {i b v m s u} (hs : ChatStack s)
    (found : (ir Img.place_encode).blocks i = some (b Img.place_encode))
    (step : (block i b v m s).blockStep Img.image = .next u) :
    Path (block i b v m s) u := by
  have entry : Img.image.entry "encode" = some ⟨Img.Fn.encode.fn, Img.place_encode⟩ := rfl
  obtain ⟨writes, loc⟩ := cert.bodies (by simp : "encode" ∈ ["encode"]) entry
    (show Certificates.ChatCode.ReachExt.chatReach "encode" i from True.intro) found
  exact ⟨_, StepsN.of_blockStep (F := ir Img.place_encode) encodeFn step,
    fun _ _ lt part => sourceAt cert part rfl hs lt writes loc⟩

end EncodeLookupPath

end ProvableZdr.Llama2c.Parts.Encode
