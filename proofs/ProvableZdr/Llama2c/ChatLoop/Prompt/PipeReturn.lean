import ProvableZdr.Llama2c.ChatLoop.Prompt.FailedString
import ProvableZdr.Llama2c.ChatLoop.Prompt.LineRun
import ProvableZdr.Llama2c.Musl.Stdio.BufferedFrame
import ProvableZdr.Llama2c.Musl.Stdio.ReadBuffered

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open Musl.Stdio Composition

/-- Prompt bytes and stdin state at the actual return from fgets. The
    source position follows the bytes consumed on this run. A failed
    first system read can leave the system line for the next user read. -/
inductive PipeReadResult (l : Launch) (before after : KernelState)
    (p result : Ptr) (remaining : List UInt8) : ChatInputPhase → Prop where
  | line {body phase} (entry : PipeInputWindow l before remaining)
      (split : remaining = (body ++ [10]) ++ phase.remaining l)
      (line : Prompt.Line after.external p body) (returned : result = p)
      (next : ChatInputAt l after phase) : PipeReadResult l before after p result remaining phase
  | failed {consumed} (entry : PipeInputWindow l before remaining)
      (suffix : ∃ lost, remaining = lost ++ (ChatInputPhase.readFailed consumed).remaining l)
      (returned : result = 0) (next : ChatInputAt l after (.readFailed consumed)) :
      PipeReadResult l before after p result remaining (.readFailed consumed)

/-- Record bytes already consumed by this visit when a later refill
    fails. The returned window starts after those bytes even on a repeated
    failure partway through the same original input line. -/
theorem PipeReadResult.nullAfterPrefix {l before after p result phase} {lost suffix : List UInt8}
    (entry : ChatInputAt l before phase) (split : phase.remaining l = lost ++ suffix)
    (next : PipeInputWindow l after suffix) (null : result = 0) :
    ∃ consumed, PipeReadResult l before after p result (phase.remaining l) (.readFailed consumed) := by
  have same : ∃ n, (ChatInputPhase.readFailed n).remaining l = phase.remaining l := by
    cases phase with
    | system => exact ⟨0,rfl⟩
    | user =>
      refine ⟨(l.sys ++ [10]).length,?_⟩
      simp [ChatInputPhase.remaining,Spec.Llama2c.stdin,List.append_assoc]
    | endOfInput => exact ⟨_,List.drop_length⟩
    | readFailed n => exact ⟨n,rfl⟩
  obtain ⟨n,eq⟩ := same
  have rest := congrArg (List.drop lost.length) (eq.trans split)
  change ((Spec.Llama2c.stdin l.sys l.user).drop n).drop lost.length = _ at rest
  simp only [List.drop_drop,List.drop_left] at rest
  change (ChatInputPhase.readFailed _).remaining l = suffix at rest
  exact ⟨_,.failed entry ⟨lost,rest.symm ▸ split⟩ null (by simpa only [ChatInputAt,rest] using next)⟩

/-- A NULL before any byte was copied preserves the full entry suffix. -/
theorem PipeReadResult.nullAtVisit {l before after p result phase}
    (entry : ChatInputAt l before phase) (next : ChatInputAt l after phase)
    (null : result = 0) :
    ∃ consumed, PipeReadResult l before after p result (phase.remaining l) (.readFailed consumed) :=
  nullAfterPrefix (lost := []) entry rfl next null

/-- All three null-return paths bypass both strlen and the caller's LF
    overwrite. Use bytes from the actual returned store, which can include
    a partial copy. The same reasoning applies on a later failure. -/
theorem failedToCaller (site : Site) (v : Regs) (s : KernelState)
    (st : List (Frame KernelData)) (p : Ptr) {l consumed}
    (ret : word v 0 = 0) (input : ChatInputAt l s (.readFailed consumed))
    (read : Readable s.external p 512) (terminated : Prompt.Sentinel s.external p) :
    ∃ w, ∃ bytes : List UInt8, StepsLe Img.image 2 (LineCall.result site v s.external st)
      (Strip.block site .next w s.external st) ∧ Keep v w ∧ w[22] = v[22] ∧
      bytes.length < 512 ∧ CString s.external p bytes ∧ ChatInputAt l s (.readFailed consumed) := by
  obtain ⟨w, go, keep, flags⟩ := LineCall.eof site v s.external st ret
  obtain ⟨bytes, fit, str⟩ := terminated.string read
  exact ⟨w, bytes, go, keep, flags, fit, str, input⟩

/-- The strlen/LF path writes to the stack and destination. A NULL
    return skips both writes and preserves every callee-saved register. -/
inductive TrimReturn (site : Site) (v w : Regs) (m n : KernelData) (p : Ptr) (bytes : List UInt8) : Prop where
  | line (regs : LineCall.ResultRegs site v w p)
      (writes : KeptBytes m n [(word v 4-8,8),(p+BitVec.ofNat 64 bytes.length,1)]) :
      TrimReturn site v w m n p bytes
  | failed (regs : Keep v w) (store : n = m) : TrimReturn site v w m n p bytes

/-- The read_stdin continuation for either fgets result at each of the
    three call sites, preserving the actual remaining input through LF removal. -/
theorem PipeReadResult.toCaller {l before after p remaining phase} (site : Site) (v : Regs)
    (st : List (Frame KernelData)) (out : PipeReadResult l before after p (word v 0) remaining phase)
    (nonzero : p ≠ 0) (ptr : LineCall.pointer site v after.external = p)
    (slot : Musl.Fmt.Region after.external (word v 4-8) 8) (local_ : Readable after.external (word v 4+16) 8)
    (apart : Apart after.external p 512 (word v 4-8) 8)
    (fileApart : ∀ j < 512, ∀ off ∈ ([8,16] : List Nat),
      ∀ w ∈ ([(word v 4-8,8),(p+BitVec.ofNat 64 j,1)] : List Range),
        Apart after.external (stdin+BitVec.ofNat 64 off) 8 w.1 w.2)
    (bufferApart : ∀ j < 512, ∀ i, (field after.external stdin 8 64).toNat+i <
      (field after.external stdin 16 64).toNat →
      ∀ w ∈ ([(word v 4-8,8),(p+BitVec.ofNat 64 j,1)] : List Range),
        Apart after.external (field after.external stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2)
    (read : Readable after.external p 512) (onFailure : word v 0 = 0 → Prompt.Sentinel after.external p) :
    ∃ w n, ∃ bytes : List UInt8, StepsLe Img.image (5*511+31) (LineCall.result site v after.external st)
      (Strip.block site .next w n st) ∧ bytes.length < 512 ∧ CString n p bytes ∧
      (word v 0 ≠ 0 → remaining = (bytes ++ [10]) ++ phase.remaining l) ∧
      word w 4 = word v 4 ∧ w[22] = v[22] ∧ TrimReturn site v w after.external n p bytes ∧ ChatInputAt l {after with external := n} phase := by
  cases out with
  | line _ split line returned next =>
    obtain ⟨w, steps, text, rsp, flags, _, regs, frame⟩ :=
      LineCall.successful site v after.external st line (fun h => nonzero (returned.symm.trans h)) ptr slot local_ apart
    have cap := line.ok.1
    refine ⟨w, _, _, steps.mono (by omega), by omega, text, fun _ => split, rsp, flags, .line regs frame, ?_⟩
    apply PipeInputWindow.afterWrites next frame
    · exact frame.load (by decide) (fileApart _ (by omega) 8 (by decide))
    · exact frame.load (by decide) (fileApart _ (by omega) 16 (by decide))
    · exact bufferApart _ (by omega)
  | failed _ _ returned next =>
    obtain ⟨w, steps, keep, flags⟩ := LineCall.eof site v after.external st returned
    obtain ⟨bytes, bound, text⟩ := (onFailure returned).string read
    exact ⟨w, _, bytes, steps.mono (by decide), bound, text, fun nz => False.elim (nz returned), congrArg (Value.get 64) keep.2.1, flags, .failed keep rfl, next⟩

end ProvableZdr.Llama2c.ChatLoop.Guide
