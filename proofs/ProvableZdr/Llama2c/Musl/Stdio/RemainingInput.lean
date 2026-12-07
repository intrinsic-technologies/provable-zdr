import ProvableZdr.Llama2c.Musl.Stdio.ReadBuffered

namespace ProvableZdr.Llama2c.Musl.Stdio
open LinuxUser LinuxUserProofs Composition

/-- The stdio window at a native return, which supplies only KernelData.
    Both the buffered bytes and the source pipe come from the returned store. -/
def RemainingInput (l : Launch) (m : KernelData) : Prop :=
  StdinWindow l {l.initial with external := m}

theorem RemainingInput.atState {l : Launch} {s : KernelState} :
    RemainingInput l s.external ↔ StdinWindow l s :=
  Iff.rfl

/-- The cut's kernel-side source cursor can be ahead of the FILE cursor.
    It skips both the bytes consumed by chat and those retained in libc. -/
theorem RemainingInput.pipeSuffix {l : Launch} {s : KernelState} (h : RemainingInput l s.external) :
    ∃ consumed ≤ (Spec.Llama2c.stdin l.sys l.user).length,
      Spec.Llama2c.pipeBytes s l.ports.source = (Spec.Llama2c.stdin l.sys l.user).drop consumed := by
  obtain ⟨used,buffered,_,suffix⟩ := (RemainingInput.atState.mp h : StdinWindow l s)
  have queue := congrArg (List.drop buffered.length) suffix
  simp only [List.drop_left,List.drop_drop] at queue
  by_cases fit : used + buffered.length ≤ (Spec.Llama2c.stdin l.sys l.user).length
  · exact ⟨_,fit,by simpa [Nat.add_comm] using queue⟩
  refine ⟨_,Nat.le_refl _,?_⟩
  simpa [List.drop_eq_nil_iff.mpr (by omega : (Spec.Llama2c.stdin l.sys l.user).length ≤
    used + buffered.length), Nat.add_comm] using queue

theorem ChatInputAt.remainingInput {l s phase} (h : ChatInputAt l s phase) : RemainingInput l s.external := by
  apply (RemainingInput.atState (s:=s)).mpr
  cases phase with
  | system => exact ⟨0,by simpa [ChatInputAt,ChatInputPhase.remaining] using h⟩
  | user =>
    refine ⟨(l.sys++[10]).length,?_⟩
    have allBytes : Spec.Llama2c.stdin l.sys l.user = (l.sys++[10]) ++ (l.user++[10]) := by
      simp [Spec.Llama2c.stdin,List.append_assoc]
    rw [allBytes,List.drop_left]
    exact h
  | endOfInput =>
    exact ⟨(Spec.Llama2c.stdin l.sys l.user).length,by simpa [ChatInputAt,ChatInputPhase.remaining] using h⟩
  | readFailed n => exact ⟨n,h⟩

end ProvableZdr.Llama2c.Musl.Stdio
