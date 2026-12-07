import ProvableZdr.Llama2c.ChatLoop.Output.FormatterSink
import ProvableZdr.Llama2c.ChatLoop.Output.GuideReturn
import ProvableZdr.Llama2c.Musl.Fmt.Print.StdoutTimers

namespace ProvableZdr.Llama2c.ChatLoop.Output

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Musl.Stdio Musl.Fmt Musl.Fmt.Print

private theorem clearAfterTimers (p : Ptr) {k m} (elapsed : TimersExpired k m) :
    Musl.Fmt.Print.clearFile p m ↔ Musl.Fmt.Print.clearFile p k := by
  induction elapsed with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

/-- The formatter's successful bytes and returned count describe the pipe at
    the actual pre-RET store, even if a timer fired after the last writer. -/
theorem emittedAtReturn {l : Launch} {writer : CallsSpec true} {t a o rs}
    (post : (emitSpecWithTimers l.initial l.tid (formatterSink l) writer t).post a o rs)
    (clear : Musl.Fmt.Print.clearFile a.file o.store) :
    FileFormatResult (formatterSink l) t a.values a.file a.caller o := by
  obtain ⟨k,elapsed,_,_,_,good,_⟩ := post
  obtain ⟨abi,emitted,value⟩ := good ((clearAfterTimers a.file elapsed).mp clear)
  exact ⟨abi,(contentsAfterTimers l a.file elapsed).trans emitted,value⟩

theorem pipeSpentAfterWrites (l : Launch) {m k W} (frame : KeptBytes m k W)
    (away : ∀ p ∈ [stdout,stderr], Musl.Fmt.Print.Away m p Musl.Stdio.fileBytes W) :
    Loop.pipeSpent l k = Loop.pipeSpent l m := by
  obtain ⟨_,eq⟩ := frame.eq
  have sink : k.pipe? l.ports.sink=m.pipe? l.ports.sink := by rw [eq]; rfl
  have same (p : Ptr) (hp : p ∈ [stdout,stderr]) : Musl.Stdio.pending k p = Musl.Stdio.pending m p := by
    have low : p.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by
      rcases List.mem_cons.mp hp with rfl | h
      · decide
      · obtain rfl := List.mem_singleton.mp h; decide
    have cell (off : Nat) (fits : off+8 ≤ Musl.Stdio.fileBytes) : field k p off 64=field m p off 64 := by
      have addr := toNat_add_ofNat low (show off<Musl.Stdio.fileBytes by omega)
      apply frame.load (by rw [addr]; omega)
      intro w hw
      exact ((away p hp w hw).symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm
    unfold Musl.Stdio.pending
    rw [cell 40 (by decide),cell 56 (by decide)]
  change (Spec.Llama2c.pipeBytes {l.initial with external:=k} _).length + Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr =
    (Spec.Llama2c.pipeBytes {l.initial with external:=m} _).length + Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
  simp only [Spec.Llama2c.pipeBytes,sink,same stdout (by decide),same stderr (by decide)]

theorem suppressedAtReturn {l : Launch} {t c o rs}
    (entry : SuppressedEntry t c) (post : SuppressedReturn l.initial l.tid t c o rs) :
    rs=[] ∧ Loop.pipeSpent l o.store=Loop.pipeSpent l c.mem := by
  obtain ⟨m,⟨k,first,last⟩,elapsed⟩ := post.writes
  refine ⟨post.empty,(Guide.spentAfterTimers l elapsed).trans ?_⟩
  have meter {m k W} (layout : MeterLayout m (coreBase c) (word c.args 2)) (frame : KeptBytes m k W)
      (sub : ∀ w ∈ W, w ∈ meterRanges (coreBase c) (word c.args 2)) : Loop.pipeSpent l k=Loop.pipeSpent l m :=
    pipeSpentAfterWrites l frame (fun p hp w hw => layout.away p hp w (sub w hw))
  have initial := meter entry.layout first (by meter_range)
  rcases last with eq | second
  · rwa [eq]
  · exact (meter (entry.layout.move first.space) second (by meter_range)).trans initial

end ProvableZdr.Llama2c.ChatLoop.Output
