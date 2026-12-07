import ProvableZdr.Llama2c.Musl.Fmt.Print.WriteProgram
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfDiagnostic

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio Stdio.Vfprintf

/-- A successful __stdio_write flush preserves the earlier FILE error bit.
Uninstalling the 80-byte buffer also leaves the flags word untouched. -/
theorem clearBeforeFlush {c mid a after_ rs} (sub : FlushAt c mid a.caller)
    (ready : WriteRequest.Ready a) (post : WriteRequest.Post a after_ rs)
    (file : FileAccess mid.store (stream c)) (away : Apart mid.store (coreSlot c) 8 (stream c) fileBytes)
    (tls : ∀ w∈WriteRequest.errnoRanges a.caller, Apart a.caller.mem (stream c) fileBytes w.1 w.2)
    (sent : field after_.store (stream c) 40 64≠0)
    (clear : clearFile (stream c) (unbuffer c after_.store)) : clearFile (stream c) mid.store := by
  have fp : WriteRequest.file a.caller=stream c := sub.file
  obtain ⟨m,view,initial,changed⟩ := post.beforeReset ready (by rw [fp]; exact tls)
  have acc := WriteRequest.fileAccessOfSpace ready.input.access view
  have fOut := WriteRequest.fileAccessOfSpace ready.input.access (post.boundary ready).2.1
  rw [fp] at fOut
  have eq := undoOther fOut 0 32 (by decide) (by decide) (by decide) (by decide) (by decide)
  have raw : field after_.store (stream c) 0 32 &&& 32=0 := by rw [←eq]; simpa [clearFile,field] using clear
  have done_ : after_.store=WriteRequest.completed a.caller m := by
    rcases changed with bad|ok
    · apply False.elim; apply sent; rw [bad,←fp]; exact (WriteRequest.failedReset acc).pos
    · exact ok
  have preserved : field (WriteRequest.completed a.caller m) (WriteRequest.file a.caller) 0 32=
      field m (WriteRequest.file a.caller) 0 32 := by
    unfold WriteRequest.completed
    apply ((KeptBytes.store _ _ _).trans (KeptBytes.store _ _ _)).load (acc.readAt 0 4 (by decide) (by decide)).1
    intro w hw
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact acc.apartAt 0 4 56 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    · exact acc.apartAt 0 4 32 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have init := initial 0 32 (by decide) (by decide)
  have before := sub.field file away 0 32 (by decide) (by decide)
  rw [fp] at preserved init
  rw [done_,preserved,init,before] at raw
  simpa [clearFile,field] using raw

end ProvableZdr.Llama2c.Musl.Fmt.Print
