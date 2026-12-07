import ProvableZdr.Llama2c.RunState.Machine.MessageCorridors
import ProvableZdr.Llama2c.RunState.Machine.MessageReturn
import ProvableZdr.Llama2c.Main.LegPlans.Sites

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Llama2c.Main Llama2c.Main.Exit Llama2c.Main.Exit.Trace Musl.Stdio

abbrev messageParent := LegPlans.Site.transformer.frames []
abbrev messageFwriteFrames := Diagnostic.frames 23 0x4017af messageParent

/-- Decode, guarded-store and expiry facts for each instruction on the
    fifteen-byte fwrite route from the failed allocation guard. -/
theorem messageEntrySpan {c core writer : Call} {t y}
    (entered : Thread.enterFn image "fwrite" c.args c.mem messageFwriteFrames=some t)
    (pieces : MessageSteps t core writer y messageFwriteFrames) :
    Span 107 t (WriteRequest.block 11 Fn.__stdio_write.b11 y (WriteRequest.prepared writer) (Fwrite.frames messageFwriteFrames)) := by
  obtain ⟨u,v,x,b,start,one,two,test,jump,inside,three⟩ := pieces
  obtain ⟨F,found,orig,src⟩ := originOfFunction entered
  cases Option.some.inj (Fwrite.lookup.symm.trans found)
  obtain ⟨F,found,fromCore,corePt⟩ := originOfFunction start
  cases Option.some.inj (Fwritex.lookup.symm.trans found)
  have first := spanOfChecked (certifiedSites FwriteSites.sites) one orig (by
    rw [src,corePt]; exact MessageCorridors.enter)
  have setup := spanOfChecked (certifiedSites MessageCorridors.setupSites) two fromCore (by
    rw [corePt]; exact MessageCorridors.setup)
  have branch := (FwritexSites.block1.checked Fwritex.lookup (by rfl)).edge Fwritex.lookup (by decide) test
  have tail := (FwritexSites.block10.checked Fwritex.lookup (by rfl)).edge Fwritex.lookup (by decide) jump
  obtain ⟨F,found,fromWriter,writerPt⟩ := originOfFunction inside
  cases Option.some.inj (WriteRequest.lookup.symm.trans found)
  have last := spanOfChecked (certifiedSites WriterEntrySites.sites) three fromWriter (by
    rw [writerPt];exact MessageCorridors.prepare)
  exact ((((first.trans setup).trans branch).trans tail).trans last).mono (by decide +kernel)

/-- The callback's own RET and the enclosing fwrite RET restore the caller
    represented by the same main and malloc_run_state frames. -/
theorem messageReturnSpan {w k v m}
    (steps : StepsLe image 57 (WriteRequest.block 12 Fn.__stdio_write.b12 w k (Fwrite.frames messageFwriteFrames))
      (block 23 (Fn.malloc_run_state.b23 π) v m messageParent)) :
    Span 57 (WriteRequest.block 12 Fn.__stdio_write.b12 w k (Fwrite.frames messageFwriteFrames))
      (block 23 (Fn.malloc_run_state.b23 π) v m messageParent) := by
  have en := Thread.enter_of_blocks WriteRequest.lookup (b:=12) (body:=Fn.__stdio_write.b12 place___stdio_write) rfl w k (Fwrite.frames messageFwriteFrames)
  exact spanOfChecked (certifiedSites MessageCorridors.returnSites) steps (originOfEnter en).1 MessageCorridors.returned

end ProvableZdr.Llama2c.RunState.Machine
