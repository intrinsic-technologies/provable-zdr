import ProvableZdr.Llama2c.Main.Exit.OutputEntry
import ProvableZdr.Llama2c.Main.Exit.WriterCallSite
import ProvableZdr.Llama2c.Main.Exit.WriterEntrySites
import ProvableZdr.Llama2c.Main.Exit.WriterProbeSites
import ProvableZdr.Llama2c.Main.Exit.WriterReturnSites

namespace ProvableZdr.Llama2c.Main.Exit.WriterCorridors

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Trace
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

noncomputable abbrev callbackFrames := ExitFile.writeFrames outputFrames
noncomputable def regularFrames (wrapper : Bool) : List (Frame KernelData) :=
  if wrapper then StdoutWrite.frames callbackFrames else callbackFrames

private abbrev cf : List (Option ReturnSite) := [some ("__stdio_exit",7),some ("exit",10)]
private abbrev writer : List (Option ReturnSite) := some ("close_file",4)::cf
private def regular (wrapper : Bool) : List (Option ReturnSite) :=
  if wrapper then some ("__stdout_write",6)::writer else writer

private noncomputable def callSites := CloseSites.sites ++ WriterCallSite.sites
private noncomputable def returnSites := WriterReturnSites.sites ++ CloseSites.sites

theorem callback (first : Bool) : unchecked (accepts callSites) (.atBlock (WriterCase.name first) 0 writer)
    14 false (.atBlock "close_file" 0 cf) = false := by cases first <;> decide +kernel

theorem probe : unchecked (accepts WriterProbeSites.sites) (.atBlock "__stdout_write" 2 writer)
    12 false (.atBlock "__stdout_write" 0 writer) = false := by decide +kernel

theorem probeReturn : unchecked (accepts WriterProbeSites.sites) (.atBlock "__stdio_write" 0 (regular true))
    7 false (.atBlock "__stdout_write" 3 writer) = false := by decide +kernel

theorem write (wrapper : Bool) : unchecked (accepts WriterEntrySites.sites) (.atBlock "__stdio_write" 11 (regular wrapper))
    30 false (.atBlock "__stdio_write" 0 (regular wrapper)) = false := by cases wrapper <;> decide +kernel

theorem writeReturn (wrapper : Bool) : unchecked (accepts returnSites)
    (if wrapper then .atBlock "__stdout_write" 6 writer else .atBlock "close_file" 4 cf)
    40 false (.atBlock "__stdio_write" 12 (regular wrapper)) = false := by cases wrapper <;> decide +kernel

theorem outerReturn : unchecked (accepts WriterProbeSites.sites) (.atBlock "close_file" 4 cf)
    3 false (.atBlock "__stdout_write" 6 writer) = false := by decide +kernel

theorem closeReturn : unchecked (accepts CloseSites.sites) (.atBlock "__stdio_exit" 7 [some ("exit",10)])
    7 false (.atBlock "close_file" 4 cf) = false := by decide +kernel

theorem toWriter {inner outer : Call} {first : Bool} {t u}
    (enter : Thread.enterFn image "close_file" outer.args outer.mem outputFrames = some t)
    (at_ : Thread.enterFn image (WriterCase.name first) inner.args inner.mem callbackFrames = some u)
    (span : StepsLe image 14 t u) : Span 14 t u := by
  obtain ⟨F,found,origin,pt⟩ := originOfFunction enter
  cases Option.some.inj (ExitFile.lookup.symm.trans found)
  obtain ⟨G,lookup,_,dst⟩ := originOfFunction at_
  apply spanOfChecked (certifiedSites callSites) span origin
  rw [pt,dst]
  cases first with
  | false =>
    cases Option.some.inj (WriteRequest.lookup.symm.trans lookup)
    exact callback false
  | true =>
    cases Option.some.inj (StdoutWrite.lookup.symm.trans lookup)
    exact callback true

end ProvableZdr.Llama2c.Main.Exit.WriterCorridors
