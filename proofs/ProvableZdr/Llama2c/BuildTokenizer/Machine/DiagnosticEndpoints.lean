import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticMemory
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ShortReplyMemory
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenReplyMemory

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio PipeWrite Spec Composition Composition.CallLegs Llama2c.Main.Exit

/-- The fatal arm supplies the indexed tokenizer row without requiring a
normal RET. Every suffix also carries the frozen safety and exit events. -/
def DiagnosticFinish (l : Launch) (ds : List Decision) (entry now : KernelState) : Prop :=
  IndexedToCut l .tokenizerBack (Back Concrete.carry l .tokenizer entry) ds now (165+armedCount now.external) ∧
  ∀ tail, let tr := Ladder.trace P now tail
    Llama2c.Safe l.initial tr.state l.tid l.ports ∧ (tr.events=[] ∨ Llama2c.ExitPrefixAmong l.initial l.tid tr.events)

private theorem printed {l : Launch} {ds entry d fp v m x above} (outer : Build.Frames)
    (post : DiagnosticReturn l d fp v m above) (kernel : DiagnosticKernel l m)
    {before : KernelState} (quiet : ReachableTimersQuiet {before with external:=m} l.tid)
    (at_ : Concrete.atPrefix l ds=x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (Build.block d.label d.body v m outer))
    (safe : Llama2c.Safe l.initial x.machine l.tid l.ports) (only : OnlyTask x.machine l.tid) :
    DiagnosticFinish l ds entry x.machine := by
  obtain ⟨task,hit,user⟩ := run.user
  have store : m=x.machine.external := ((ag.tasks l.tid _ run.position).user hit user).2.2.2.2.2
  subst m
  obtain ⟨game,sites,clean⟩ := diagnosticRowFinish (entry:=entry) outer post at_ ag run kernel
    (show ReachableTimersQuiet x.machine l.tid from quiet) safe only
  exact ⟨⟨game,fun suffix ex => .inl (sites suffix ex)⟩,clean⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
