import ProvableZdr.Llama2c.Musl.Fmt.Print.DirectWriter
import ProvableZdr.Llama2c.Musl.Fmt.Print.LineWriter
import ProvableZdr.Llama2c.Musl.Fmt.Print.Diagnostic

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio

/-- Branch selected at each __fwritex call according to the live FILE's
remaining capacity and, for a line-buffered stream, the last LF. -/
inductive FileWriter where | fitting | direct | line

def FileWriter.spec : FileWriter → CallsSpec true
  | .fitting => fittingWriterSpec
  | .direct => withDirection Fwritex.directSpec Prod.fst
  | .line => withDirection Fwritex.lineSpec Prod.fst

def fileWriterSpec : CallsSpec true where
  Ctx := (k : FileWriter) × k.spec.Ctx
  size a := a.1.spec.size a.2
  pre a := a.1.spec.pre a.2
  post a := a.1.spec.post a.2
  exit a := a.1.spec.exit a.2
  fault K a := a.1.spec.fault K a.2

def FileWriter.caller : (k : FileWriter) → k.spec.Ctx → Call
  | .fitting,c => c
  | .direct,a => a.1
  | .line,a => a.1

theorem fileWriterReturned {k : FileWriter} {a : k.spec.Ctx} {o rs} (h : k.spec.post a o rs) :
    (k.caller a).Returns o ∧ o.values[22]=(k.caller a).args[22] := by
  cases k with
  | fitting => exact ⟨h.1.abi,h.2.1⟩
  | direct => exact ⟨h.1.1,h.2⟩
  | line => exact ⟨h.1.1,h.2⟩

theorem fileWriterContract : SatisfiesCalls image "__fwritex" fileWriterSpec := by
  intro limit
  refine ⟨10*limit+180,?_⟩
  intro ⟨kind,ctx⟩ v m sz pre stack
  have take {k : FileWriter} (a : k.spec.Ctx) {budget} (body : CallsBudgetAt image "__fwritex" k.spec limit budget)
      (fits : budget≤10*limit+180) (size : k.spec.size a≤limit) (hp : k.spec.pre a v m) :
      ∃ t, Thread.enterFn image "__fwritex" v m stack=some t ∧
      ∀ K (L : Lifting image K) tid, m.current=some tid → TaskAlone m tid → ∀ (α : Type) obs acc,
        CallsSegment L tid (obs : KernelState → Decision → List α)
          (CallsEnd (K:=K) image fileWriterSpec ⟨k,a⟩ stack tid obs acc) (10*limit+180) acc t := by
    obtain ⟨t,ent,run⟩ := body a v m size hp stack
    cases k <;> exact ⟨t,ent,fun K L tid cur alone α obs acc => (run K L tid cur alone α obs acc).mono fits⟩
  cases kind with
  | fitting => exact take (k:=.fitting) ctx (fittingWriterBudget limit) (by omega) sz pre
  | direct => exact take (k:=.direct) ctx (directedDirectBudget limit) (by omega) sz pre
  | line => exact take (k:=.line) ctx (directedLineBudget limit) (Nat.le_refl _) sz pre

theorem fileCore (aligned : AlignedRead) (session : Session) (t : PrintTemplate) :
    SatisfiesCalls image "printf_core" (emitSpec (fileSink session) fileWriterSpec t) :=
  emitContract aligned (fileSink session) t fileWriterContract

theorem fileBuffered (aligned : AlignedRead) (session : Session) (t : PrintTemplate) (fprintf first : Bool) :
    SatisfiesCalls image (Stdio.Print.name fprintf)
      (Stdio.Print.wrap fprintf (Vfprintf.bufferedSpec (dry:=drySpec t) (fun _ => 1244)
        (emitSpec (fileSink session) fileWriterSpec t) first)) :=
  fixedBuffered aligned _ t fileWriterContract fprintf first

theorem fileDiagnostic (aligned : AlignedRead) (session : Session) (t : PrintTemplate) :
    SatisfiesCalls image "fprintf"
      (Stdio.Print.wrap true (Vfprintf.tempSpec (dry:=drySpec t) (fun _ => 1244)
        (emitSpec (fileSink session) fileWriterSpec t))) :=
  fixedDiagnostic aligned _ t fileWriterContract

end ProvableZdr.Llama2c.Musl.Fmt.Print
