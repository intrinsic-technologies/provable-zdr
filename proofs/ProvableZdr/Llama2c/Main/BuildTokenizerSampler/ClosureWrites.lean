import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Interior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Backing
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosurePosition

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng.ScratchDepth.Interior

/-- The write forms in each registered block of the closure preserve the underlying file bytes. -/
def ClosureWrites (C : ClosureCertificate) : Prop :=
  ∀ {f e}, C.Member f → Img.image.entry f = some e →
    ∀ b body, e.func.blocks b = some body → BodyKeeps body

private theorem opsTail {n m} (ops : Ops (OpOn KernelData) n m) {tail : Body KernelData m}
    (all_ : BodyKeeps (ops.append tail)) : BodyKeeps tail := by
  induction ops with
  | nil => exact all_
  | letOp _ _ _ ih => exact ih all_.2

private theorem dropBody {n} (is : InstrsOn KernelData Target Target.sig n)
    (all_ : BodyKeeps is.block) (i : Nat) : BodyKeeps (is.drop i).2.block := by
  induction is generalizing i with
  | last => cases i <;> exact all_
  | cons _ _ _ _ tail ih =>
    cases i with
    | zero => exact all_
    | succ i => exact ih (opsTail _ all_) i

/-- A linked block certificate applies to the remaining operations at any
physical instruction boundary in that function. -/
theorem BodyKeeps.cursorOfBlocks {t base s} (hat : ThreadAt Img.instrs base t s)
    (blocks : ∀ e, Img.image.entry t.fn=some e → ∀ b body, e.func.blocks b=some body → BodyKeeps body) :
    BodyKeeps t.cursor.body := by
  obtain ⟨e,found,⟨whole,block⟩,is,_,pos,bodyEq,_⟩ := hat
  have all_ := blocks e found _ _ block
  rw [←((Img.instrs.fn _ _ found).block _ _ block).block] at all_
  have residual := dropBody _ all_ t.index
  rw [pos] at residual
  exact bodyEq.symm ▸ residual

theorem ClosureWrites.cursor {C : ClosureCertificate} (cert : ClosureWrites C)
    {t base s} (hat : ThreadAt Img.instrs base t s) (member : C.Member t.fn) :
    BodyKeeps t.cursor.body :=
  BodyKeeps.cursorOfBlocks hat (fun _ found => cert member found)

theorem BodyKeeps.next {t u : Thread KernelData} {start}
    (rules : BodyKeeps t.cursor.body) (files : Files start t.cursor.store)
    (go : t.step Img.image = .next u) : Files start u.cursor.store := by
  obtain ⟨F,found⟩ := Thread.step_func go (by simp)
  by_cases inside : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inside] at go
    cases step : t.cursor.advance (dialect Img.image.code) (F.counts t.label)[t.index] with
    | none => simp [step] at go
    | some c =>
      simp only [step,Thread.Outcome.next.injEq] at go
      subst u
      exact (rules.advance step files).2
  · rw [Thread.step_last found inside] at go
    exact rules.finish (transfer_store go) files

theorem BodyKeeps.toKernel {t : Thread KernelData} {start args m r}
    (rules : BodyKeeps t.cursor.body) (files : Files start t.cursor.store)
    (go : t.step Img.image = .kernel args m r) : Files start m := by
  obtain ⟨F,found⟩ := Thread.step_func go (by simp)
  by_cases inside : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inside] at go
    cases step : t.cursor.advance (dialect Img.image.code) (F.counts t.label)[t.index] <;>
      simp [step] at go
  · rw [Thread.step_last found inside] at go
    exact rules.finish (transfer_kernel_store go) files

/-- The file table, its bytes and the writable/file-page separation at the actual
running successor. The physical location selects the registered instruction. -/
theorem ClosureWrites.run {C : ClosureCertificate} (cert : ClosureWrites C)
    {tid outer x y t u} (loc : C.Location tid outer x)
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid t)
    (ag' : Agrees Img.instrs.lifting y) (run' : Running y tid u)
    (step : t.step Img.image = .next u) (apart : Basic.Space.FilesApart x.machine.external) :
    Basic.Space.FilesApart y.machine.external ∧ LinuxUserPrelude.FileSystemUnchanged x.machine y.machine := by
  have r := running_relation ag run
  have ru := running_relation ag' run'
  have body := cert.cursor r.boundary (loc.running run).fn
  have initial : Files x.machine.external t.cursor.store := by
    rw [r.store]
    exact ⟨apart,rfl,fun _ _ _ _ => rfl⟩
  have kept := body.next initial step
  rwa [ru.store] at kept

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
