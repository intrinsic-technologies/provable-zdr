import ProvableZdr.Llama2c.Musl.Fmt.Print.WriteProgram

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

noncomputable def WriteAction.entry : WriteAction → Regs → KernelData → List (Frame KernelData) → Thread KernelData
  | .direct => fun v m stack => Fwritex.block 0 Fn.__fwritex.b0 v m stack
  | .padZero => fun v m stack => padAt 0 Fn.pad_part_0.b0 v m stack

theorem WriteAction.enters (kind : WriteAction) (d : Call) (stack : List (Frame KernelData)) :
    Thread.enterFn image kind.name d.args d.mem stack=some (kind.entry d.args d.mem stack) := by
  cases kind with
  | direct => rw [WriteAction.name,Thread.enterFn_of_func Fwritex.lookup]; rfl
  | padZero => rw [WriteAction.name,Thread.enterFn_of_func lookupPad]; rfl

theorem WriteAction.store (kind : WriteAction) (d : Call) (stack : List (Frame KernelData)) :
    (kind.entry d.args d.mem stack).cursor.store=d.mem := by cases kind <;> rfl

theorem ReachesChild.ofLocal {t : Thread KernelData} {d : Call} {kind : WriteAction} {frame cost}
    (loc : LocalStart t) (path : ∀ u, Thread.enterFn image kind.name d.args d.mem [frame]=some u →
      StepsLe image cost t u) : ReachesChild t d kind frame cost := by
  refine ⟨loc,?_⟩
  intro stack
  refine ⟨_,kind.enters d (frame::stack),?_⟩
  have run := Direction.prefixUnder (path _ (kind.enters d [frame])) stack
  rw [loc.empty,List.nil_append] at run
  cases kind <;> exact run

theorem LocalStart.core {v m b body}
    (placed : (Fn.printf_core.ir place_printf_core).blocks b=some (body place_printf_core)) :
    LocalStart (block b body v m) := ⟨rfl, fun loc => loc "printf_core" _ b _ lookupCore placed⟩

theorem ReachesChild.prefix {t u d kind frame a b} (source : LocalStart t) (path : StepsLe image a t u)
    (rest : ReachesChild u d kind frame b) : ReachesChild t d kind frame (a+b) := by
  refine ⟨source,?_⟩
  intro stack
  obtain ⟨v,ent,tail⟩ := rest.path stack
  have route := Direction.prefixUnder path stack
  rw [source.empty,rest.start.empty,List.nil_append] at route
  exact ⟨v,ent,route.trans tail⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
