import ProvableZdr.Llama2c.Basic.Direction

namespace ProvableZdr.Llama2c.Basic.Direction
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

private def EntryPasses (e : Entry KernelData) : Prop :=
  ∀ b body, e.func.blocks b=some body → Body.passes (2^22) body=true

private theorem table {e : Entry KernelData} (t : Table (Body KernelData))
    (eq : ∀ b, e.func.blocks b=t.get? b) (checked : t.all (Body.passes (2^22))=true) : EntryPasses e := by
  intro b body hb
  rw [eq] at hb
  exact Table.all_get? checked hb

private theorem cons {e : Entry KernelData} {es : List (Entry KernelData)} (first : EntryPasses e)
    (rest : ∀ a ∈ es, EntryPasses a) : ∀ a ∈ e::es, EntryPasses a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact first
  · exact rest _ ha

/-- Select the generated block table for a literal frozen image entry. -/
elab "zdr_check_direction_entry" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainTarget
  let entry := goal.getAppArgs.back!
  let args := entry.getAppArgs
  let fn := args[args.size-2]!.constName!
  let body := Lean.mkIdent (fn.getPrefix ++ `blockTable)
  let place := Lean.mkIdent args.back!.constName!
  Lean.Elab.Tactic.evalTactic (← `(tactic| exact table ($body $place) (fun _ => rfl) (by decide +kernel)))

/-- The direction flag is passed unchanged on all block edges and returns of
    every one of the 176 frozen functions. -/
theorem frozen : ImagePasses Img.image := by
  have entries : ∀ e ∈ Img.entries, EntryPasses e := by
    unfold Img.entries
    repeat' (apply cons; case first => zdr_check_direction_entry)
    simp
  intro f F b body found block
  obtain ⟨e,he,rfl⟩ := Image.func_eq_some found
  exact entries e (Image.ofList_entry_eq_some he).1 b body block

end ProvableZdr.Llama2c.Basic.Direction
