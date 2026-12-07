import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Fn.malloc_run_state

namespace ProvableZdr.Llama2c.RunState.Machine
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM
open Mallocng.ScratchDepth.Interior Img.Fn.malloc_run_state

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem body0 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b0 place) := by
  local_instructions Img.Fn.malloc_run_state.b0

private theorem body1 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b1 place) := by
  local_instructions Img.Fn.malloc_run_state.b1

private theorem body2 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b2 place) := by
  local_instructions Img.Fn.malloc_run_state.b2

private theorem body3 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b3 place) := by
  local_instructions Img.Fn.malloc_run_state.b3

private theorem body4 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b4 place) := by
  local_instructions Img.Fn.malloc_run_state.b4

private theorem body5 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b5 place) := by
  local_instructions Img.Fn.malloc_run_state.b5

private theorem body6 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b6 place) := by
  local_instructions Img.Fn.malloc_run_state.b6

private theorem body7 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b7 place) := by
  local_instructions Img.Fn.malloc_run_state.b7

private theorem body8 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b8 place) := by
  local_instructions Img.Fn.malloc_run_state.b8

private theorem body9 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b9 place) := by
  local_instructions Img.Fn.malloc_run_state.b9

private theorem body10 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b10 place) := by
  local_instructions Img.Fn.malloc_run_state.b10

private theorem body11 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b11 place) := by
  local_instructions Img.Fn.malloc_run_state.b11

private theorem body12 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b12 place) := by
  local_instructions Img.Fn.malloc_run_state.b12

private theorem body13 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b13 place) := by
  local_instructions Img.Fn.malloc_run_state.b13

private theorem body14 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b14 place) := by
  local_instructions Img.Fn.malloc_run_state.b14

private theorem body15 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b15 place) := by
  local_instructions Img.Fn.malloc_run_state.b15

private theorem body16 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b16 place) := by
  local_instructions Img.Fn.malloc_run_state.b16

private theorem body17 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b17 place) := by
  local_instructions Img.Fn.malloc_run_state.b17

private theorem body18 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b18 place) := by
  local_instructions Img.Fn.malloc_run_state.b18

private theorem body19 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b19 place) := by
  local_instructions Img.Fn.malloc_run_state.b19

private theorem body20 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b20 place) := by
  local_instructions Img.Fn.malloc_run_state.b20

private theorem body21 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b21 place) := by
  local_instructions Img.Fn.malloc_run_state.b21

private theorem body22 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b22 place) := by
  local_instructions Img.Fn.malloc_run_state.b22

private theorem body23 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b23 place) := by
  local_instructions Img.Fn.malloc_run_state.b23

private theorem body24 (cm : CodeMap) (place : Placement) : ExpiryLocal cm (b24 place) := by
  local_instructions Img.Fn.malloc_run_state.b24

/-- Each instruction of the linked malloc_run_state commutes with an accepted expiry. -/
theorem wrapperLocal (cm : CodeMap) (place : Placement) :
    ∀ label body, (ir place).blocks label = some body → ExpiryLocal cm body :=
  (expiryLocal_table_node _ _ _ _ (body0 cm place) (expiryLocal_table_node _ _ _ _ (body1 cm place)
    (expiryLocal_table_node _ _ _ _ (body3 cm place) (expiryLocal_table_node _ _ _ _ (body7 cm place)
    (expiryLocal_table_node _ _ _ _ (body15 cm place) (expiryLocal_table_nil _) (expiryLocal_table_nil
    _)) (expiryLocal_table_node _ _ _ _ (body23 cm place) (expiryLocal_table_nil _)
    (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (body11 cm place)
    (expiryLocal_table_node _ _ _ _ (body19 cm place) (expiryLocal_table_nil _) (expiryLocal_table_nil
    _)) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (body5 cm place)
    (expiryLocal_table_node _ _ _ _ (body9 cm place) (expiryLocal_table_node _ _ _ _ (body17 cm place)
    (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _))
    (expiryLocal_table_node _ _ _ _ (body13 cm place) (expiryLocal_table_node _ _ _ _ (body21 cm place)
    (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _))))
    (expiryLocal_table_node _ _ _ _ (body2 cm place) (expiryLocal_table_node _ _ _ _ (body4 cm place)
    (expiryLocal_table_node _ _ _ _ (body8 cm place) (expiryLocal_table_node _ _ _ _ (body16 cm place)
    (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (body24 cm
    place) (expiryLocal_table_nil _) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (body12
    cm place) (expiryLocal_table_node _ _ _ _ (body20 cm place) (expiryLocal_table_nil _)
    (expiryLocal_table_nil _)) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (body6 cm
    place) (expiryLocal_table_node _ _ _ _ (body10 cm place) (expiryLocal_table_node _ _ _ _ (body18 cm
    place) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _))
    (expiryLocal_table_node _ _ _ _ (body14 cm place) (expiryLocal_table_node _ _ _ _ (body22 cm place)
    (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)))))

end ProvableZdr.Llama2c.RunState.Machine
