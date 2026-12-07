import ProvableZdr.Mallocng.ScratchDepth.Interior.ExpiredResidual
import ProvableZdr.Llama2c.Basic.Contracts
import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Fn.memory_map_weights
import ProvableZdr.Llama2c.Img.Link

namespace ProvableZdr.Llama2c.MapWeights.Locality
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b0 π) := by
  local_instructions Fn.memory_map_weights.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b1 π) := by
  local_instructions Fn.memory_map_weights.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b2 π) := by
  local_instructions Fn.memory_map_weights.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b3 π) := by
  local_instructions Fn.memory_map_weights.b3

private theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b4 π) := by
  local_instructions Fn.memory_map_weights.b4

private theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b5 π) := by
  local_instructions Fn.memory_map_weights.b5

private theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b6 π) := by
  local_instructions Fn.memory_map_weights.b6

private theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b7 π) := by
  unfold Fn.memory_map_weights.b7
  repeat' (apply expiryLocal_cons
           · intro args k file timer deadline time
             first
             | check_expiry_op
             | apply exec_local
               · intro s pc
                 apply and_congr
                 · apply and_congr
                   · simp (disch := exact pc) only [LinuxUserProofs.forAllInputs_dataLoadPre] <;> rfl
                   · rfl
                 · rfl
               · intro s
                 rfl)
  trivial

private theorem b8 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b8 π) := by
  local_instructions Fn.memory_map_weights.b8

private theorem b9 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b9 π) := by
  local_instructions Fn.memory_map_weights.b9

private theorem b10 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b10 π) := by
  local_instructions Fn.memory_map_weights.b10

private theorem b11 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b11 π) := by
  local_instructions Fn.memory_map_weights.b11

private theorem b12 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b12 π) := by
  local_instructions Fn.memory_map_weights.b12

private theorem b13 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b13 π) := by
  local_instructions Fn.memory_map_weights.b13

private theorem b14 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b14 π) := by
  local_instructions Fn.memory_map_weights.b14

private theorem b15 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b15 π) := by
  local_instructions Fn.memory_map_weights.b15

private theorem b16 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b16 π) := by
  local_instructions Fn.memory_map_weights.b16

private theorem b17 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b17 π) := by
  local_instructions Fn.memory_map_weights.b17

private theorem b18 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b18 π) := by
  local_instructions Fn.memory_map_weights.b18

private theorem b19 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b19 π) := by
  local_instructions Fn.memory_map_weights.b19

private theorem b20 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b20 π) := by
  local_instructions Fn.memory_map_weights.b20

private theorem b21 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b21 π) := by
  local_instructions Fn.memory_map_weights.b21

private theorem b22 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b22 π) := by
  local_instructions Fn.memory_map_weights.b22

private theorem b23 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b23 π) := by
  local_instructions Fn.memory_map_weights.b23

private theorem b24 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b24 π) := by
  local_instructions Fn.memory_map_weights.b24

private theorem b25 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b25 π) := by
  local_instructions Fn.memory_map_weights.b25

private theorem b26 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b26 π) := by
  local_instructions Fn.memory_map_weights.b26

private theorem b27 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b27 π) := by
  local_instructions Fn.memory_map_weights.b27

private theorem b28 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b28 π) := by
  local_instructions Fn.memory_map_weights.b28

private theorem b29 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b29 π) := by
  local_instructions Fn.memory_map_weights.b29

private theorem b30 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b30 π) := by
  local_instructions Fn.memory_map_weights.b30

private theorem b31 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b31 π) := by
  local_instructions Fn.memory_map_weights.b31

private theorem b32 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b32 π) := by
  local_instructions Fn.memory_map_weights.b32

private theorem b33 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b33 π) := by
  local_instructions Fn.memory_map_weights.b33

private theorem b34 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b34 π) := by
  local_instructions Fn.memory_map_weights.b34

private theorem b35 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b35 π) := by
  local_instructions Fn.memory_map_weights.b35

private theorem b36 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b36 π) := by
  local_instructions Fn.memory_map_weights.b36

private theorem b37 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b37 π) := by
  local_instructions Fn.memory_map_weights.b37

private theorem b38 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b38 π) := by
  local_instructions Fn.memory_map_weights.b38

private theorem b39 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b39 π) := by
  local_instructions Fn.memory_map_weights.b39

private theorem b40 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b40 π) := by
  local_instructions Fn.memory_map_weights.b40

private theorem b41 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memory_map_weights.b41 π) := by
  local_instructions Fn.memory_map_weights.b41

/-- Every registered block of `memory_map_weights` commutes with an accepted timer expiry. -/
theorem blocks : ∀ b body, (Fn.memory_map_weights.ir place_memory_map_weights).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _)
    (expiryLocal_table_node _ _ _ _ (b1 _ _)
      (expiryLocal_table_node _ _ _ _ (b3 _ _)
        (expiryLocal_table_node _ _ _ _ (b7 _ _)
          (expiryLocal_table_node _ _ _ _ (b15 _ _)
            (expiryLocal_table_node _ _ _ _ (b31 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b23 _ _)
            (expiryLocal_table_node _ _ _ _ (b39 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_nil _)))
        (expiryLocal_table_node _ _ _ _ (b11 _ _)
          (expiryLocal_table_node _ _ _ _ (b19 _ _)
            (expiryLocal_table_node _ _ _ _ (b35 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b27 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))
      (expiryLocal_table_node _ _ _ _ (b5 _ _)
        (expiryLocal_table_node _ _ _ _ (b9 _ _)
          (expiryLocal_table_node _ _ _ _ (b17 _ _)
            (expiryLocal_table_node _ _ _ _ (b33 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b25 _ _)
            (expiryLocal_table_node _ _ _ _ (b41 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_nil _)))
        (expiryLocal_table_node _ _ _ _ (b13 _ _)
          (expiryLocal_table_node _ _ _ _ (b21 _ _)
            (expiryLocal_table_node _ _ _ _ (b37 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b29 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))))
    (expiryLocal_table_node _ _ _ _ (b2 _ _)
      (expiryLocal_table_node _ _ _ _ (b4 _ _)
        (expiryLocal_table_node _ _ _ _ (b8 _ _)
          (expiryLocal_table_node _ _ _ _ (b16 _ _)
            (expiryLocal_table_node _ _ _ _ (b32 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b24 _ _)
            (expiryLocal_table_node _ _ _ _ (b40 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_nil _)))
        (expiryLocal_table_node _ _ _ _ (b12 _ _)
          (expiryLocal_table_node _ _ _ _ (b20 _ _)
            (expiryLocal_table_node _ _ _ _ (b36 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b28 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))
      (expiryLocal_table_node _ _ _ _ (b6 _ _)
        (expiryLocal_table_node _ _ _ _ (b10 _ _)
          (expiryLocal_table_node _ _ _ _ (b18 _ _)
            (expiryLocal_table_node _ _ _ _ (b34 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b26 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
        (expiryLocal_table_node _ _ _ _ (b14 _ _)
          (expiryLocal_table_node _ _ _ _ (b22 _ _)
            (expiryLocal_table_node _ _ _ _ (b38 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b30 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))))

/-- Apply the block certificate at the residual instruction cursor of the
    actual physical mapper thread. -/
theorem cursor {root t s} (atCursor : ThreadAt instrs root t s) (fn : t.fn = "memory_map_weights") :
    ExpiryLocal code t.cursor.body := by
  obtain ⟨e,found,⟨body,block⟩,is,_,pos,bodyEq,_⟩ := atCursor
  have linked : image.entry "memory_map_weights" = some ⟨Fn.memory_map_weights.fn,place_memory_map_weights⟩ := rfl
  have eq := found
  rw [fn] at eq
  cases Option.some.inj (eq.symm.trans linked)
  have whole := blocks _ _ block
  rw [← ((instrs.fn t.fn _ found).block _ _ block).block] at whole
  have tail := residual_local whole t.index
  rw [pos] at tail
  exact bodyEq.symm ▸ tail

end ProvableZdr.Llama2c.MapWeights.Locality
