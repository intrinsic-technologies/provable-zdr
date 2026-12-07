import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Fn.__libc_malloc_impl
import ProvableZdr.Llama2c.Img.Link

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.LibcMallocImpl
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b0 π) := by
  local_instructions Fn.__libc_malloc_impl.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b1 π) := by
  local_instructions Fn.__libc_malloc_impl.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b2 π) := by
  local_instructions Fn.__libc_malloc_impl.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b3 π) := by
  local_instructions Fn.__libc_malloc_impl.b3

private theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b4 π) := by
  local_instructions Fn.__libc_malloc_impl.b4

private theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b5 π) := by
  local_instructions Fn.__libc_malloc_impl.b5

private theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b6 π) := by
  local_instructions Fn.__libc_malloc_impl.b6

private theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b7 π) := by
  local_instructions Fn.__libc_malloc_impl.b7

private theorem b8 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b8 π) := by
  local_instructions Fn.__libc_malloc_impl.b8

private theorem b9 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b9 π) := by
  local_instructions Fn.__libc_malloc_impl.b9

private theorem b10 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b10 π) := by
  local_instructions Fn.__libc_malloc_impl.b10

private theorem b11 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b11 π) := by
  local_instructions Fn.__libc_malloc_impl.b11

private theorem b12 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b12 π) := by
  local_instructions Fn.__libc_malloc_impl.b12

private theorem b13 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b13 π) := by
  local_instructions Fn.__libc_malloc_impl.b13

private theorem b14 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b14 π) := by
  local_instructions Fn.__libc_malloc_impl.b14

private theorem b15 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b15 π) := by
  local_instructions Fn.__libc_malloc_impl.b15

private theorem b16 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b16 π) := by
  local_instructions Fn.__libc_malloc_impl.b16

private theorem b17 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b17 π) := by
  local_instructions Fn.__libc_malloc_impl.b17

private theorem b18 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b18 π) := by
  local_instructions Fn.__libc_malloc_impl.b18

private theorem b19 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b19 π) := by
  local_instructions Fn.__libc_malloc_impl.b19

private theorem b20 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b20 π) := by
  local_instructions Fn.__libc_malloc_impl.b20

private theorem b21 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b21 π) := by
  local_instructions Fn.__libc_malloc_impl.b21

private theorem b22 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b22 π) := by
  local_instructions Fn.__libc_malloc_impl.b22

private theorem b23 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b23 π) := by
  local_instructions Fn.__libc_malloc_impl.b23

private theorem b24 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b24 π) := by
  local_instructions Fn.__libc_malloc_impl.b24

private theorem b25 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b25 π) := by
  local_instructions Fn.__libc_malloc_impl.b25

private theorem b26 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b26 π) := by
  local_instructions Fn.__libc_malloc_impl.b26

private theorem b27 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b27 π) := by
  local_instructions Fn.__libc_malloc_impl.b27

private theorem b28 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b28 π) := by
  local_instructions Fn.__libc_malloc_impl.b28

private theorem b29 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b29 π) := by
  local_instructions Fn.__libc_malloc_impl.b29

private theorem b30 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b30 π) := by
  local_instructions Fn.__libc_malloc_impl.b30

private theorem b31 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b31 π) := by
  local_instructions Fn.__libc_malloc_impl.b31

private theorem b32 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b32 π) := by
  local_instructions Fn.__libc_malloc_impl.b32

private theorem b33 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b33 π) := by
  local_instructions Fn.__libc_malloc_impl.b33

private theorem b34 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b34 π) := by
  local_instructions Fn.__libc_malloc_impl.b34

private theorem b35 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b35 π) := by
  local_instructions Fn.__libc_malloc_impl.b35

private theorem b36 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b36 π) := by
  local_instructions Fn.__libc_malloc_impl.b36

private theorem b37 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b37 π) := by
  local_instructions Fn.__libc_malloc_impl.b37

private theorem b38 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b38 π) := by
  local_instructions Fn.__libc_malloc_impl.b38

private theorem b39 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b39 π) := by
  local_instructions Fn.__libc_malloc_impl.b39

private theorem b40 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b40 π) := by
  local_instructions Fn.__libc_malloc_impl.b40

private theorem b41 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b41 π) := by
  local_instructions Fn.__libc_malloc_impl.b41

private theorem b42 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b42 π) := by
  local_instructions Fn.__libc_malloc_impl.b42

private theorem b43 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b43 π) := by
  local_instructions Fn.__libc_malloc_impl.b43

private theorem b44 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b44 π) := by
  local_instructions Fn.__libc_malloc_impl.b44

private theorem b45 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b45 π) := by
  local_instructions Fn.__libc_malloc_impl.b45

private theorem b46 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b46 π) := by
  local_instructions Fn.__libc_malloc_impl.b46

private theorem b47 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b47 π) := by
  local_instructions Fn.__libc_malloc_impl.b47

private theorem b48 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b48 π) := by
  local_instructions Fn.__libc_malloc_impl.b48

private theorem b49 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b49 π) := by
  local_instructions Fn.__libc_malloc_impl.b49

private theorem b50 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b50 π) := by
  local_instructions Fn.__libc_malloc_impl.b50

private theorem b51 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b51 π) := by
  local_instructions Fn.__libc_malloc_impl.b51

private theorem b52 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b52 π) := by
  local_instructions Fn.__libc_malloc_impl.b52

private theorem b53 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b53 π) := by
  local_instructions Fn.__libc_malloc_impl.b53

private theorem b54 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b54 π) := by
  local_instructions Fn.__libc_malloc_impl.b54

private theorem b55 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b55 π) := by
  local_instructions Fn.__libc_malloc_impl.b55

private theorem b56 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b56 π) := by
  local_instructions Fn.__libc_malloc_impl.b56

private theorem b57 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b57 π) := by
  local_instructions Fn.__libc_malloc_impl.b57

private theorem b58 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b58 π) := by
  local_instructions Fn.__libc_malloc_impl.b58

private theorem b59 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b59 π) := by
  local_instructions Fn.__libc_malloc_impl.b59

private theorem b60 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b60 π) := by
  local_instructions Fn.__libc_malloc_impl.b60

private theorem b61 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b61 π) := by
  local_instructions Fn.__libc_malloc_impl.b61

private theorem b62 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b62 π) := by
  local_instructions Fn.__libc_malloc_impl.b62

private theorem b63 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b63 π) := by
  local_instructions Fn.__libc_malloc_impl.b63

private theorem b64 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b64 π) := by
  local_instructions Fn.__libc_malloc_impl.b64

private theorem b65 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b65 π) := by
  local_instructions Fn.__libc_malloc_impl.b65

private theorem b66 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b66 π) := by
  local_instructions Fn.__libc_malloc_impl.b66

private theorem b67 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b67 π) := by
  local_instructions Fn.__libc_malloc_impl.b67

private theorem b68 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b68 π) := by
  local_instructions Fn.__libc_malloc_impl.b68

private theorem b69 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b69 π) := by
  local_instructions Fn.__libc_malloc_impl.b69

private theorem b70 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b70 π) := by
  local_instructions Fn.__libc_malloc_impl.b70

private theorem b71 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__libc_malloc_impl.b71 π) := by
  local_instructions Fn.__libc_malloc_impl.b71

/-- Every registered block of `__libc_malloc_impl` commutes with an accepted timer expiry. -/
theorem blocks : ∀ b body, (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _)
    (expiryLocal_table_node _ _ _ _ (b1 _ _)
      (expiryLocal_table_node _ _ _ _ (b3 _ _)
        (expiryLocal_table_node _ _ _ _ (b7 _ _)
          (expiryLocal_table_node _ _ _ _ (b15 _ _)
            (expiryLocal_table_node _ _ _ _ (b31 _ _)
              (expiryLocal_table_node _ _ _ _ (b63 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
              (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b47 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
          (expiryLocal_table_node _ _ _ _ (b23 _ _)
            (expiryLocal_table_node _ _ _ _ (b39 _ _)
              (expiryLocal_table_node _ _ _ _ (b71 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
              (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b55 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))
        (expiryLocal_table_node _ _ _ _ (b11 _ _)
          (expiryLocal_table_node _ _ _ _ (b19 _ _)
            (expiryLocal_table_node _ _ _ _ (b35 _ _)
              (expiryLocal_table_node _ _ _ _ (b67 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
              (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b51 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
          (expiryLocal_table_node _ _ _ _ (b27 _ _)
            (expiryLocal_table_node _ _ _ _ (b43 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b59 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))))
      (expiryLocal_table_node _ _ _ _ (b5 _ _)
        (expiryLocal_table_node _ _ _ _ (b9 _ _)
          (expiryLocal_table_node _ _ _ _ (b17 _ _)
            (expiryLocal_table_node _ _ _ _ (b33 _ _)
              (expiryLocal_table_node _ _ _ _ (b65 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
              (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b49 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
          (expiryLocal_table_node _ _ _ _ (b25 _ _)
            (expiryLocal_table_node _ _ _ _ (b41 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b57 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))
        (expiryLocal_table_node _ _ _ _ (b13 _ _)
          (expiryLocal_table_node _ _ _ _ (b21 _ _)
            (expiryLocal_table_node _ _ _ _ (b37 _ _)
              (expiryLocal_table_node _ _ _ _ (b69 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
              (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b53 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
          (expiryLocal_table_node _ _ _ _ (b29 _ _)
            (expiryLocal_table_node _ _ _ _ (b45 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b61 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))))
    (expiryLocal_table_node _ _ _ _ (b2 _ _)
      (expiryLocal_table_node _ _ _ _ (b4 _ _)
        (expiryLocal_table_node _ _ _ _ (b8 _ _)
          (expiryLocal_table_node _ _ _ _ (b16 _ _)
            (expiryLocal_table_node _ _ _ _ (b32 _ _)
              (expiryLocal_table_node _ _ _ _ (b64 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
              (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b48 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
          (expiryLocal_table_node _ _ _ _ (b24 _ _)
            (expiryLocal_table_node _ _ _ _ (b40 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b56 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))
        (expiryLocal_table_node _ _ _ _ (b12 _ _)
          (expiryLocal_table_node _ _ _ _ (b20 _ _)
            (expiryLocal_table_node _ _ _ _ (b36 _ _)
              (expiryLocal_table_node _ _ _ _ (b68 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
              (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b52 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
          (expiryLocal_table_node _ _ _ _ (b28 _ _)
            (expiryLocal_table_node _ _ _ _ (b44 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b60 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))))
      (expiryLocal_table_node _ _ _ _ (b6 _ _)
        (expiryLocal_table_node _ _ _ _ (b10 _ _)
          (expiryLocal_table_node _ _ _ _ (b18 _ _)
            (expiryLocal_table_node _ _ _ _ (b34 _ _)
              (expiryLocal_table_node _ _ _ _ (b66 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
              (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b50 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
          (expiryLocal_table_node _ _ _ _ (b26 _ _)
            (expiryLocal_table_node _ _ _ _ (b42 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b58 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))
        (expiryLocal_table_node _ _ _ _ (b14 _ _)
          (expiryLocal_table_node _ _ _ _ (b22 _ _)
            (expiryLocal_table_node _ _ _ _ (b38 _ _)
              (expiryLocal_table_node _ _ _ _ (b70 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
              (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b54 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
          (expiryLocal_table_node _ _ _ _ (b30 _ _)
            (expiryLocal_table_node _ _ _ _ (b46 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
            (expiryLocal_table_node _ _ _ _ (b62 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.LibcMallocImpl
