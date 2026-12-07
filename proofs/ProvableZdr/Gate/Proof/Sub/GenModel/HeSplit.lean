import X86.Helpers.Handle_Exception

/-!
# Exception handling, split at its `try`

`heBody` is the body of `Handle_Exception`'s `try` and `heHandler` its handler; `he_eq` restates
`X86.Helpers.Handle_Exception` with them (by its fixpoint equation and `rfl`).
-/

set_option autoImplicit false

open X86 X86.Runtime
open scoped X86.Runtime.Syntax
open X86.Helpers

namespace LinuxUserProofs.Generated.HeSplit

variable {σ : Type}

variable
  [X86.Get_CPUID_Value.Binding σ]
  [X86.Helpers.Handle_Vectored_Event.Semantics σ]
  [X86.Accelerate (X86.Helpers.Is_64Bit_Code_Segment.source (σ := σ))]

def heBody (vector : Int) (error_code : Bits 32) : Runtime.PartialSpecM Exception (State σ) Unit := do
  if (← get).Concurrent_Exception.valid then
    Runtime.liftTotal (Handle_Multiple_Exceptions (← get).Concurrent_Exception.vector vector)

  if (vector == DF_Exception) then
    Runtime.liftTotal (Double_Fault_Contributory_Exception.assign (← get).Concurrent_Exception.vector)
  else
    if (vector == DB_Exception) then
      Runtime.liftTotal (DR7.setGD 0b0)
      Runtime.liftTotal (IA32_DEBUGCTL.setLBR 0b0)
      Runtime.liftTotal (IA32_DEBUGCTL.setBTF 0b0)

  Runtime.liftTotal (Handle_Vectored_Event.interpreted Vectored_Event_Type.Hardware_Exception vector error_code (← get).RIP)

def heHandler (vector : Int) (exception : Runtime.Error Exception) :
    Runtime.PartialSpecM Exception (State σ) Unit := do
  match exception with
  | .raised (.Exception_Info e) =>
    Runtime.liftTotal (Concurrent_Exception.setvector vector)
    Runtime.liftTotal (Concurrent_Exception.setvalid true)

    -- Selector and alignment-check error codes carry EXT.
    let new_error_code : Bits 32 ← do
      if (← (do let subject := e.vector; pure ((subject == TS_Exception) || (subject == NP_Exception) || (subject == SS_Exception) || (subject == GP_Exception) || (subject == AC_Exception)))) then
        pure (concatBits (leftSize := 31) (rightSize := 1) e.error_code[31:1] (0b1 : Runtime.Bit))
      else
        pure e.error_code

    Handle_Exception e.vector e.linear_address new_error_code
  | .raised (.Instruction_Ended _) =>
    pure ()
  | _ => throw exception

/-- `Handle_Exception`'s first part: the vector check and the page-fault address. -/
def hePre (vector : Int) (linear_address : Bits 64) : Runtime.PartialSpecM Exception (State σ) Unit := do
  Runtime.assert (vector in {0..255})

  if (vector == PF_Exception) then
    Runtime.liftTotal (CR2.assign (← (do if (← Runtime.liftTotal (CPUID_LAM)) and (← Runtime.liftTotal (In_64Bit_Mode)) then pure (← Runtime.liftTotal (Set_Canonical_Wrt_Paging_Mode linear_address)) else pure linear_address)))

/-- `Handle_Exception`'s last part. -/
def heEnd : Runtime.PartialSpecM Exception (State σ) Unit :=
  Runtime.liftTotal (Concurrent_Exception.setvalid false)

theorem he_eq (vector : Int) (linear_address : Bits 64) (error_code : Bits 32) :
    (Handle_Exception vector linear_address error_code : Runtime.PartialSpecM Exception (State σ) Unit) =
      (do
        Runtime.assert (vector in {0..255})

        if (vector == PF_Exception) then
          Runtime.liftTotal (CR2.assign (← (do if (← Runtime.liftTotal (CPUID_LAM)) and (← Runtime.liftTotal (In_64Bit_Mode)) then pure (← Runtime.liftTotal (Set_Canonical_Wrt_Paging_Mode linear_address)) else pure linear_address)))

        tryCatch (heBody vector error_code) (heHandler vector)

        Runtime.liftTotal (Concurrent_Exception.setvalid false)) := by
  rw [Handle_Exception.eq_def]
  rfl

end LinuxUserProofs.Generated.HeSplit
