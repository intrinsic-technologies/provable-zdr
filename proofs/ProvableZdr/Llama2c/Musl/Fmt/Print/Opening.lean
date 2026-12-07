import ProvableZdr.Llama2c.Musl.Fmt.Print.DryInput

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Stdio.Formats

/-- The dry pass examines at most the leading literal and its first
delimiter. A normal conversion ends the pass immediately. -/
inductive Ending where
  | nul
  | conversion (k : ArgKind) (rest : Bytes)

def Ending.bytes : Ending → Bytes
  | .nul => []
  | .conversion k rest => 37 :: UInt8.ofNat k.char :: rest

def leading (t : PrintTemplate) : Bytes := t.bytes.takeWhile (· != 37)

def ending (t : PrintTemplate) : Ending :=
  match t.args.head? with
  | none => .nul
  | some k => .conversion k (t.bytes.drop ((leading t).length + 2))

theorem opening (t : PrintTemplate) : t.bytes = leading t ++ (ending t).bytes ∧
    37 ∉ leading t ∧ (leading t).length < 32 := by
  cases t with
  | string f => cases f <;> decide +kernel
  | _ => decide +kernel

def Ending.table (c : Call) (B : BitVec 64) : Ending → Prop
  | .nul => True
  | .conversion k _ => DryTable c B k

theorem Ending.delimiter {c B m p} (e : Ending) (text : DryText c B p e.bytes)
    (kept : KeptBytes c.mem m [(B,328)]) : let b := (e.bytes.headD 0).toBitVec
    b = 0#8 ∨ b = 37#8 ∧ Readable m (p + 1#64) 1 ∧ memLoad m (p + 1#64) 8 ≠ 37#8 := by
  cases e with
  | nul => exact Or.inl rfl
  | conversion k rest =>
    have h := (text.tail.afterWrites kept).head
    refine Or.inr ⟨rfl, h.1, ?_⟩
    change memLoad m (p + 1) 8 ≠ 37#8
    rw [h.2]
    change BitVec.ofNat 8 k.char ≠ 37#8
    cases k <;> decide

end ProvableZdr.Llama2c.Musl.Fmt.Print
