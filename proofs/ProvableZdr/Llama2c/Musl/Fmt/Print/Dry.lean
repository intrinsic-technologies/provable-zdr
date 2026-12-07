import ProvableZdr.Llama2c.Musl.Fmt.Print.DryOpening

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

abbrev coreBase (c : Call) := c.rsp - 328#64

/-- All memory the dry pass needs. The literal-only template requires
no parser table. Neither path reads the va_list or the argument strings. -/
structure DryMemory (t : PrintTemplate) (c : Call) : Prop where
  room : Region c.mem (coreBase c) 336
  text : DryText c (coreBase c) (word c.args 6) t.bytes
  table : (ending t).table c (coreBase c)

def drySpec (t : PrintTemplate) : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ word v 7 = 0 ∧ DryMemory t c
  post c o := DryResult c (coreBase c) o

/-- On every fixed release template, the NULL FILE pass returns zero, with
the ABI and DF preserved. Its only writes are in the 328-byte frame. -/
theorem dryWithin (t : PrintTemplate) :
    SatisfiesWithin image "printf_core" (drySpec t) (fun _ => 1244) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, null, mem⟩
  change Call at c
  have entry : Thread.enterFn image "printf_core" c.args c.mem [] =
      some (block 0 Fn.printf_core.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func lookupCore]; rfl
  have sp : c.rsp = coreBase c + 328#64 := by unfold coreBase; bv_omega
  obtain ⟨v, m, path, frame, bp, ptr, cnt, prev, df, ctl⟩ := coreEntry c _ mem.room sp
  have fmt := mem.text
  obtain ⟨shape, ordinary, small⟩ := opening t
  rw [shape] at fmt
  obtain ⟨o, body, post⟩ := dryLeading frame ret null bp df ctl ptr cnt prev _ _ small ordinary fmt mem.table
  exact ⟨_, o, entry, path.exec body, post⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
