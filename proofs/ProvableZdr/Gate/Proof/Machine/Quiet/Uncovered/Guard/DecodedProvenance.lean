import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DecodedSteps

/-! # Decoder provenance

`gate_phase` decodes the NSM reply with one decoder `Dec { buf, len, pos, strict }` at
`0x447a50` (`rsp + 0x80` of its frame): `buf = rbx = 0x44e040` is stored at `0x402f1e` and
`len = rax` at `0x402f26`, after `cmp rax, 0x3001; jae` at `0x402f12`/`0x402f18`. Every decoded
slice (`tstr`, `bstr_max`) is `(buf + p, n)` with `p + n ≤ len`, so it lies in the request
buffer `[0x44e040, 0x451040)` of the gate BSS.

The statements, one shared form for the three users:
* `decStruct` (`Dec::head`/`Dec::take`/`Dec::tstr`): at the struct loads, `buf` and `len`
  in memory;
* `slice` / `slice_after` (`0x402fa9`/`0x402fb6`/`0x403034`): the `tstr` key slice in `rax`;
* `memcpySource` (memcpy's CALL `0x40309a`, `MemcpySrc.DecodedSlice`): the `bstr_max`
  slice in `rsi`/`rdx`.
All are stated at a state with its own `Invariant` and `SourceFacts` (no `Invariant.sourceFacts`),
or at the successor of a `RunAfter`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
namespace DecProv
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

/-- (1) The decoder struct row: `Dec` at `0x447a50` holds `buf = 0x44e040`, `len ≤ 0x3000` at
the struct loads, under every caller of the decoders. -/
theorem decStruct {h : List Edge} {st : KernelState} {w : Cursor}
    (inv : Invariant installed h st w) (src : SourceFacts h st) (sel : Control.selected st)
    (at_ : st.RIP.toNat ∈ structPCs) : DecStruct st :=
  struct_of inv src sel (src_inv inv src).2 at_

/-- The decoded-slice uses in `gate_phase`: `(pc, base register, width)`. `0x402fa9`
(`xor r14,[rax]`) and `0x402fb6` (`xor rcx,[rax+3]`) read the 11-byte key "Attestation",
`0x403034` (`cmp rcx,[rax]`) the 8-byte key "document". -/
def sliceUses : List (Nat × X86.Syntax.Reg × Nat) :=
  [(0x402fa9, .rax, 11), (0x402fb6, .rax, 11), (0x403034, .rax, 8)]

/-- The walk's clause at a decoded-slice use. -/
theorem use_fact {pc : Nat} {r : X86.Syntax.Reg} {n : Nat} (mem : (pc, r, n) ∈ sliceUses)
    {t : KernelState} (c : Clause pc (ctxOf t)) : InRequest (t.regValue r).toNat n := by
  have look : table.lookup pc = some (.req r n) := by
    simp only [sliceUses, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have f := source look c
  simp only [Cl.Fact, rv_ctxOf] at f
  exact f

/-- (2') `slice` at the successor of an ordinary run step (the residue guards' state). -/
theorem slice_after {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs}
    {u : KernelState} (r : RunAfter h s w i u) {pc : Nat} {reg : X86.Syntax.Reg} {n : Nat}
    (mem : (pc, reg, n) ∈ sliceUses) (at_ : u.RIP.toNat = pc) :
    InRequest (u.regValue reg).toNat n := by
  have c := RunAfter.clause r
  rw [at_] at c
  exact use_fact mem c

/-- (3) memcpy's source at its CALL `0x40309a`: `[rsi, rsi + rdx)` is the `bstr_max` slice, in
the request buffer. (`MemcpySrc.DecodedSlice` follows: the request buffer is in the BSS window.) -/
theorem memcpySource {h : List Edge} {st : KernelState} {w : Cursor}
    (inv : Invariant installed h st w) (src : SourceFacts h st) (sel : Control.selected st)
    (at_ : st.RIP.toNat = 0x40309a) :
    InRequest (st.regValue .rsi).toNat (st.regValue .rdx).toNat := by
  have c := clause_of (src_inv inv src).1 sel
  rw [at_] at c
  have f : Cl.Fact (.reqR .rsi .rdx) (ctxOf st) := source (by decide) c
  simp only [Cl.Fact, rv_ctxOf] at f
  exact f

end DecProv
end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
