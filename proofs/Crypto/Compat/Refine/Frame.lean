import Crypto.Compat.Refine.Layout
import Prelude.Execution.CallingConvention

/-!
# Function frames: the System V part of a layout

Every layout of a function restates the same facts (`docs/design/cfg-lifting.md`, "Frames"):
where RSP is relative to the entry RSP `rsp₀`, where each callee-saved register's entry value is,
the return address at `rsp₀`, DF clear, MXCSR and the x87 tag and control words as at entry, the
stack the function may write, the indirect-call slots it reads. They follow from the code (the
generator's frame analyses) and the ABI, so they are generated, per function, as its *frame atoms* (its frame module), and a user
layout states only what the code computes: a `LayoutCore`. `Layout.withFrame frameAt doneAt core`
is the combined layout, an ordinary `Layout`, so the block obligations, `prevm_x86_refine` and
`Layout.simulation` are used as for any layout.

- `FrameInfo`: what the analyses find about a function: its entry, frame size, stack bound
  (`none` when a callee's is unknown or it is recursive), save slots, preserved and clobbered
  registers, the floating-point control registers it keeps (`fpPreserved`), and the slots of its
  calls and jumps through memory.
- `Activation`: one activation of a function (what its activation record holds at entry): the
  memory at entry, `rsp₀`, the return address, `low` (the lowest address the activation and its
  callees may write: `Activation.region`, from `low` to `rsp₀`, is the stack part of a layout's
  regions, the same for every function, so that one layout spans functions that call each other),
  the six callee-saved and the six argument registers' entry values, MXCSR's and the x87 tag
  and control words', and FS's, as named fields (`prevm_x86_refine` solves a callee's from its entry
  atoms; `low` and `fs`, which no atom names, it inherits from the caller). `Activation.entryValue r`: register `r`'s entry value as a `Value`,
  for the general-purpose registers, MXCSR (39), the x87 tag word (50) and the x87 control word
  (51).
- `LabelFrame`: where the entry values are at one label (`depth`, `regs`, `slots`, the call slots
  reachable from it); `FrameInfo.frameAtoms` its canonical atoms.
- `LayoutCore`: a layout without the frame, whose atoms, done atoms and footprint see the frame;
  `Layout.withFrame`: per label the frame atoms of the label's lifted label (`frameAt`) and the
  core's; at a return `doneAt` and the core's; the return address, the memory at entry and the
  stack region the frame's.

A layout spanning several functions joins their frame atoms (`frameAt l fr` the atoms of the
function whose label `l` is), but has one `doneAt` for the returns of all its activations: the
functions it spans must state the same return atoms (preserve the same registers), or a function
preserving fewer cannot prove the others' at its return.

## The canonical frame atoms

Per lifted label, from its `LabelFrame` and the function's window `W` (`FrameInfo.window`: the
stack bound, or the function's own frame when that is unknown), `FrameInfo.frameAtoms m lf fr`
in this order (`fr.entryReg e` the entry value of register `e`):

1. RSP: `.gpr 4 fr.rsp` at depth 0, else `.gpr 4 (fr.rsp - d)`;
2. DF clear: `.reg 22 ⟨1, 0⟩`;
3. each register `r` holding an entry value, by register number: `.reg r (fr.entryValue e)`
   (`.gpr r fr.<e>` for a general-purpose register; `.reg 39 ⟨32, fr.mxcsr⟩`,
   `.reg 50 ⟨16, fr.ftw⟩`, `.reg 51 ⟨16, fr.fcw⟩`);
4. each stack slot holding one, by increasing address: `.mem (fr.rsp - k) 64 (fr.entryReg e)`;
5. the return slot: `.readable fr.rsp 8`, `.mem fr.rsp 64 fr.ret`, `.fact (fr.ret.toNat < 2 ^ 32)`;
6. the window: `.writable (fr.rsp - W) W` and `.fact (fr.low.toNat + W ≤ fr.rsp.toNat)` (if
   `W = 0`, `.fact (fr.low.toNat ≤ fr.rsp.toNat)`); `.fact (fr.rsp.toNat % 16 = 8)`;
7. each call slot reachable from the label, by address: `.readable a 8`, `.mem a 64 target`; then,
   if there is one, the slots apart from the window and the return slot:
   `.fact (hi + W ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ lo)`, `[lo, hi)` their span.

At the entry (`FrameInfo.entryAtoms`): depth 0, every callee-saved and argument register, MXCSR,
the x87 tag word and the x87 control word its own entry value, every call slot. At a return
(`FrameInfo.doneAtoms`): `.gpr 4 (fr.rsp + 8)`, DF clear, each preserved register and each of
`fpPreserved` its entry value. The generator emits these per label as literal lists (`frameAt`,
`refine_layout`), equal to `frameAtoms` by `rfl` (`frameAt_canonical`). The atoms carry the whole
MXCSR, which no lifted instruction writes; lifting one that does (its status bits) will need an
atom for bits 6–15 alone.

**The contract** (`FrameInfo.Pre`, `FrameInfo.Post`; their routine and call lemmas are in
`Refine/Contract.lean`).
`m.Pre code fr s`: the ABI half of a call at machine state `s`: RIP the entry, the registers and the
memory `fr`'s, the return address at `rsp₀`, below 4 GiB and outside the code, the return slot
readable, the window writable with `W` bytes of room above `low`, RSP aligned, the call slots
holding their targets and apart from the window, DF clear, MXCSR, the x87 tag and control
words and FS `fr`'s (nothing is assumed of them: `fr` records them).
`m.Post fr footprint t`: RIP the return address, RSP past it, each preserved register its entry
value, DF clear, MXCSR's control bits (`mxcsrControlBits`: 6–15, the exception masks, rounding,
DAZ, FTZ), the x87
tag and control words and FS (the thread pointer: its selector and descriptor state) as at entry,
and the memory as at entry outside the stack region and `footprint`. No lifted instruction writes
FS (it is outside every effect's components), so a routine keeps it
(`Lift.Lifted.simulationFixed`). With every callee-saved general-purpose register preserved, `Pre`
and `Post` give lean-x86's System V callee return between the call's entry and return states, to
the activation's return address (`FrameInfo.Post.sysVCalleeReturn`,
`Prelude.Execution.CallingConvention.SysVCalleeReturn`); the x87 tag word as at entry gives its
x87 mode: a call entered with the x87 stack empty returns with it empty. System V leaves the rest
to the caller: the status flags, XMM0–15, ST0–7, the x87 status word and MXCSR's status bits.
-/

namespace X86Proofs.PreVMRefine

open X86Proofs.Refine
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift Prelude
open Prelude.Execution.CallingConvention (mxcsrControlBits)

/-- What the generator's frame analyses find about a function: its entry address, its frame size
(the largest depth below `rsp₀`), its stack bound (the frame or, over its calls, the depth there
plus 8 plus the callee's bound; `none` when a callee's is unknown or it is recursive), the slots
`(r, k)` where it saves callee-saved register `r` at `rsp₀ - k`, the callee-saved registers it
restores, which of MXCSR (39), the x87 tag word (50) and the x87 control word (51) hold their entry
values at every return, the registers it may change, and the slots `(slot, target)` of its calls
and jumps through memory and of its callees' (a callee's entry atoms state its slots, so its
caller's atoms state them at the call). -/
structure FrameInfo where
  entry : BitVec 64
  frameBytes : Nat
  stackBytes : Option Nat
  slots : List (Fin legacyRegCount × Nat)
  preserved : List (Fin legacyRegCount)
  fpPreserved : List (Fin legacyRegCount)
  clobbers : List (Fin legacyRegCount)
  callSlots : List (BitVec 64 × BitVec 64)

/-- One activation of a function: the memory at its entry, the entry RSP `rsp₀`, the return
address at `rsp₀`, the lowest address it and its callees may write, and the entry values of the
callee-saved registers RBX, RBP, R12–R15, of the argument registers RDI, RSI, RDX, RCX, R8, R9, of
MXCSR, of the x87 tag and control words and of FS. -/
structure Activation where
  original : Ram
  rsp : BitVec 64
  ret : BitVec 64
  low : BitVec 64
  rbx : BitVec 64
  rbp : BitVec 64
  r12 : BitVec 64
  r13 : BitVec 64
  r14 : BitVec 64
  r15 : BitVec 64
  rdi : BitVec 64
  rsi : BitVec 64
  rdx : BitVec 64
  rcx : BitVec 64
  r8 : BitVec 64
  r9 : BitVec 64
  mxcsr : BitVec 32
  ftw : BitVec 16
  fcw : BitVec 16
  fs : X86.Helpers.Segment

namespace Activation

/-- The entry value of register `r` (by number; RSP is `rsp₀`; 0 for a register not tracked). -/
def entryReg (fr : Activation) : Nat → BitVec 64
  | 1 => fr.rcx
  | 2 => fr.rdx
  | 3 => fr.rbx
  | 4 => fr.rsp
  | 5 => fr.rbp
  | 6 => fr.rsi
  | 7 => fr.rdi
  | 8 => fr.r8
  | 9 => fr.r9
  | 12 => fr.r12
  | 13 => fr.r13
  | 14 => fr.r14
  | 15 => fr.r15
  | _ => 0

/-- The entry value of register `r` (`Lift.Reg` position) as a lifted value: MXCSR's (39), the x87
tag word's (50), the x87 control word's (51), else the
general-purpose register's (`entryReg`). -/
def entryValue (fr : Activation) : Nat → Value
  | 39 => ⟨32, fr.mxcsr⟩
  | 50 => ⟨16, fr.ftw⟩
  | 51 => ⟨16, fr.fcw⟩
  | r => ⟨64, fr.entryReg r⟩

/-- The stack an activation and its callees may write: from `low` to `rsp₀` (the return slot is
outside). -/
def region (fr : Activation) : MemoryRegion :=
  ⟨fr.low.toNat, fr.rsp.toNat - fr.low.toNat⟩

/-- RSP `d` bytes below `rsp₀`. -/
def below (fr : Activation) (d : Nat) : BitVec 64 :=
  if d = 0 then fr.rsp else fr.rsp - BitVec.ofNat 64 d

/-- The registers whose entry values a frame holds, by number: RSP, the callee-saved and the
argument registers. -/
def entryNumbers : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15]

end Activation

attribute [refine_layout] Activation.region

/-- Where the entry values are at one label: RSP `depth` bytes below `rsp₀`, the registers `(r, e)`
holding the entry value of register `e` (`Activation.entryValue`), the slots `(k, e)` at `rsp₀ - k`
holding it (a general-purpose register's), and the call slots reachable from the label. -/
structure LabelFrame where
  depth : Nat
  regs : List (Fin legacyRegCount × Nat)
  slots : List (Nat × Nat)
  callSlots : List (BitVec 64 × BitVec 64)

namespace FrameInfo

/-- The bytes below `rsp₀` its frame atoms state writable: the stack bound, or its own frame when
that is unknown. -/
def window (m : FrameInfo) : Nat := m.stackBytes.getD m.frameBytes

/-- The lowest address of call slots. -/
def slotsLow (cs : List (BitVec 64 × BitVec 64)) : Nat :=
  (cs.map fun c => c.1.toNat).foldr min (2 ^ 64)

/-- The end of the highest call slot. -/
def slotsHigh (cs : List (BitVec 64 × BitVec 64)) : Nat :=
  (cs.map fun c => c.1.toNat + 8).foldr max 0

/-- The call slots and, apart from the window and the return slot, their span. -/
def callSlotAtoms (m : FrameInfo) (cs : List (BitVec 64 × BitVec 64)) (fr : Activation) :
    List Atom :=
  match cs with
  | [] => []
  | _ :: _ => cs.flatMap (fun c => [.readable c.1 8, .mem c.1 64 c.2]) ++
      [.fact (slotsHigh cs + m.window ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ slotsLow cs)]

/-- The return slot and the return address in it (below 4 GiB, as `ret` asks), the window, its
room above `low`, RSP's alignment. -/
def stackAtoms (m : FrameInfo) (fr : Activation) : List Atom :=
  [.readable fr.rsp 8, .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ 32)] ++
  (if m.window = 0 then [.fact (fr.low.toNat ≤ fr.rsp.toNat)] else
    [.writable (fr.rsp - BitVec.ofNat 64 m.window) m.window,
      .fact (fr.low.toNat + m.window ≤ fr.rsp.toNat)]) ++
  [.fact (fr.rsp.toNat % 16 = 8)]

/-- The canonical frame atoms of a label (the module doc). -/
def frameAtoms (m : FrameInfo) (lf : LabelFrame) (fr : Activation) : List Atom :=
  .gpr 4 (fr.below lf.depth) :: .reg 22 ⟨1, 0⟩ ::
    (lf.regs.map fun x => .reg x.1 (fr.entryValue x.2)) ++
    (lf.slots.map fun x => .mem (fr.rsp - BitVec.ofNat 64 x.1) 64 (fr.entryReg x.2)) ++
    m.stackAtoms fr ++ m.callSlotAtoms lf.callSlots fr

end FrameInfo

/-! ### Layouts with a frame -/

/-- A layout without the frame (`Layout`, `Refine/Layout.lean`): its atoms, its done atoms and the
regions it writes through pointers (its footprint) are given the activation, which
`Layout.withFrame` adds. -/
structure LayoutCore {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat}
    {results : Nat} (P : Program UOp ULabel usig results) (D : Dialect UOp UValue UStore)
    (lifted : Lifted) (Ctx : Type) where
  /-- The lifted label each UIR block starts at. -/
  start : ULabel → lifted.Label
  /-- The values a UIR location at the label carries. -/
  Params : ULabel → Type
  /-- The UIR arguments they make. -/
  args : (l : ULabel) → Params l → Values UValue (usig l)
  /-- The UIR store they make. -/
  store : (l : ULabel) → Params l → UStore
  /-- What the lifted location at `start l` holds besides the frame. -/
  atoms : (l : ULabel) → Ctx → Activation → Params l → List Atom
  /-- What a UIR return carries. -/
  Result : Type
  /-- The UIR output it makes. -/
  output : Result → Output UValue UStore results
  /-- What the lifted program's return holds besides the frame. -/
  done : Ctx → Activation → Result → List Atom
  /-- Where an activation writes besides the stack region. -/
  footprint : Ctx → Activation → List MemoryRegion

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat} {results : Nat}
  {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore} {lifted : Lifted}
  {Ctx : Type}

/-! ### The contract -/

end X86Proofs.PreVMRefine
