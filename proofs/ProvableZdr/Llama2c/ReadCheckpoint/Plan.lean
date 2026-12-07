import ProvableZdr.Llama2c.Calls.FaultMap
import ProvableZdr.Llama2c.ReadCheckpoint.Blocks
import ProvableZdr.Llama2c.Calls.Segments
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn

/-!
# `read_checkpoint`: the call-by-call plan

The contract of `read_checkpoint` is stated over arbitrary callee specifications (`Callees`),
in the style of C's `Transformer.spec`. Its activation (`Plan`) names a state assertion at every
return point of a call (`State`: registers, store and the replies so far), the final
postcondition, and the run's exit and fault endpoints. Its precondition (`Ready`) asks, for each
call site, that every state admitted at the preceding return point enters the callee within its
contract, and that each callee endpoint either resumes at the next return point or is one of the
plan's endpoints (`CallOk`). The register shapes are exactly those of the block lemmas
(`ReadCheckpoint/Blocks.lean`).

`ReadCheckpoint/Run.lean` proves the control composition once. The concrete instantiation discharges the
obligations from the stdio, mmap, open and exit contracts.
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.read_checkpoint

abbrev Replies := List (KernelState × Decision)

/-- The callee specifications, by symbol. -/
structure Callees where
  fopen : CallsSpec true
  fread : CallsSpec true
  fseek : CallsSpec true
  ftell : CallsSpec true
  fclose : CallsSpec true
  «open» : CallsSpec true
  mmap : CallsSpec true
  weights : CallsSpec true
  fwrite : CallsSpec true
  fprintf : CallsSpec true
  exit : CallsSpec true

/--  supplies the implementation contract at reader block 21. -/
abbrev MapWeightsSatisfies (T : CallsSpec true) : Prop := SatisfiesCalls Img.image "memory_map_weights" T

structure Callees.Sat (S : Callees) : Prop where
  fopen : SatisfiesCalls Img.image "fopen" S.fopen
  fread : SatisfiesCalls Img.image "fread" S.fread
  fseek : SatisfiesCalls Img.image "fseek" S.fseek
  ftell : SatisfiesCalls Img.image "ftell" S.ftell
  fclose : SatisfiesCalls Img.image "fclose" S.fclose
  «open» : SatisfiesCalls Img.image "open" S.open
  mmap : SatisfiesCalls Img.image "__mmap" S.mmap
  weights : MapWeightsSatisfies S.weights
  fwrite : SatisfiesCalls Img.image "fwrite" S.fwrite
  fprintf : SatisfiesCalls Img.image "fprintf" S.fprintf
  exit : SatisfiesCalls Img.image "exit" S.exit

/-- An assertion at a return point: the registers, the store and the replies so far. -/
abbrev State := Regs → KernelData → Replies → Prop

structure Plan (S : Callees) where
  caller : Call
  limit : Nat
  /-- After `fopen` (block 1). -/
  opened : State
  /-- After each header `fread` (blocks 3, 6, 9, 11, 13). -/
  read1 : State
  read2 : State
  read3 : State
  read4 : State
  read5 : State
  /-- After `fseek`, `ftell`, `fclose`, `open`, `__mmap`, `memory_map_weights`. -/
  sought : State
  told : State
  closed : State
  fd : State
  mapped : State
  weighed : State
  /-- After the three diagnostics (blocks 26, 30, 28). -/
  openMsg : State
  fdMsg : State
  mapMsg : State
  final : Out → Replies → Prop
  exits : Tid → Thread KernelData → Replies → Prop
  faults : Knows → Tid → Thread KernelData → Replies → Prop

variable {S : Callees}

/-- One callee entry with context `x`: admitted within the plan's size limit, and every endpoint
of the callee continues as `R` (a return) or is one of the plan's endpoints. -/
structure CallOk (a : Plan S) (T : CallsSpec true) (x : T.Ctx) (w : Regs) (m : KernelData)
    (R : Out → Replies → Prop) (rs0 : Replies) : Prop where
  size : T.size x ≤ a.limit
  pre : T.pre x w m
  post : ∀ o rs, T.post x o rs → R o rs
  exit : ∀ tid u rs, T.exit x tid u rs → a.exits tid u (rs0 ++ rs)
  fault : ∀ K tid u rs, T.fault K x tid u rs → a.faults K tid u (rs0 ++ rs)
  faultMap : Calls.ImageFaultMap T

/-- A return to `pc` that establishes `P` with the whole history. -/
def Resumes (pc : BitVec 64) (P : State) (rs0 : Replies) (o : Out) (rs : Replies) : Prop :=
  o.tag = some ⟨64,pc⟩ ∧ P o.values o.store (rs0 ++ rs)

def Calls (a : Plan S) (T : CallsSpec true) (w : Regs) (m : KernelData) (pc : BitVec 64) (P : State)
    (rs0 : Replies) : Prop :=
  ∃ x, CallOk a T x w m (Resumes pc P rs0) rs0

/-- A callee that does not return here (`exit`). -/
def Stops (a : Plan S) (T : CallsSpec true) (w : Regs) (m : KernelData) (rs0 : Replies) : Prop :=
  ∃ x, CallOk a T x w m (fun _ _ => False) rs0

/-! Argument shapes, exactly as the block lemmas give them. -/

def Fread1Args (v w : Regs) : Prop :=
  word w 7 = word v 4 + 20 ∧ word w 6 = 4 ∧ word w 2 = 1 ∧ word w 1 = word v 0 ∧ word w 3 = word v 0 ∧
    word w 4 = word v 4 - 8 ∧ RegistersKeptBut [1,2,3,4,6,7] v w

/-- The later header reads: destination, size, and the FILE in RBX. -/
def FreadArgs (dst : BitVec 64) (size : BitVec 64) (v w : Regs) : Prop :=
  word w 7 = dst ∧ word w 6 = size ∧ word w 2 = 1 ∧ word w 1 = word v 3 ∧
    word w 4 = word v 4 - 8 ∧ RegistersKeptBut [1,2,4,6,7] v w

def FseekArgs (v w : Regs) : Prop :=
  word w 7 = word v 3 ∧ word w 6 = 0 ∧ word w 2 = 2 ∧ word w 4 = word v 4 - 8 ∧
    RegistersKeptBut [0,2,4,6,7] v w

/-- `ftell(f)` and `fclose(f)`. -/
def FileArgs (v w : Regs) : Prop :=
  word w 7 = word v 3 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [4,7] v w

def OpenArgs (v w : Regs) : Prop :=
  word w 7 = word v 5 ∧ word w 6 = 0 ∧ word w 0 = 0 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [0,4,6,7] v w

def MmapArgs (v : Regs) (m : KernelData) (w : Regs) : Prop :=
  word w 7 = 0 ∧ word w 6 = memLoad m (word v 13) 64 ∧ word w 2 = 1 ∧ word w 1 = 2 ∧ word w 8 = word v 8 ∧
    word w 9 = 0 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [1,2,4,6,7,9] v w

def WeightsArgs (v : Regs) (m : KernelData) (w : Regs) : Prop :=
  word w 7 = memLoad m (word v 4 + 8) 64 ∧ word w 6 = word v 12 ∧ word w 2 = word v 0 + 256 ∧
    word w 1 = (memLoad m (word v 4 + 19) 8).setWidth 64 ∧ word w 4 = word v 4 - 8 ∧
    RegistersKeptBut [1,2,4,6,7] v w

def ExitArgs (v w : Regs) : Prop :=
  word w 7 = 1 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [4,7] v w

def FprintfArgs (v : Regs) (m : KernelData) (w : Regs) : Prop :=
  word w 7 = memLoad m 0x416fc0 64 ∧ word w 6 = 0x413013 ∧ word w 2 = word v 5 ∧ word w 0 = 0 ∧
    word w 4 = word v 4 - 8 ∧ RegistersKeptBut [0,2,4,6,7] v w

/-- `fwrite(msg, 1, 13, stderr)`. -/
def FwriteArgs (msg : BitVec 64) (v : Regs) (m : KernelData) (w : Regs) : Prop :=
  word w 7 = msg ∧ word w 6 = 1 ∧ word w 2 = 13 ∧ word w 1 = memLoad m 0x416fc0 64 ∧
    word w 4 = word v 4 - 8 ∧ RegistersKeptBut [1,2,4,6,7] v w

/-- The epilogue's output from the registers and store at block 22. -/
def EpilogueOut (v : Regs) (m : KernelData) (o : Out) : Prop :=
  o.store = m ∧ o.tag = some ⟨64,memLoad m (word v 4 + 88) 64⟩ ∧ word o.values 4 = word v 4 + 96 ∧
    word o.values 3 = memLoad m (word v 4 + 40) 64 ∧ word o.values 5 = memLoad m (word v 4 + 48) 64 ∧
    word o.values 12 = memLoad m (word v 4 + 56) 64 ∧ word o.values 13 = memLoad m (word v 4 + 64) 64 ∧
    word o.values 14 = memLoad m (word v 4 + 72) 64 ∧ word o.values 15 = memLoad m (word v 4 + 80) 64 ∧
    word o.values 0 = word v 0 ∧ savedControls o.values = savedControls v ∧ o.values[22] = v[22]

/-- The store at the `fopen` entry: the six pushes, the RDX spill and the return word. -/
def entryStore (c : Call) : KernelData := memStore (saved c) (c.rsp-96) (0x401f8c : BitVec 64)

/-- The slot of the return word of every later call. -/
abbrev slot (v : Regs) : BitVec 64 := word v 4 - 8

/-- A short header read reaches `exit(1)` (block 24). -/
def ShortExit (a : Plan S) (P : State) : Prop :=
  ∀ v m rs, P v m rs → word v 0 ≠ 1 → ∀ w, RegistersKeptBut [19] v w →
    Writable Img.image.code m (slot w) 8 ∧
    ∀ w', ExitArgs w w' → Stops a S.exit w' (memStore m (slot w) (0x40210c : BitVec 64)) rs

/-- A diagnostic's return point reaches `exit(1)` through the return word `pc`. -/
def MsgExit (a : Plan S) (P : State) (pc : BitVec 64) : Prop :=
  ∀ v m rs, P v m rs → Writable Img.image.code m (slot v) 8 ∧
    ∀ w, ExitArgs v w → Stops a S.exit w (memStore m (slot v) pc) rs

/-- The obligations at every call site and branch. -/
structure Ready (a : Plan S) : Prop where
  room : Room a.caller
  start : Calls a S.fopen (fopenArgs a.caller.args) (entryStore a.caller) 0x401f8c a.opened []
  /-- `fopen` returned NULL: `fprintf(stderr, ...)` at block 25. -/
  openFail : ∀ v m rs, a.opened v m rs → word v 0 = 0 → ∀ w, RegistersKeptBut [19] v w →
    Readable m 0x416fc0 8 ∧ Writable Img.image.code m (slot w) 8 ∧
    ∀ w', FprintfArgs w m w' → Calls a S.fprintf w' (memStore m (slot w) (0x402122 : BitVec 64)) 0x402122 a.openMsg rs
  openMsg : MsgExit a a.openMsg 0x40212c
  /-- The first header read (block 2). -/
  read1 : ∀ v m rs, a.opened v m rs → word v 0 ≠ 0 → ∀ w, RegistersKeptBut [19] v w →
    Writable Img.image.code m (slot w) 8 ∧
    ∀ w', Fread1Args w w' → Calls a S.fread w' (memStore m (slot w) (0x401faf : BitVec 64)) 0x401faf a.read1 rs
  short : ∀ P ∈ [a.read1, a.read2, a.read3, a.read4, a.read5], ShortExit a P
  /-- The magic check (block 4) and the version read (block 5). -/
  read2 : ∀ v m rs, a.read1 v m rs → word v 0 = 1 → ∀ w, RegistersKeptBut [19] v w →
    Readable m (word w 4 + 20) 4 ∧ memLoad m (word w 4 + 20) 32 = 0x616b3432 ∧
    ∀ w₂, RegistersKeptBut [19] w w₂ → Writable Img.image.code m (slot w₂) 8 ∧
    ∀ w', FreadArgs (word w₂ 4 + 24) 4 w₂ w' →
      Calls a S.fread w' (memStore m (slot w₂) (0x401fde : BitVec 64)) 0x401fde a.read2 rs
  /-- The version check (block 7) and the config read (block 8). -/
  read3 : ∀ v m rs, a.read2 v m rs → word v 0 = 1 → ∀ w, RegistersKeptBut [19] v w →
    Readable m (word w 4 + 24) 4 ∧ memLoad m (word w 4 + 24) 32 = 2 ∧
    ∀ w₂, RegistersKeptBut [2,19] w w₂ → Writable Img.image.code m (slot w₂) 8 ∧
    ∀ w', FreadArgs (word w₂ 12) 28 w₂ w' →
      Calls a S.fread w' (memStore m (slot w₂) (0x40200a : BitVec 64)) 0x40200a a.read3 rs
  read4 : ∀ v m rs, a.read3 v m rs → word v 0 = 1 → ∀ w, RegistersKeptBut [19] v w →
    Writable Img.image.code m (slot w) 8 ∧
    ∀ w', FreadArgs (word w 4 + 19) 1 w w' →
      Calls a S.fread w' (memStore m (slot w) (0x40202b : BitVec 64)) 0x40202b a.read4 rs
  read5 : ∀ v m rs, a.read4 v m rs → word v 0 = 1 → ∀ w, RegistersKeptBut [19] v w →
    Writable Img.image.code m (slot w) 8 ∧
    ∀ w', FreadArgs (word w 4 + 28) 4 w w' →
      Calls a S.fread w' (memStore m (slot w) (0x40204c : BitVec 64)) 0x40204c a.read5 rs
  /-- The `GS` store and `fseek` (block 14). -/
  seek : ∀ v m rs, a.read5 v m rs → word v 0 = 1 → ∀ w, RegistersKeptBut [19] v w →
    Readable m (word w 4 + 28) 4 ∧ Writable Img.image.code m 0x417324 4 ∧ Writable Img.image.code m (slot w) 8 ∧
    ∀ w', FseekArgs w w' →
      Calls a S.fseek w' (memStore (memStore m (0x417324 : BitVec 64) (memLoad m (word w 4 + 28) 32)) (slot w)
        (0x40206f : BitVec 64)) 0x40206f a.sought rs
  tell : ∀ v m rs, a.sought v m rs → Writable Img.image.code m (slot v) 8 ∧
    ∀ w, FileArgs v w → Calls a S.ftell w (memStore m (slot v) (0x402077 : BitVec 64)) 0x402077 a.told rs
  /-- `*file_size` and `fclose` (block 16). -/
  close : ∀ v m rs, a.told v m rs → Writable Img.image.code m (word v 13) 8 ∧ Writable Img.image.code m (slot v) 8 ∧
    ∀ w, FileArgs v w → Calls a S.fclose w (memStore (memStore m (word v 13) (word v 0)) (slot v) (0x402083 : BitVec 64))
      0x402083 a.closed rs
  reopen : ∀ v m rs, a.closed v m rs → Writable Img.image.code m (slot v) 8 ∧
    ∀ w, OpenArgs v w → Calls a S.open w (memStore m (slot v) (0x40208f : BitVec 64)) 0x40208f a.fd rs
  /-- `*fd` (block 18), and the "open failed" diagnostic (block 29). -/
  fdStore : ∀ v m rs, a.fd v m rs → Writable Img.image.code m (word v 15) 4
  fdFail : ∀ v m rs, a.fd v m rs → (word v 0).setWidth 32 = 0xffffffff → ∀ w, RegistersKeptBut [8,19] v w →
    Readable (memStore m (word v 15) (0xffffffff : BitVec 32)) 0x416fc0 8 ∧
    Writable Img.image.code (memStore m (word v 15) (0xffffffff : BitVec 32)) (slot w) 8 ∧
    ∀ w', FwriteArgs 0x41303c w (memStore m (word v 15) (0xffffffff : BitVec 32)) w' →
      Calls a S.fwrite w' (memStore (memStore m (word v 15) (0xffffffff : BitVec 32)) (slot w) (0x40216c : BitVec 64))
        0x40216c a.fdMsg rs
  fdMsg : MsgExit a a.fdMsg 0x402176
  /-- `__mmap` (block 19). -/
  map : ∀ v m rs, a.fd v m rs → (word v 0).setWidth 32 ≠ 0xffffffff → ∀ w,
    word w 8 = ((word v 0).setWidth 32).setWidth 64 → RegistersKeptBut [8,19] v w →
    Readable (memStore m (word v 15) ((word v 0).setWidth 32)) (word w 13) 8 ∧
    Writable Img.image.code (memStore m (word v 15) ((word v 0).setWidth 32)) (slot w) 8 ∧
    ∀ w', MmapArgs w (memStore m (word v 15) ((word v 0).setWidth 32)) w' →
      Calls a S.mmap w' (memStore (memStore m (word v 15) ((word v 0).setWidth 32)) (slot w) (0x4020b6 : BitVec 64))
        0x4020b6 a.mapped rs
  /-- `*data` (block 20), and the "mmap failed" diagnostic (block 27). -/
  dataStore : ∀ v m rs, a.mapped v m rs → Writable Img.image.code m (word v 14) 8
  mapFail : ∀ v m rs, a.mapped v m rs → word v 0 = -1 → ∀ w, RegistersKeptBut [19] v w →
    Readable (memStore m (word v 14) (-1 : BitVec 64)) 0x416fc0 8 ∧
    Writable Img.image.code (memStore m (word v 14) (-1 : BitVec 64)) (slot w) 8 ∧
    ∀ w', FwriteArgs 0x41304a w (memStore m (word v 14) (-1 : BitVec 64)) w' →
      Calls a S.fwrite w' (memStore (memStore m (word v 14) (-1 : BitVec 64)) (slot w) (0x402147 : BitVec 64))
        0x402147 a.mapMsg rs
  mapMsg : MsgExit a a.mapMsg 0x402151
  /-- `memory_map_weights` (block 21). -/
  weights : ∀ v m rs, a.mapped v m rs → word v 0 ≠ -1 → ∀ w, RegistersKeptBut [19] v w →
    Readable (memStore m (word v 14) (word v 0)) (word w 4 + 19) 1 ∧
    Readable (memStore m (word v 14) (word v 0)) (word w 4 + 8) 8 ∧
    Writable Img.image.code (memStore m (word v 14) (word v 0)) (slot w) 8 ∧
    ∀ w', WeightsArgs w (memStore m (word v 14) (word v 0)) w' →
      Calls a S.weights w' (memStore (memStore m (word v 14) (word v 0)) (slot w) (0x4020d8 : BitVec 64))
        0x4020d8 a.weighed rs
  /-- The epilogue (block 22). -/
  finish : ∀ v m rs, a.weighed v m rs →
    (∀ k ∈ [40,48,56,64,72,80,88], Readable m (word v 4 + BitVec.ofNat 64 k) 8) ∧
    (memLoad m (word v 4 + 88) 64).toNat < Memory.userLimit ∧ NoArmedTimer m ∧
    ∀ o, EpilogueOut v m o → a.final o rs

noncomputable def spec (S : Callees) : CallsSpec true where
  Ctx := Plan S
  pre a v m := a.caller.Holds v m ∧ Ready a
  size a := a.limit
  post a o rs := a.final o rs
  exit a tid u rs := a.exits tid u rs
  faultMap := some Img.instrs.knows
  fault K a tid u rs := a.faults K tid u rs

end ProvableZdr.Llama2c.ReadCheckpoint
