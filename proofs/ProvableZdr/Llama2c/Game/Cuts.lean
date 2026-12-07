import ProvableZdr.Llama2c.Game.Segment
import ProvableZdr.Spec.Gate.Statements

namespace ProvableZdr.Llama2c.Composition

open LinuxUser LinuxUserPrelude ProvableZdr.Spec ProvableZdr.Spec.Llama2c

def cfg : Llama2cConfig := ⟨107096⟩

theorem elf_size : Gate.engineElf.size = cfg.elfSize := by decide +kernel

/-- All cuts refer to this particular loaded child and the same pipe and file IDs. -/
structure Launch where
  initial : KernelState
  tid : Tid
  launch : Loader.Launch
  limits : ResourceLimits
  body : List UInt8
  sys : List UInt8
  user : List UInt8
  ports : Ports
  ok : LaunchFor Gate.engineElf initial tid launch limits body sys user ports

def Reached (l : Launch) (s : KernelState) : Prop :=
  ∃ ds : List Decision, (Ladder.trace P l.initial ds).ending = .exhausted ∧
    (Ladder.trace P l.initial ds).state = s

structure AtPC (l : Launch) (s : KernelState) (pc : BitVec 64) : Prop where
  reached : Reached l s
  current : s.external.current = some l.tid
  user : ∃ t, s.external.task? l.tid = some t ∧ t.phase = .user
  rip : (Machine.ThreadContext.capture s).RIP = pc

def reg (s : KernelState) (r : X86.Syntax.Reg) := (Machine.ThreadContext.capture s).get r

/-- The linked stack and .bss words are read through the actual page table. -/
def Word (s : KernelState) (addr : BitVec 64) (width value : Nat) : Prop :=
  ∃ space, s.external.currentSpace? = some space ∧
    (space.readPrefix s.external.backing .read addr.toNat width).bytes =
      (List.range width).map (fun i => UInt8.ofNat (value / 256^i))

inductive Cut where
  | elf | main | parsed | checkpoint | weights | weightsBack | checkpointBack | state
  | transformerBack | tokenizer | tokenizerBack | sampler | samplerBack | chat | chatBack | freeSampler | samplerFreed
  | freeTokenizer | tokenizerFreed | freeTransformer | transformerFreed | mainBack | exit
  deriving DecidableEq

def Cut.pc : Cut → BitVec 64
  | .elf => 0x40141e | .main => 0x401090 | .parsed => 0x401189
  | .checkpoint => 0x401f60 | .weights => 0x401aa0 | .weightsBack => 0x4020d8
  | .checkpointBack => 0x4021c8 | .state => 0x401570 | .transformerBack => 0x4011f7
  | .tokenizer => 0x4041e0 | .sampler => 0x40639d
  | .freeSampler => 0x406127 | .freeTokenizer => 0x404530 | .freeTransformer => 0x4021e0
  | .exit => 0x401040
  | .tokenizerBack => 0x401220 | .samplerBack => 0x401240 | .chat => 0x405500
  | .chatBack => 0x401293 | .samplerFreed => 0x40129d | .tokenizerFreed => 0x4012a5
  | .transformerFreed => 0x4012ad | .mainBack => 0x405ef3

/-- The parser stores binary32 top-p and temperature on main's stack. The
    transformer supplies the sequence and vocabulary dimensions used by the next calls. -/
def Cut.layout (cut : Cut) (l : Launch) (s : KernelState) : Prop :=
  let sp := reg s .rsp
  match cut with
  | .elf => s = l.initial
  | .main => reg s .rdi = 12 ∧ Word s sp 8 0x405ef3
  | .parsed => reg s .r13 = 1 ∧ (reg s .r12).setWidth 32 = 512 ∧
      Word s sp 4 0x3f666666 ∧ Word s (sp+4) 4 0
  | .checkpoint => Word s sp 8 0x4021c8
  | .weights => Word s sp 8 0x4020d8
  | .state => Word s sp 8 0x4011f7
  | .transformerBack => Word s (sp+104) 4 4096 ∧ Word s (sp+100) 4 32000
  | .tokenizerBack => Word s (sp+100) 4 32000 ∧ reg s .r13 = 1
  | .chat => reg s .r9 = 512 ∧ Word s sp 8 0x401293
  | .tokenizer => Word s sp 8 0x401220 ∧ (reg s .rdx).setWidth 32 = 32000
  | .sampler => Word s sp 8 0x401240 ∧ reg s .rdi = 256000
  | .freeSampler => Word s sp 8 0x40129d
  | .freeTokenizer => Word s sp 8 0x4012a5
  | .freeTransformer => Word s sp 8 0x4012ad
  | .mainBack => reg s .rax = 0
  | .exit => reg s .rdi = 0 ∧ Word s sp 8 0x405efa
  | _ => True

def At (l : Launch) (c : Cut) (s : KernelState) : Prop :=
  AtPC l s c.pc ∧ c.layout l s ∧ Safe l.initial s l.tid l.ports

/-- The physical page census used in the R35 request bound. -/
def dataPages (space : AddressSpace) : Nat :=
  space.regions.foldl (fun total _ r =>
    if r.permissions.write = true ∧ r.growsDown = false then total + r.pageCount else total) 0

def needPages (bytes : Nat) : Nat :=
  if 131052 ≤ bytes then (bytes + 20 + 4095) / 4096 + 2 else if bytes ≤ 57 then 24 else 264

/-- Projection of the R35 heap at a particular execution prefix. Charged
    heap pages include retired charges ('spent') as well as current regions. -/
structure Account where
  dataBase : Nat
  dataPages : Nat

abbrev Accounts := Launch → List Decision → Account → Prop

/-- The reached allocation's own account, including its in-flight product.
    The physical page census is a lower bound on this account. -/
def HeapRoom (accounts : Accounts) (l : Launch) : Prop :=
  ∀ ds : List Decision, let tr := Ladder.trace P l.initial ds
    tr.ending = .exhausted → ∀ pc, AtPC l tr.state pc → (pc = 0x40639d ∨ pc = 0x406040) →
    let n := if pc = 0x406040 then (reg tr.state .rdi).toNat * (reg tr.state .rsi).toNat
             else (reg tr.state .rdi).toNat
    n ≤ 9223372036854771710 → (∃ h, accounts l ds h) ∧ ∀ h, accounts l ds h → ∀ space proc lim, tr.state.external.currentSpace? = some space →
      tr.state.external.currentProcess? = some proc → proc.limits[RLIMIT_DATA]? = some lim →
      dataPages space ≤ h.dataBase + h.dataPages ∧
        h.dataBase + h.dataPages + needPages n ≤ lim.soft.toNat / BackingStore.pageSize

/-- At the actual shutdown entry, musl reads the loader callback, weak GOT,
    exit lock, TLS TID, and completion flag. The lock is clear on entry to exit. -/
def ShutdownWords (l : Launch) : Prop :=
  ∀ s, AtPC l s 0x401040 → Word s 0x416fa8 8 0x4014d0 ∧ Word s 0x416fe0 8 0 ∧
    Word s 0x417328 4 0 ∧ Word s 0x4180a8 4 l.tid.val ∧
    (∃ byte : UInt8, Word s 0x417320 1 byte.toNat)

end ProvableZdr.Llama2c.Composition
