import ProvableZdr.Llama2c.Game.TtyEntry
import ProvableZdr.Llama2c.Basic.Release
import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Mallocng.Contracts
import ProvableZdr.Mallocng.SyscallRecords
import ProvableZdr.Llama2c.Basic.Boundary

namespace ProvableZdr.Llama2c

open LinuxUser LinuxUserProofs LinuxUserProofs.VM X86Proofs X86Proofs.VM
open Spec.Llama2c

/-- Rule passed to syscall-bearing subcontracts. The entry proof identifies the caller with
the original task using the single-task invariant. Path checks use the machine before the reply. -/
def replyRule (r : KernelState × Decision) : Prop :=
  ∀ p ∈ callAt r.1 r.2, r.1.external.current = some p.2.tid ∧ TtyCallOk p.2.tid r.1 p.2

/-- The frozen release rule accepts all allocator replies at any entry task. -/
theorem heapReplyRule (entry : Option Tid) : Mallocng.HeapRuleAt entry replyRule := by
  intro r witness p hp
  obtain ⟨s,d⟩ := r
  cases d <;> simp only [callAt, List.not_mem_nil] at hp
  rename_i answers
  cases record : Ladder.completedSyscall Spec.P s answers with
  | none => simp [record] at hp
  | some call =>
    simp [record] at hp
    subst p
    have actual := witness.record record
    exact ⟨actual.1, actual.2.1⟩

structure PureSpec where
  spec : FnSpec KernelData
  bound : spec.Ctx → Nat

def PureSpec.holds (spec : PureSpec) (img : Image KernelData) (sym : Sym) : Prop :=
  SatisfiesWithin img sym spec.spec spec.bound

/--  supplies the contracts at its public call sites. The FILE state and its
relationship with heap allocations can occur in the activation of each specification. -/
structure StdioSpecs where
  pureFn : Sym → PureSpec
  ioFn : Sym → CallsSpec true

structure StdioContracts (img : Image KernelData) (s : StdioSpecs) : Prop where
  pure : ∀ f ∈ ["atof", "atoi", "bsearch", "qsort", "memcpy", "memset", "strcmp", "strcpy",
      "strlen", "sprintf", "sscanf"], (s.pureFn f).holds img f
  io : ∀ f ∈ ["fopen", "fread", "fseek", "ftell", "fclose", "fgets", "fprintf", "fwrite",
      "printf", "fflush", "putchar", "__stdio_exit"], SatisfiesCalls img f (s.ioFn f)

/-- The concrete boundary supplied by the allocator and FILE workstreams.

The launch clause fixes the empty abstract mallocng state and the stable FILE state at the first
instruction.  Its result is the same `L2Inv` used by the entry game, with the allocator's
`HeapInv` and stdio's `StdioInv` exposed instead of hidden in an abstract callback record. -/
structure BoundaryContracts (img : Image KernelData) : Prop where
  heap : Mallocng.HeapContracts img replyRule
  heapAtLaunch : HeapAtLaunch img
  initial : ∀ {initial tid launch input body sys user tty ckpt tok},
    L2LaunchFor elfBytes initial tid launch input body sys user tty ckpt tok →
    InitialBoundary img initial tid sys user tty ckpt tok

/-- The other callable interfaces. Inlined computation and dead branches are proved at their
owning block. The private ELF function at 0x404c80 is the non-greedy sampler. -/
structure RunqSpecs where
  libm : Sym → PureSpec
  compute : Sym → PureSpec
  control : Sym → CallsSpec true
  stdio : StdioSpecs

/-- The entry proof consumes these contracts for the same image and the same specifications. -/
structure FunctionContracts (img : Image KernelData) (s : RunqSpecs) : Prop where
  boundary : BoundaryContracts img
  stdio : StdioContracts img s.stdio
  shutdown : SatisfiesCalls img "exit" (s.control "exit")
  libm : ∀ f ∈ ["sqrtf", "__sindf", "__cosdf", "expf", "floor", "roundf", "scalbn",
      "__rem_pio2f", "sincosf", "powf"], (s.libm f).holds img f
  compute : ∀ f ∈ ["quantize", "matmul", "forward"], (s.compute f).holds img f
  control : ∀ f ∈ ["main", "malloc_run_state", "free_run_state", "memory_map_weights",
      "read_checkpoint", "build_transformer", "free_transformer", "build_tokenizer",
      "free_tokenizer", "encode", "chat"], SatisfiesCalls img f (s.control f)

/-- Per-function hypotheses together with the remaining startup/composition obligation.
The latter must construct a one-step game for this ELF from the same callee contracts. -/
structure L2Contracts (img : Image KernelData) (s : RunqSpecs) : Prop extends FunctionContracts img s where
  entry : FunctionContracts img s →
    ∀ {initial tid launch input body sys user tty ckpt tok},
      L2LaunchFor elfBytes initial tid launch input body sys user tty ckpt tok →
      Nonempty (EntryGame initial tid tty ckpt tok)

end ProvableZdr.Llama2c
