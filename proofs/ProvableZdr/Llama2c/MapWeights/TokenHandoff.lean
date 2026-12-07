import ProvableZdr.Llama2c.MapWeights.FatalStore
import ProvableZdr.Llama2c.MapWeights.TokenContinuation

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Exit Mallocng Img.Fn.memory_map_weights

namespace FaultExit

/-- Kernel facts supplied by the mapper's caller at the actual store. -/
structure StoreInputs (l : Launch) (b : Nat) (x : State Img.image) : Prop where
  quiet : LinuxUserProofs.VM.Quiet x.machine.external
  process : ∀ task, x.machine.external.task? l.tid = some task → task.process = l.tid.toProcessId
  sockets : ∀ id, x.machine.external.socket? id = none
  budget : 5 + armedCount x.machine.external ≤ b

theorem StoreInputs.ofKernel {l x b} (kernel : KernelFacts l x.machine)
    (room : 5 + armedCount l.initial.external ≤ b) : StoreInputs l b x :=
  ⟨kernel.quiet,kernel.taskProcess,kernel.socketAbsent,
    Nat.le_trans (Nat.add_le_add_left kernel.armedBound 5) room⟩

/-- Apply the same terminal continuation at any mapper store. Both the game
    and the site coverage start at its actual reached state and prefix. -/
theorem StoreInputs.indexed {l x b q t} (h : StoreInputs l b x) {dest : Cut}
    {stop : KernelState → Prop} (physical : atPrefix l q = x.machine)
    (safe : Spec.Llama2c.Safe l.initial x.machine l.tid l.ports) (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid) (cursor : StoreCursor l t) :
    IndexedToCut l dest stop q x.machine b := by
  have point : StoreState l x := ⟨safe,ag,only,h.quiet,h.process,h.sockets,t,run,cursor⟩
  obtain ⟨game,sites⟩ := finishStore point stop
  have rooted : SiteTrace l (atPrefix l q) := physical ▸ sites
  exact ⟨game.weaken h.budget,fun _ valid => .inl (rooted.factAfter valid)⟩

end FaultExit

/-- From the exact RET of the first 16-byte malloc, either enter the
    524,288,000-byte embedding malloc or finish the real fatal-store path. -/
theorem AtTokens.toEmbedding {p v m w o rs H l s row ds q x b}
    (F : CallerFrame l Img.instrs (RowStop l .weights row)) (at_ : AtTokens p v m)
    (r : Ready p) (tid : p.tid = l.tid) (env : p.env = heapEnv l)
    (out : CallOut p [] p.initial (.descriptor .tokens) v m w o rs H)
    (ex : (Ladder.trace Spec.P l.initial q).ending = .exhausted) (state : atPrefix l q = x.machine)
    (held : F.holds x) (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid (block 3 (b3 π) o.values o.store s)) (only : OnlyTask x.machine l.tid)
    (heap : HeapAt l q H) (paid : MapperPops l ds q [16]) (closed : heapCallsClosed l q)
    (room : F.expiryBudget ≤ b)
    (store : ∀ {at_ y}, (Ladder.trace Spec.P l.initial at_).ending = .exhausted →
      atPrefix l at_ = y.machine → F.holds y → FaultExit.StoreInputs l b y)
    (embed : ∀ {q y v m w t}, EmbeddingEntry F p ⟨.descriptor .tokens,word o.values 0,rs⟩ H s ds q y v m w t →
      IndexedToCut l .weightsBack (RowStop l .weights row) q y.machine b) :
    IndexedToCut l .weightsBack (RowStop l .weights row) q x.machine (b+25) := by
  apply at_.toEmbeddingOrStore F r tid env out ex state held ag run only heap paid closed room embed
  intro q y t valid physical held agree runs alone cursor
  exact (store valid physical held).indexed physical (F.safe held) agree runs alone cursor

end ProvableZdr.Llama2c.MapWeights
