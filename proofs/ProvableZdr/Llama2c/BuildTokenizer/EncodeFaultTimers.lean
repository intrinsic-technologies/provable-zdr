import ProvableZdr.Llama2c.BuildTokenizer.EncodeFault
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.encode

/-- The registers and fault witness belong to the reached store. The timer
    history starts after the last successful user instruction. -/
def TimedFaultEnd (K : Knows) (tid : Tid) (pc : BitVec 64) (reg : Nat)
    (stack : Frames) (mem : KernelData) (u : Thread KernelData) : Prop :=
  TimersExpired mem u.cursor.store ∧ FaultEnd tid pc reg stack u.cursor.store u (K := K)

/-- Certify the fault on the same thread and store carrying the observed timer history. -/
def CertifyAfterTimers (K : Knows) (tid : Tid) (pc : BitVec 64) (reg : Nat) (mem : KernelData) :=
  ∀ u, TimersExpired mem u.cursor.store → FaultAt pc reg u → CallsTaskEntry u.cursor.store tid →
    Nonempty (StoreFaultThread K Img.image tid u)

private theorem timedSegment {K : Knows} {L : Lifting Img.image K} {α : Type} {tid b body v m s pc reg n u mem}
    (obs : KernelState → Decision → List α) (base : List α)
    (located : (ir Img.place_encode).blocks b=some (body Img.place_encode))
    (path : StepsN Img.image n (block b body v m s) u) (endMem : u.cursor.store=mem) (stack : u.stack=s)
    (hole : (Memory.space mem).mappingAt? 0=none) (task : CallsTaskEntry mem tid)
    (site : ∀ k : KernelData, (Memory.space k).mappingAt? 0=none → FaultAt pc reg (u.withStore k))
    (cert : CertifyAfterTimers K tid pc reg mem) :
    CallsSegment L tid obs (fun a t => a=base ∧ TimedFaultEnd K tid pc reg s mem t) n base (block b body v m s) := by
  apply CallsInvariant.steps (b:=0) (fun loc => loc "encode" _ b _ encodeFn located) path
  apply Musl.Stdio.CallReturn.afterExpiries
  intro k elapsed
  rw [endMem] at elapsed
  have space : Memory.space k=Memory.space mem := congrArg (·.getD {}) elapsed.memory.1
  have last := site k (space ▸ hole)
  exact ⟨rfl,elapsed,last,rfl,stack,cert _ elapsed last (task.of_tasks elapsed.memory.2.2.1 elapsed.memory.2.2.2)⟩

/-- The indexed vocabulary load succeeds before the null sorted-table store. -/
theorem sortedFaultGameWithTimers {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (v : Regs) (m : KernelData) (s : Frames)
    (zero : word v 2=0) (src : Readable m (word v 6+(word v 0 <<< 3)) 8)
    (hole : (Memory.space m).mappingAt? 0=none) (task : CallsTaskEntry m tid)
    (cert : CertifyAfterTimers K tid 0x404a04 2 m) :
    CallsSegment L tid obs (fun a u => a=base ∧ TimedFaultEnd K tid 0x404a04 2 s m u) 1 base (block 48 b48 v m s) := by
  obtain ⟨u,path,mem,stack,site⟩ := sortedFaultWithStore v m s zero src
  exact timedSegment obs base rfl path mem stack hole task site cert

/-- The BOS count write survives the terminal store fault and subsequent timer expiries. -/
theorem bosFaultGameWithTimers {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (v : Regs) (m : KernelData) (s : Frames)
    (zero : word v 5=0) (count : Writable Img.image.code m (word v 14) 4)
    (hole : (Memory.space m).mappingAt? 0=none) (task : CallsTaskEntry m tid)
    (cert : CertifyAfterTimers K tid 0x404817 5 (memStore m (word v 14) (1:BitVec 32))) :
    CallsSegment L tid obs (fun a u => a=base ∧ TimedFaultEnd K tid 0x404817 5 s
      (memStore m (word v 14) (1:BitVec 32)) u) 1 base (block 22 b22 v m s) := by
  obtain ⟨u,path,mem,stack,site⟩ := bosFaultWithStore v m s zero count
  have kept := KeptBytes.store m (word v 14) (1:BitVec 32)
  obtain ⟨_,eq⟩ := kept.eq
  exact timedSegment obs base rfl path mem stack (kept.space ▸ hole) (eq ▸ task.of_tasks rfl rfl) site cert

/-- Scratch allocation failure faults on the first byte store without advancing the user thread. -/
theorem scratchFaultGameWithTimers {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (v : Regs) (m : KernelData) (s : Frames)
    (zero : word v 2=0) (hole : (Memory.space m).mappingAt? 0=none) (task : CallsTaskEntry m tid)
    (cert : CertifyAfterTimers K tid 0x4048fe 2 m) :
    CallsSegment L tid obs (fun a u => a=base ∧ TimedFaultEnd K tid 0x4048fe 2 s m u) 0 base (block 35 b35 v m s) :=
  timedSegment obs base rfl (.zero _) rfl rfl hole task (fun k h => scratchFault v k s zero h) cert

end ProvableZdr.Llama2c.BuildTokenizer.Encode
