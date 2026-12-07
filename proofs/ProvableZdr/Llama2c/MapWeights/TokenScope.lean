import ProvableZdr.Llama2c.MapWeights.Scope
import ProvableZdr.Llama2c.MapWeights.TokenReturn

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng ScratchDepth Interior Img

/-- The descriptor malloc at 0x401b0e hands the same paid physical prefix
    and native CallOut to its mapper continuation. -/
theorem AtTokens.scoped {p v m w l ds entry start s t row b}
    (at_ : AtTokens p v m) (r : Ready p) (tid : p.tid = l.tid)
    (args : Allocation.Args (.descriptor .tokens) v w)
    (callee : Allocation.CalleeAt (.descriptor .tokens) v m w)
    (F : CallerFrame l instrs (RowStop l .weights row)) (held : F.holds start)
    (enter : Thread.enterFn image "malloc" w ((Allocation.descriptor .tokens).pushed v m)
      ((Allocation.descriptor .tokens).frames s) = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (top : (word w 4).toNat + 8 ≤ AddressSpace.userAddressLimit)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = start.machine)
    (heap : HeapAt l entry p.initial) (env : p.env = heapEnv l)
    (prior : MapperPops l ds entry []) (closed : heapCallsClosed l entry)
    (initial : PageAllowance l ds (Budget.need 1264)) (imageBound : (firstHeap l).dataBase ≤ 3)
    (limit : CurrentDataLimit (atPrefix l entry).external) (time : F.expiryBudget ≤ b)
    (next : ∀ {finish y o rs J}, (Ladder.trace P l.initial finish).ending = .exhausted →
      atPrefix l finish = y.machine → F.holds y → Agrees instrs.lifting y →
      Running y l.tid (block 3 (Fn.memory_map_weights.b3 π) o.values o.store s) →
      OnlyTask y.machine l.tid → CallOut p [] p.initial (.descriptor .tokens) v m w o rs J →
      HeapAt l finish J → MapperPops l ds finish [16] → heapCallsClosed l finish →
      IndexedToCut l .weightsBack (RowStop l .weights row) finish y.machine b) :
    IndexedToCut l .weightsBack (RowStop l .weights row) entry start.machine
      (b + (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1)) := by
  let a := Allocation.descriptor .tokens
  let c : HeapCall := ⟨a.child v w m,p.env,p.initial,p.tp,callKeep p⟩
  have pre : (mallocSpec replyRule).pre c w (a.pushed v m) := (at_.mallocAdmission r args callee).1
  have rd := pre.1.ret.1
  obtain ⟨pc,size,sp,mem,wordAt⟩ := Allocation.entryRegisters args (at_.callRoom r) trivial enter ag run ex state rd top
  have store : a.pushed v m = start.machine.external := state ▸ mem
  have room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64 := by
    rw [←sp]
    exact Nat.lt_of_le_of_lt rd.1 (by decide)
  apply a.scopedMalloc (c := c) (remaining := Concrete.weights.tail) F held (store ▸ pre) (store ▸ enter)
    ag run only floor sockets zombies ex state room size heap env prior closed initial rfl imageBound limit
    pc wordAt (Allocation.savedPC (at_.callRoom r) args) sp mem
    ((congrArg BitVec.toNat args.bytes).trans (Allocation.requestNat (a := a) trivial)) time
  intro now x acc u o i y J inside replies running ret trace post kept outcome go held' agree back alone finish heap' paid shut
  obtain ⟨live,atNow⟩ := inside.physical
  have step := (step_next go).1
  rw [←atNow] at step
  obtain ⟨ex',state'⟩ := rowPrefixNext live step
  exact next ex' state' held' agree back alone (at_.physicalCallOut r args callee trace post kept outcome agree
    (tid ▸ back) (tid ▸ alone)) heap' paid shut

end ProvableZdr.Llama2c.MapWeights
