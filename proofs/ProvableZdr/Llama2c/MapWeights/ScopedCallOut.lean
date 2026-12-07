import ProvableZdr.Llama2c.MapWeights.Live
import ProvableZdr.Llama2c.MapWeights.Scope
import ProvableZdr.Llama2c.MapWeights.EntryRegisters

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng ScratchDepth Interior Img

/-- Follow a reached mapper malloc and deliver its native result and paid
    receipt for the same physical return to the next mapper block. -/
theorem Allocation.scopedCallOut {p : Plan} {g : List Grant} {H v m w l ds entry start s t row b after}
    (a : Allocation) (r : Ready p) (lv : MapWeights.Live p g H m) (tid : p.tid = l.tid)
    (siteRoom : a.Room v m) (request : a.ReleaseSize v)
    (pieces : ∀ x∈a.writes v++[(word v 4-8,8)], Piece p g x)
    (siteSP : word v 4=p.outer.rsp-136) (fs : word v 53=p.tp) (df : v[22].get 1=0)
    (order : g.map Grant.alloc ++ a :: after = Allocation.all)
    (args : a.Args v w) (callee : a.CalleeAt v m w)
    (F : CallerFrame l instrs (RowStop l .weights row)) (held : F.holds start)
    (enter : Thread.enterFn image "malloc" w (a.pushed v m)
      (a.frames s) = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (top : (word w 4).toNat + 8 ≤ AddressSpace.userAddressLimit)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = start.machine)
    (heap : HeapAt l entry H) (env : p.env = heapEnv l)
    (prior : MapperPops l ds entry (g.map (fun e => e.alloc.bytes))) (closed : heapCallsClosed l entry)
    (initial : PageAllowance l ds (Budget.need 1264)) (imageBound : (firstHeap l).dataBase ≤ 3)
    (limit : CurrentDataLimit (atPrefix l entry).external) (time : F.expiryBudget ≤ b)
    (next : ∀ {finish y o rs J}, (Ladder.trace P l.initial finish).ending = .exhausted →
      atPrefix l finish = y.machine → F.holds y → Agrees instrs.lifting y →
      Running y l.tid (block (a.callLabel+1) a.resumeBody o.values o.store s) →
      OnlyTask y.machine l.tid → CallOut p g H a v m w o rs J →
      HeapAt l finish J → MapperPops l ds finish (g.map (fun e => e.alloc.bytes) ++ [a.bytes]) → heapCallsClosed l finish →
      IndexedToCut l .weightsBack (RowStop l .weights row) finish y.machine b) :
    IndexedToCut l .weightsBack (RowStop l .weights row) entry start.machine
      (b + (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1)) := by
  let c : HeapCall := ⟨a.child v w m,p.env,H,p.tp,callKeep p⟩
  have admission := mallocAdmission r lv a v siteRoom request pieces siteSP fs df order args callee
  have pre : (mallocSpec replyRule).pre c w (a.pushed v m) := admission.1
  have rd := pre.1.ret.1
  obtain ⟨pc,size,sp,mem,wordAt⟩ := Allocation.entryRegisters args siteRoom request enter ag run ex state rd top
  have store : a.pushed v m = start.machine.external := state ▸ mem
  have room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64 := by
    rw [←sp]
    exact Nat.lt_of_le_of_lt rd.1 (by decide)
  have schedule : g.map (fun e => e.alloc.bytes) ++ a.bytes :: after.map Allocation.bytes = Concrete.weights := by
    have eq := congrArg (List.map Allocation.bytes) order
    simpa only [List.map_append,List.map_map,List.map_cons,Function.comp_def] using
      eq.trans (by decide : Allocation.all.map Allocation.bytes = Concrete.weights)
  apply a.scopedMalloc (c := c) (remaining := after.map Allocation.bytes) F held (store ▸ pre) (store ▸ enter)
    ag run only floor sockets zombies ex state room size heap env prior closed initial schedule imageBound limit
    pc wordAt (Allocation.savedPC siteRoom args) sp mem
    ((congrArg BitVec.toNat args.bytes).trans (Allocation.requestNat (a := a) request)) time
  intro now x acc u o i y J inside replies running ret trace post kept outcome go held' agree back alone finish heap' paid shut
  obtain ⟨live,atNow⟩ := inside.physical
  have step := (step_next go).1
  rw [←atNow] at step
  obtain ⟨ex',state'⟩ := rowPrefixNext live step
  refine next (rs := acc) ex' state' held' agree back alone ?_ heap' paid shut
  apply admission.2 o acc J trace post kept
  · rcases outcome with ⟨null,old⟩ | ⟨nz,fresh,_⟩
    · simpa only [ite_eq_left null] using old
    · rw [ite_eq_right nz]
      exact fresh
  · intro nz
    rcases outcome with ⟨null,_⟩ | ⟨_,_,rd,wr⟩
    · exact (nz null).elim
    · exact ⟨rd,wr⟩
  · exact a.taskAtReturn agree (tid ▸ back) (tid ▸ alone)

end ProvableZdr.Llama2c.MapWeights
