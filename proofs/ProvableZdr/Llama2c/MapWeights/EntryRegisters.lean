import ProvableZdr.Llama2c.MapWeights.MallocReturn
import ProvableZdr.Llama2c.CallLegs.Shutdown

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img

/-- The VM at an actual mapper malloc entry has the native request register,
    the child's RSP and the return address written by this call block. -/
theorem Allocation.entryRegisters {a : Allocation} {v w m s l entry x t}
    (args : Allocation.Args a v w) (room : Allocation.Room a v m) (size : a.ReleaseSize v)
    (entered : Thread.enterFn image "malloc" w (a.pushed v m) (a.frames s) = some t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (live : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = x.machine)
    (rd : Readable (a.pushed v m) (word w 4) 8)
    (top : (word w 4).toNat + 8 ≤ AddressSpace.userAddressLimit) :
    AtPC l (atPrefix l entry) 0x40639d ∧ (reg x.machine .rdi).toNat = a.bytes ∧
      (a.child v w m).rsp = reg (atPrefix l entry) .rsp ∧ (a.child v w m).mem = (atPrefix l entry).external ∧
      Composition.Word (atPrefix l entry) (reg (atPrefix l entry) .rsp) 8 a.retPC.toNat := by
  have fn := Musl.Stdio.FileHeap.publicLookup false
  change image.func "malloc" = some (Fn.malloc.ir place_malloc) at fn
  rw [Thread.enterFn_of_func fn] at entered
  cases entered
  have rel := ScratchDepth.Interior.running_relation ag run
  obtain ⟨e,found,rip⟩ := rel.boundary.rip
  have linked : image.entry "malloc" = some ⟨Fn.malloc.fn,place_malloc⟩ := rfl
  change image.entry "malloc" = some e at found
  cases Option.some.inj (found.symm.trans linked)
  have sp := (rel.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Fn.malloc.live 0); decide +kernel)).2
  have arg := (rel.boundary.at_knows 7 7 (by change (7,7) ∈ entryMap (Fn.malloc.live 0); decide +kernel)).2
  have stack : word w 4 = reg x.machine .rsp := congrArg (Value.get 64) sp
  have request : word w 7 = reg x.machine .rdi := congrArg (Value.get 64) arg
  have mem : a.pushed v m = x.machine.external := rel.store
  have loaded : memLoad x.machine.external (word w 4) (8*8) = a.retPC := mem ▸ Allocation.savedPC room args
  have read : Readable x.machine.external (word w 4) 8 := mem ▸ rd
  obtain ⟨space,selected⟩ : ∃ space, x.machine.external.currentSpace? = some space := by
    cases eq : x.machine.external.currentSpace? with
    | some space => exact ⟨space,rfl⟩
    | none =>
      obtain ⟨mp,hit,_⟩ := read.2 0 (by decide)
      simp only [Memory.space,eq,Option.getD_none] at hit
      contradiction
  have bytes := CallLegs.wordOfLoad selected read top
  rw [loaded] at bytes
  rw [state]
  refine ⟨⟨⟨entry,live,state⟩,run.current,run.user,rip⟩,?_,stack,mem,stack ▸ bytes⟩
  exact (congrArg BitVec.toNat (request.symm.trans args.bytes)).trans (Allocation.requestNat size)

/-- The physical successor in the first-return continuation supplies the
    task admission for the mapper running on the returned native store. -/
theorem Allocation.taskAtReturn {a : Allocation} {o : X86Proofs.CFG.Output Value KernelData Reg.count} {s y tid}
    (ag : Agrees instrs.lifting y)
    (run : Running y tid (block (a.callLabel+1) a.resumeBody o.values o.store s))
    (only : OnlyTask y.machine tid) : CallsTaskEntry o.store tid := by
  have stores : o.store = y.machine.external := (ScratchDepth.Interior.running_relation ag run).store
  rw [stores]
  exact ⟨run.current,only⟩

end ProvableZdr.Llama2c.MapWeights
