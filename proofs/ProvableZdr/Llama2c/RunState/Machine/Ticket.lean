import ProvableZdr.Llama2c.RunState.Machine.Annotated
import ProvableZdr.Llama2c.RunState.Machine.Aliases
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorFacts
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open LinuxUserProofs.VM Composition Composition.Concrete Composition.CallLegs Spec Mallocng
open Mallocng.ScratchDepth.Interior

/-- The caller stack identifies this particular field invocation through schedules, expiry and RET. -/
def invocation (ds : List Decision) (start : LinuxUserProofs.VM.State Img.image) (f : Field)
    (outer : Frames) : HeapInvocation := ⟨⟨ds, some f.bytes, f.pc⟩, start, f.frames outer⟩

theorem admitField {l ds start outer} (f : Field) (c : HeapCall)
    (pre : (callocSpec replyRule).pre c c.call.args start.machine.external)
    (ag : Agrees Img.instrs.lifting start)
    (run : Running start l.tid (Calloc.blk 0 Img.Fn.calloc.b0 c.call.args start.machine.external (f.frames outer)))
    (only : OnlyTask start.machine l.tid) (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (live : (Ladder.trace P l.initial ds).ending = .exhausted) (state : atPrefix l ds = start.machine)
    (openCall : OpenHeapCall l ⟨ds,some f.bytes,f.pc⟩ ds)
    (high : (reg (atPrefix l ds) .rsp).toNat + 8 < 2^64) :
    (invocation ds start f outer).Live l ds start ∧ AllocatorMprotectAnon l ds start (f.frames outer) ∧
    NativeReturn l ds start (f.frames outer) (callocSpec replyRule) c := by
  have enters := Calloc.enter0 c.call.args start.machine.external (f.frames outer)
  have facts := calloc_interiorFacts replyRule l ds start (f.frames outer) c _ _ pre enters ag run only floor sockets zombies
  exact ⟨⟨.entryState live state,openCall,facts.1,high⟩,facts.2,
    calloc_nativeReturn replyRule l ds start (f.frames outer) c _ _ pre enters ag run only floor sockets zombies⟩

/-- At the indexed native pop, close just this field's ticket. The physical ledger
    and the heap history advance together using the pointer observed in RAX. -/
theorem sealField {l row ds start source x i y active waiting ns k}
    (f : Field) (outer : Frames) (c : HeapCall) (out : Out) {rs}
    (logged : (atDecision source x (.run i) y (invocation ds start f outer)).Physical l →
      InvocationLedger l row (source ++ [.run i]) y active
      (⟨invocation ds start f outer,source,x,.run i,y⟩ :: waiting))
    (post : (callocSpec replyRule).post c out rs)
    (count : (word c.call.args 7).toNat = f.elements) (width : (word c.call.args 6).toNat = f.width)
    (saved : c.call.ret = f.pc) (env : c.E = heapEnv l)
    (input : c.call.mem = (atPrefix l ds).external) (sp : c.call.rsp = reg (atPrefix l ds) .rsp)
    (ag : Agrees Img.instrs.lifting y)
    (run : Running y l.tid (block (f.label+1) f.afterBody out.values out.store outer))
    (ex : (Ladder.trace P l.initial (source ++ [.run i])).ending = .exhausted)
    (state : atPrefix l (source ++ [.run i]) = y.machine)
    (store : out.store = (atPrefix l (source ++ [.run i])).external)
    (heap : HeapAt l ds c.H) (history : Receipts l ds c.H ns k) :
    let finish := source ++ [.run i]
    InvocationLedger l row finish y active waiting ∧ ReturnedCall l ds finish (some f.bytes) ∧
      ∃ J, HeapAt l finish J ∧ Receipts l finish J (f.bytes :: ns) k ∧
        HeapPost c out J callocScratch (some f.bytes) ∧ BytesKept c.call.mem out.store c.H.allocs ∧
        J.allocs = (if word out.values 0 = 0 then c.H.allocs else (word out.values 0,f.bytes)::c.H.allocs) ∧
        (word out.values 0 ≠ 0 → Readable out.store (word out.values 0) f.bytes ∧
          Writable c.E.code out.store (word out.values 0) f.bytes) := by
  obtain ⟨_, J, returned, kept, allocs, access⟩ := callocResult post count width
  rw [count,width] at returned
  have charged : HeapPost c out J callocScratch (some f.bytes) := returned
  obtain ⟨rax, rsp, pc⟩ := callerRegisters f ag run
  rw [← state] at rax rsp pc
  let r : InvocationReturn := ⟨invocation ds start f outer,source,x,.run i,y⟩
  have physical : r.Physical l := by
    refine ⟨⟨⟨_,ex,rfl⟩,state ▸ run.current,state ▸ run.user,pc⟩,?_,?_⟩
    · change reg (atPrefix l (source ++ [.run i])) .rsp = reg (atPrefix l ds) .rsp + 8
      rw [← rsp,charged.returns.2.1,sp]
    · change (Machine.ThreadContext.capture (atPrefix l (source ++ [.run i]))).RIP = memLoad (atPrefix l ds).external (reg (atPrefix l ds) .rsp) 64
      rw [pc,←sp,←input]
      exact saved.symm
  obtain ⟨receipt, rest⟩ := (logged physical).seal (r:=r) physical
  have after := heapAtAnnotatedPop heap receipt store rax (env ▸ charged.inv) charged.dataBase charged.charge
  exact ⟨rest,receipt,J,after,history.fixed receipt heap.inv after.inv (rax ▸ charged.charge),
    charged,kept,allocs,access⟩

end ProvableZdr.Llama2c.RunState.Machine
