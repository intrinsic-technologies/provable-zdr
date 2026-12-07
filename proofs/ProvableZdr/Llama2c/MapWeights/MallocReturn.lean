import ProvableZdr.Mallocng.ScratchDepth.Interior.TightMallocRestart
import ProvableZdr.Llama2c.MapWeights.MallocGame
import ProvableZdr.Llama2c.MapWeights.PhysicalPop

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img

theorem Allocation.returnBlock {a : Allocation} {s o J depth req} {c : HeapCall}
    (post : HeapPost c o J depth req) (saved : c.call.ret = a.retPC) :
    Thread.ret image (a.frames s) o = .next (block (a.callLabel+1) a.resumeBody o.values o.store s) := by
  have tag := post.returns.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) saved)
  rw [frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]
  cases a with
  | embedding => rfl
  | descriptor f => cases f <;> rfl

set_option maxRecDepth 24000 in
theorem Allocation.physicalReturn {a : Allocation} {l entry now i o J depth req s} {c : HeapCall}
    (post : HeapPost c o J depth req) (saved : c.call.ret = a.retPC)
    (sp : c.call.rsp = reg (atPrefix l entry) .rsp) (mem : c.call.mem = (atPrefix l entry).external)
    (back : ThreadRel instrs 0 (block (a.callLabel+1) a.resumeBody o.values o.store s)
      (atPrefix l (now ++ [.run i])))
    (ex : (Ladder.trace Spec.P l.initial (now ++ [.run i])).ending = .exhausted)
    (current : (atPrefix l (now ++ [.run i])).external.current = some l.tid)
    (user : ∃ t, (atPrefix l (now ++ [.run i])).external.task? l.tid = some t ∧ t.phase = .user) :
    AtPC l (atPrefix l (now ++ [.run i])) a.retPC ∧ poppedAt l entry (now ++ [.run i]) ∧
      word o.values 0 = reg (atPrefix l (now ++ [.run i])) .rax := by
  obtain ⟨e,found,rip⟩ := back.boundary.rip
  change image.entry "memory_map_weights" = some e at found
  have linked : image.entry "memory_map_weights" = some ⟨Fn.memory_map_weights.fn,place_memory_map_weights⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  have pc : AtPC l (atPrefix l (now ++ [.run i])) a.retPC := by
    refine ⟨⟨_,ex,rfl⟩,current,user,?_⟩
    cases a with
    | embedding => exact rip
    | descriptor f => cases f <;> exact rip
  have rsp : word o.values 4 = reg (atPrefix l (now ++ [.run i])) .rsp :=
    congrArg (Value.get 64) (back.boundary.at_knows 4 4 (by
      cases a
      case' descriptor f => cases f
      all_goals first
        | change (4,4) ∈ entryMap (Fn.memory_map_weights.live 3)
        | change (4,4) ∈ entryMap (Fn.memory_map_weights.live 5)
        | change (4,4) ∈ entryMap (Fn.memory_map_weights.live 9)
        | change (4,4) ∈ entryMap (Fn.memory_map_weights.live 13)
        | change (4,4) ∈ entryMap (Fn.memory_map_weights.live 16)
        | change (4,4) ∈ entryMap (Fn.memory_map_weights.live 19)
        | change (4,4) ∈ entryMap (Fn.memory_map_weights.live 22)
        | change (4,4) ∈ entryMap (Fn.memory_map_weights.live 25)
        | change (4,4) ∈ entryMap (Fn.memory_map_weights.live 28)
        | change (4,4) ∈ entryMap (Fn.memory_map_weights.live 34)
      all_goals decide +kernel)).2
  have ax : word o.values 0 = reg (atPrefix l (now ++ [.run i])) .rax :=
    congrArg (Value.get 64) (back.boundary.at_knows 0 0 (by
      cases a
      case' descriptor f => cases f
      all_goals first
        | change (0,0) ∈ entryMap (Fn.memory_map_weights.live 3)
        | change (0,0) ∈ entryMap (Fn.memory_map_weights.live 5)
        | change (0,0) ∈ entryMap (Fn.memory_map_weights.live 9)
        | change (0,0) ∈ entryMap (Fn.memory_map_weights.live 13)
        | change (0,0) ∈ entryMap (Fn.memory_map_weights.live 16)
        | change (0,0) ∈ entryMap (Fn.memory_map_weights.live 19)
        | change (0,0) ∈ entryMap (Fn.memory_map_weights.live 22)
        | change (0,0) ∈ entryMap (Fn.memory_map_weights.live 25)
        | change (0,0) ∈ entryMap (Fn.memory_map_weights.live 28)
        | change (0,0) ∈ entryMap (Fn.memory_map_weights.live 34)
      all_goals decide +kernel)).2
  have stored : memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp) 64 = a.retPC := by
    rw [←mem,←sp]; exact saved
  exact ⟨pc,⟨rsp.symm.trans (post.returns.2.1.trans (congrArg (fun p : BitVec 64 => p+8) sp)),
    pc.rip.trans stored.symm⟩,ax⟩

/-- The indexed RET callback pays this site's concrete request and provides
    the closed prefix and physical result for its successor. -/
theorem Allocation.payReturn {a : Allocation} {l ds entry start s now x i ns o J args t} {c : HeapCall}
    (pre : (mallocSpec replyRule).pre c args start.machine.external)
    (enter : Thread.enterFn image "malloc" args start.machine.external (a.frames s) = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (path : AllocatorInterior l instrs entry start (a.frames s) now x)
    (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64)
    (state : atPrefix l entry = start.machine) (size : (reg start.machine .rdi).toNat = a.bytes)
    (prior : MapperPops l ds entry ns) (closed : heapCallsClosed l entry)
    (admitted : AtPC l (atPrefix l entry) 0x40639d)
    (wordAt : Word (atPrefix l entry) (reg (atPrefix l entry) .rsp) 8 a.retPC.toNat)
    (post : HeapPost c o J 720 (some a.bytes)) (saved : c.call.ret = a.retPC)
    (sp : c.call.rsp = reg (atPrefix l entry) .rsp) (mem : c.call.mem = (atPrefix l entry).external)
    (back : ThreadRel instrs 0 (block (a.callLabel+1) a.resumeBody o.values o.store s)
      (atPrefix l (now ++ [.run i])))
    (ex : (Ladder.trace Spec.P l.initial (now ++ [.run i])).ending = .exhausted)
    (current : (atPrefix l (now ++ [.run i])).external.current = some l.tid)
    (user : ∃ t, (atPrefix l (now ++ [.run i])).external.task? l.tid = some t ∧ t.phase = .user) :
    let finish := now ++ [.run i]
    MapperPops l ds finish (ns ++ [a.bytes]) ∧ heapCallsClosed l finish ∧
      ReturnedCall l entry finish (some a.bytes) ∧ word o.values 0 = reg (atPrefix l finish) .rax := by
  obtain ⟨pc,pop,ax⟩ := a.physicalReturn post saved sp mem back ex current user
  have bound : AllocatorStackBound l instrs entry start (a.frames s) :=
    ScratchDepth.Interior.malloc_stackBound replyRule l entry start _ c args t pre enter ag run only floor sockets zombies
  have actual := mapperReturnReceipt path bound room admitted (state ▸ size) wordAt ex pc pop
  obtain ⟨history,closure⟩ := physicalMapperPop pre enter ag run only floor sockets zombies path room size prior closed actual pop
  exact ⟨history,closure,actual,ax⟩

/-- Recover the tight post from the actual first allocator return, then pay
    its receipt at the physical successor supplied by the scope continuation. -/
theorem Allocation.scopedReturn {a : Allocation} {l ds entry start s now x ns o args t acc u} {c : HeapCall}
    (pre : (mallocSpec replyRule).pre c args start.machine.external)
    (enter : Thread.enterFn image "malloc" args start.machine.external (a.frames s) = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (path : AllocatorInterior l instrs entry start (a.frames s) now x)
    (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64)
    (state : atPrefix l entry = start.machine) (size : (reg start.machine .rdi).toNat = a.bytes)
    (prior : MapperPops l ds entry ns) (closed : heapCallsClosed l entry)
    (admitted : AtPC l (atPrefix l entry) 0x40639d)
    (wordAt : Word (atPrefix l entry) (reg (atPrefix l entry) .rsp) 8 a.retPC.toNat)
    (saved : c.call.ret = a.retPC) (sp : c.call.rsp = reg (atPrefix l entry) .rsp)
    (mem : c.call.mem = (atPrefix l entry).external) (charge : (word c.call.args 7).toNat = a.bytes)
    (log : NativeReplies l entry now acc) (running : Running x l.tid u)
    (ret : ReturnThread image (a.frames s) o u) :
    ∃ J, HeapPost c o J 720 (some a.bytes) ∧
      Thread.ret image (a.frames s) o = .next (block (a.callLabel+1) a.resumeBody o.values o.store s) ∧
      ∀ i y, (linuxUserVM image instrs.knows).step x (.run i) = .next y [] →
        Agrees instrs.lifting y → Running y l.tid (block (a.callLabel+1) a.resumeBody o.values o.store s) →
        let finish := now ++ [.run i]
        MapperPops l ds finish (ns ++ [a.bytes]) ∧ heapCallsClosed l finish ∧
        ReturnedCall l entry finish (some a.bytes) ∧ word o.values 0 = reg (atPrefix l finish) .rax := by
  have native := ScratchDepth.Interior.malloc_tightNativeReturn replyRule l entry start (a.frames s)
    c args t pre enter ag run only floor sockets zombies
  obtain ⟨_,J,post,_⟩ := native.post path log running ret
  change HeapPost c o J 720 (some (word c.call.args 7).toNat) at post
  rw [charge] at post
  refine ⟨J,post,a.returnBlock post saved,?_⟩
  intro i y go agree back
  obtain ⟨live,at_⟩ := path.physical
  have move := (step_next go).1
  rw [←at_] at move
  obtain ⟨ex,eqn⟩ := rowPrefixNext live move
  change atPrefix l (now ++ [.run i]) = y.machine at eqn
  apply a.payReturn pre enter ag run only floor sockets zombies path room state size prior closed admitted wordAt post saved sp mem
  · rw [eqn]
    exact ScratchDepth.Interior.running_relation agree back
  · exact ex
  · rw [eqn]
    exact back.current
  · rw [eqn]
    exact back.user

end ProvableZdr.Llama2c.MapWeights
