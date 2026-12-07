import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableMalloc
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableReturn
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableSites
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableReceipts

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs
open Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Img Llama2c.MapWeights Build

/-- The table allocation and its charge are witnessed by the same physical
    return. The native output and retained bytes are available to the caller
    even when malloc returns NULL. -/
structure TablePayment (l : Launch) (entry finish : List Decision) (c : HeapCall)
    (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) (J : HeapState)
    (pages : Nat) : Prop where
  physical : Calls.AllocatorReplies.PhysicalFacts l (atPrefix l finish)
  stored : o.store = (atPrefix l finish).external
  rax : word o.values 0 = reg (atPrefix l finish) .rax
  trace : HeapTrace c.call.mem.current replyRule rs
  post : HeapPost c o J
  kept : BytesKept c.call.mem o.store c.H.allocs
  result : (word o.values 0 = 0 ∧ J.allocs = c.H.allocs) ∨
    NewAlloc c.E o.store c.H J (word o.values 0) (word c.call.args 7).toNat
  receipt : ReturnedCall l entry finish (some (word c.call.args 7).toNat)
  heap : HeapAt l finish J
  closed : heapCallsClosed l finish
  walk : WalkReceipts l finish entry finish
  paid : MapperPops l entry finish [(word c.call.args 7).toNat]
  allowance : PageAllowance l finish (pages + Budget.need (word c.call.args 7).toNat)

/-- Run the tokenizer allocation on its physical caller stack and resume
    from the precise successor of the first RET. This covers the table and
    score calls, including the NULL result of either one. -/
theorem paidTableMalloc (a : Build.Allocation) {l entry start stack c w t stop b pages}
    (pre : (mallocSpec replyRule).pre c w start.machine.external)
    (enter : Thread.enterFn image "malloc" w start.machine.external (frames (a.label+1) a.guard stack) = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat) (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) (ex : (Ladder.trace P l.initial entry).ending = .exhausted)
    (state : atPrefix l entry = start.machine) (memory : Calls.AllocatorReplies.PhysicalFacts l start.machine)
    (size : (reg start.machine .rdi).toNat = (word c.call.args 7).toNat)
    (heap : HeapAt l entry c.H) (closed : heapCallsClosed l entry) (census : PageAllowance l entry pages)
    (imageBound : (firstHeap l).dataBase ≤ 3) (fits : 3 + pages + needPages (word c.call.args 7).toNat ≤ 5368709120/4096)
    (limit : CurrentDataLimit (atPrefix l entry).external) (env : c.E = heapEnv l)
    (pc : AtPC l (atPrefix l entry) 0x40639d) (wordAt : Composition.Word (atPrefix l entry) (reg (atPrefix l entry) .rsp) 8 a.guard.toNat)
    (saved : c.call.ret = a.guard) (sp : c.call.rsp = reg (atPrefix l entry) .rsp)
    (next : ∀ {q x rs o i y J}, let finish := q ++ [.run i]
      AllocatorInterior l instrs entry start (frames (a.label+1) a.guard stack) q x →
      NativeReplies l entry q rs → (linuxUserVM image instrs.knows).step x (.run i) = .next y [] →
      (Ladder.trace P l.initial finish).ending = .exhausted → atPrefix l finish = y.machine →
      Agrees instrs.lifting y → Running y l.tid (block (a.label+1) a.afterBody o.values o.store stack) → OnlyTask y.machine l.tid →
      TablePayment l entry finish c o rs J pages → IndexedToCut l .tokenizerBack stop finish y.machine b) :
    IndexedToCut l .tokenizerBack stop entry start.machine
      (b + (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1 + armedCount start.machine.external)) := by
  have mem : c.call.mem = (atPrefix l entry).external := state ▸ pre.1.holds.2.symm
  have room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64 := by
    rw [←sp]
    have h := pre.1.ret.1.1
    change c.call.rsp.toNat + 8 ≤ 2^47 at h
    omega
  let outer := frames (a.label+1) a.guard stack
  apply tableMallocAt replyRule pre enter ag run only floor sockets zombies ex state memory
  · intro q x path
    exact tableMallocInteriorSites pre enter ag run only floor sockets zombies path room size closed heap census imageBound fits limit
  · intro q x rs u o path hist _ _ _ native
    obtain ⟨trace,J,post,kept,outcome⟩ := native
    refine ⟨_,allocReturnBlock a post saved,?_⟩
    intro i y move agree runs alone physical
    obtain ⟨ex',atY⟩ := rowPrefixNext path.physical.1 (path.physical.2.symm ▸ (step_next move).1)
    have phys := allocReturnAt a post saved sp mem atY ex' agree runs
    obtain ⟨caller,pop,rax,stored⟩ := phys
    have bound : AllocatorStackBound l instrs entry start outer :=
      malloc_stackBound replyRule l entry start outer c w t pre enter ag run only floor sockets zombies
    have receipt := mapperReturnReceipt path bound room pc (state ▸ size) wordAt ex' caller pop
    obtain ⟨pays,closed'⟩ := physicalMapperPop pre enter ag run only floor sockets zombies path room size
      (MapperPops.start entry) closed receipt pop
    have reach : MallocReach.certificate.InteriorPC l entry start outer :=
      MallocReach.interiorPC replyRule l entry start outer c w t pre enter ag run only floor sockets zombies
    have wraps : WrapperIdentity 0x40639d l entry start outer :=
      MallocReach.wrapperIdentity replyRule l entry start outer c w t pre enter ag run only floor sockets zombies
    exact next path hist move ex' atY agree runs alone
      ⟨by change Calls.AllocatorReplies.PhysicalFacts l (Ladder.trace P l.initial _).state; rw [atY]; exact physical,
       stored,rax,trace,post,kept,outcome,receipt,
       heapAtAnnotatedPop heap receipt stored rax (env ▸ post.inv) post.dataBase post.charge,
       closed',tableWalkReceipts reach wraps path receipt pop,pays,by simpa using pays.allowance census⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
