import ProvableZdr.Llama2c.RunState.Machine.NestedLocal
import ProvableZdr.Llama2c.CallLegs.InvocationReceipts
import ProvableZdr.Llama2c.Main.BuildTransformer.Running
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorFacts
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Llama2c.RunState.Machine.Stack
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

set_option maxRecDepth 16000

theorem mallocEntryRegisters {x : LinuxUserProofs.VM.State image} {tid args k stack t}
    (enter : Thread.enterFn image "malloc" args k stack=some t)
    (ag : Agrees instrs.lifting x) (run : Running x tid t) :
    word args 7=reg x.machine .rdi ∧ word args 4=reg x.machine .rsp ∧ x.machine.RIP=0x40639d := by
  let e : X86Proofs.VM.Entry KernelData := ⟨Fn.malloc.fn,place_malloc⟩
  have fn : image.entry "malloc"=some e :=
    Image.ofList_entry (code:=code) namesNodup (e:=e) (i:=entries.findIdx (fun e => e.fn.name=="malloc")) rfl
  have lookup : image.func "malloc"=some (Fn.malloc.ir place_malloc) :=
    Image.ofList_func (code:=code) namesNodup (e:=e) (i:=entries.findIdx (fun e => e.fn.name=="malloc")) rfl
  rw [Thread.enterFn_of_func lookup] at enter
  cases Option.some.inj enter
  have rel := (runningAt ag run).2
  have rdi := (rel.at_knows 7 7 (by change (7,7)∈entryMap (Fn.malloc.live 0); decide +kernel)).2
  have rsp := (rel.at_knows 4 4 (by change (4,4)∈entryMap (Fn.malloc.live 0); decide +kernel)).2
  obtain ⟨entry,found,pc⟩ := rel.rip
  change image.entry "malloc"=some entry at found
  cases Option.some.inj (found.symm.trans fn)
  exact ⟨congrArg (Value.get 64) rdi,congrArg (Value.get 64) rsp,pc⟩

/-- Open the nested malloc at the actual decision prefix. Its request comes from
    the live RDI and its return word from the address pushed by calloc. -/
theorem openNestedMalloc {l ds args t} {x : LinuxUserProofs.VM.State image} (f : Field) (c : HeapCall) (stack : Frames)
    (pre : (callocSpec replyRule).pre c c.call.args c.call.mem)
    (site : Calloc.MallocSite c args) (bytes : Calloc.count c.call=f.bytes)
    (times : TimersExpired (Calloc.pushed c.call Calloc.mallocPC) x.machine.external)
    (enter : Thread.enterFn image "malloc" args x.machine.external
      (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::stack)=some t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (ex : (Ladder.trace P l.initial ds).ending=.exhausted) (state : atPrefix l ds=x.machine)
    (bound : (Calloc.calleeSP c.call).toNat+8≤AddressSpace.userAddressLimit) :
    OpenHeapCall l ⟨ds,some f.bytes,Calloc.mallocPC⟩ ds ∧
      (mallocSpec replyRule).pre (atStore (Calloc.inner c args) x.machine.external) args x.machine.external := by
  have native := mallocAtObservedStore (site.pre pre.1 pre.2) times
  have ⟨rdi,rsp,pc⟩ := mallocEntryRegisters enter ag run
  have sp : reg x.machine .rsp=Calloc.calleeSP c.call := rsp.symm.trans site.sp
  have read : Readable x.machine.external (reg x.machine .rsp) 8 := rsp ▸ native.1.ret.1
  have kept {m n} (h : TimersExpired m n) (a : BitVec 64) : memLoad n a 64=memLoad m a 64 := by
    induction h with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  have word_ : Word x.machine (reg x.machine .rsp) 8 Calloc.mallocPC.toNat :=
    Llama2c.Main.BuildTokenizerSampler.wordOfLoad read (by decide) (sp ▸ bound)
      (sp ▸ (kept times _).trans (Calloc.pushed_return pre.1 _))
  apply And.intro _ native
  apply OpenHeapCall.start
  · refine ⟨0x40639d,⟨⟨ds,ex,rfl⟩,state ▸ run.current,state ▸ run.user,state ▸ pc⟩,?_⟩
    change some (some (reg (atPrefix l ds) .rdi).toNat)=some (some f.bytes)
    rw [state,←rdi,site.size,bytes]
  · exact state ▸ word_

/-- The lowest of the two public entry stack pointers for each field remains
    inside the main stack, including the eight-byte physical return word. -/
theorem nestedStackBounds {l ds H} (cut : CutState l .state ds H) {c : HeapCall}
    (atField : c.call.rsp=(callAt (atPrefix l ds)).rsp-128) :
    0x401100 ≤ (Calloc.calleeSP c.call).toNat ∧
    (Calloc.calleeSP c.call).toNat+8 ≤ AddressSpace.userAddressLimit := by
  let s := atPrefix l ds
  let top := (reg s .rsp+8)+968
  have slot : StateSlot l ds H s := cut.extra
  have win := slot.heap.window
  have low : 0x419000 ≤ top.toNat-32712 := slot.layout.stackBase
  have high : top.toNat+56 ≤ AddressSpace.userAddressLimit := slot.top
  have outer := (entryArgs cut.saved).1
  change (callAt s).rsp=reg s .rsp at outer
  change c.call.rsp=(callAt s).rsp-128 at atField
  have address : Calloc.calleeSP c.call=top-1136 := by
    change c.call.rsp-32=_
    rw [atField,outer]
    dsimp [top,s]
    bv_omega
  have exactNat := win.at_ (k:=1136) (by decide)
  change (top-1136).toNat=top.toNat-1136 at exactNat
  rw [address,exactNat]
  omega

/-- Admit the nested invocation with its actual reply index and caller frame. -/
theorem observedNestedTicket {l ds args t} {x : LinuxUserProofs.VM.State image} (f : Field) (c : HeapCall) (stack : Frames)
    (pre : (callocSpec replyRule).pre c c.call.args c.call.mem)
    (site : Calloc.MallocSite c args) (bytes : Calloc.count c.call=f.bytes)
    (times : TimersExpired (Calloc.pushed c.call Calloc.mallocPC) x.machine.external)
    (enter : Thread.enterFn image "malloc" args x.machine.external
      (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::stack)=some t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (ex : (Ladder.trace P l.initial ds).ending=.exhausted) (state : atPrefix l ds=x.machine)
    (bound : 0x401100 ≤ (Calloc.calleeSP c.call).toNat ∧ (Calloc.calleeSP c.call).toNat+8≤AddressSpace.userAddressLimit)
    (sockets : ∀ id, x.machine.external.socket? id=none) (zombies : NoExternalZombie x.machine.external) :
    let frames := Frame.call (σ:=KernelData) "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::stack
    let inv : HeapInvocation := ⟨⟨ds,some f.bytes,Calloc.mallocPC⟩,x,frames⟩
    inv.Live l ds x ∧ AllocatorMprotectAnon l ds x frames ∧
      RankedReturn l ds x frames (mallocSpec replyRule) (atStore (Calloc.inner c args) x.machine.external) := by
  intro frames inv
  have ⟨opened,native⟩ := openNestedMalloc f c stack pre site bytes times enter ag run ex state bound.2
  have addr := (mallocEntryRegisters enter ag run).2.1.symm.trans site.sp
  have floor : 0x401100 ≤ (reg x.machine .rsp).toNat := addr ▸ bound.1
  have hi : (reg (atPrefix l ds) .rsp).toNat+8<2^64 := by
    rw [state,addr]
    exact Nat.lt_of_le_of_lt bound.2 (by decide : AddressSpace.userAddressLimit<2^64)
  have facts := malloc_interiorFacts replyRule l ds x frames _ args t native enter ag run only floor sockets zombies
  exact ⟨⟨.entryState ex state,opened,facts.1,hi⟩,facts.2,
    malloc_rankedReturn replyRule l ds x frames _ args t native enter ag run only floor sockets zombies⟩

end ProvableZdr.Llama2c.RunState.Machine
