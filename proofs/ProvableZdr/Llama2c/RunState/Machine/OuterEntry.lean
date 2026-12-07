import ProvableZdr.Llama2c.RunState.Machine.Entry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.RunState.Machine.CallocPhysical

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

theorem outerRegisters {l : Launch} {x : LinuxUserProofs.VM.State image} {v k outer}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (Calloc.blk 0 Fn.calloc.b0 v k outer)) :
    word v 7=reg x.machine .rdi ∧ word v 6=reg x.machine .rsi ∧ word v 4=reg x.machine .rsp ∧ x.machine.RIP=0x406040 := by
  have rel := (runningAt ag run).2
  have rdi := (rel.at_knows 7 7 (by change (7,7)∈entryMap (Fn.calloc.live 0);decide +kernel)).2
  have rsi := (rel.at_knows 6 6 (by change (6,6)∈entryMap (Fn.calloc.live 0);decide +kernel)).2
  have rsp := (rel.at_knows 4 4 (by change (4,4)∈entryMap (Fn.calloc.live 0);decide +kernel)).2
  obtain ⟨e,found,pc⟩ := rel.rip
  have fn : image.entry "calloc"=some ⟨Fn.calloc.fn,place_calloc⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.calloc.fn,place_calloc⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="calloc")) rfl
  change image.entry "calloc"=some e at found
  cases Option.some.inj (found.symm.trans fn)
  exact ⟨congrArg (Value.get 64) rdi,congrArg (Value.get 64) rsi,congrArg (Value.get 64) rsp,pc⟩

/-- Admit the outer key from the actual argument registers, the saved hardware
    return word and the state cut's stack placement. -/
theorem fieldTicketAtEntry {l row H ds x} (cut : CutState l .state row H) (f : Field) (outer : Frames) (c : HeapCall)
    (pre : (callocSpec replyRule).pre c c.call.args c.call.mem)
    (count : (word c.call.args 7).toNat=f.elements) (width : (word c.call.args 6).toNat=f.width)
    (saved : c.call.ret=f.pc) (where_ : c.call.rsp=(callAt (atPrefix l row)).rsp-128)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (Calloc.blk 0 Fn.calloc.b0 c.call.args c.call.mem (f.frames outer)))
    (only : OnlyTask x.machine l.tid) (facts : CallFacts x.machine.external)
    (ex : (Ladder.trace P l.initial ds).ending=.exhausted) (state : atPrefix l ds=x.machine) :
    (invocation ds x f outer).Live l ds x ∧ FieldRuntime CallocReach.certificate l ds x (f.frames outer) c := by
  let top := reg (atPrefix l row) .rsp+8+968
  have slot : StateSlot l row H (atPrefix l row) := cut.extra
  have bound := slot.top
  have deep : 32712≤top.toNat := slot.heap.window.low
  have low : 0x419000≤top.toNat-32712 := slot.layout.stackBase
  have high : top.toNat+56≤AddressSpace.userAddressLimit := bound
  have addr : c.call.rsp=top-1104 := by
    have base := (entryArgs cut.saved).1
    change (callAt (atPrefix l row)).rsp=reg (atPrefix l row) .rsp at base
    rw [where_,base];dsimp [top];bv_omega
  have sub := slot.heap.window.at_ (k:=1104) (by decide)
  change (top-1104).toNat=top.toNat-1104 at sub
  obtain ⟨rdi,rsi,rsp,pc⟩ := outerRegisters ag run
  have placed : (reg x.machine .rsp).toNat=top.toNat-1104 := by
    rw [←rsp];change c.call.rsp.toNat=_
    rw [addr];exact sub
  have floor : 0x401100≤(reg x.machine .rsp).toNat := by omega
  have lowWord : (reg x.machine .rsp).toNat+8≤AddressSpace.userAddressLimit := by omega
  have spaceRoom : (reg (atPrefix l ds) .rsp).toNat+8<2^64 := by
    rw [state];change (reg x.machine .rsp).toNat+8≤140737488351232 at lowWord;omega
  have mem : c.call.mem=x.machine.external := (runningAt ag run).1
  have read : Readable x.machine.external (reg x.machine .rsp) 8 := mem ▸ rsp ▸ pre.1.ret.1
  have held : Word x.machine (reg x.machine .rsp) 8 f.pc.toNat :=
    Llama2c.Main.BuildTokenizerSampler.wordOfLoad read (by decide) lowWord (mem ▸ rsp ▸ saved)
  have open_ : OpenHeapCall l ⟨ds,some f.bytes,f.pc⟩ ds := by
    refine OpenHeapCall.start ⟨0x406040,⟨⟨ds,ex,rfl⟩,state ▸ run.current,state ▸ run.user,state ▸ pc⟩,?_⟩ (state ▸ held)
    change some (some ((reg (atPrefix l ds) .rdi).toNat*(reg (atPrefix l ds) .rsi).toNat))=_
    rw [state,←rdi,←rsi,count,width];rfl
  have native : (callocSpec replyRule).pre c c.call.args x.machine.external := mem ▸ pre
  have running : Running x l.tid (Calloc.blk 0 Fn.calloc.b0 c.call.args x.machine.external (f.frames outer)) := mem ▸ run
  exact ⟨(admitField f c native ag running only floor facts.socketAbsent facts.zombies ex state open_ spaceRoom).1,
    linkedFieldRuntime l ds x (f.frames outer) c _ _ native (Calloc.enter0 ..) ag running only floor facts.socketAbsent facts.zombies⟩

end ProvableZdr.Llama2c.RunState.Machine
