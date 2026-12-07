import ProvableZdr.Llama2c.Parts.ChatStages
import ProvableZdr.Llama2c.Parts.Chat.PrologueSlice.Resume

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

namespace PrologueSlice
open ScratchDepth.Interior

private theorem tokenSlotBounds {l ds H} (cut : CutState l .chat ds H) :
    let s := atPrefix l ds
    let c := chatCaller s
    0x401100 ≤ (Alloc.sp c-8).toNat ∧ (Alloc.sp c-8).toNat + 8 ≤ AddressSpace.userAddressLimit := by
  intro s c
  have slot : ChatSlot l H s := cut.extra
  have addr : Alloc.sp c - 8 = (mainBase s + 968) - BitVec.ofNat 64 3360 := by
    unfold Alloc.sp Alloc.bottom
    rw [show c.rsp = reg s .rsp from chatCaller_rsp s]
    unfold mainBase
    bv_omega
  rw [addr,slot.locals.heap.window.at_ (by decide : 3360 ≤ 32712)]
  have low := slot.locals.layout.stackBase
  have top := slot.locals.top
  omega

end PrologueSlice

/-- Use the token prologue and hand off its paid result at the first guide. -/
theorem prologueSlice {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pureLocal : ChatPureLocal)
    (alloc : AllocSlice l ds H)
    (exhausted : (Ladder.trace P l.initial ds).ending = .exhausted)
    (paid : ChatPaid l ds ds H [256000] 0) {t}
    (entered : Thread.enterFn Img.image "chat" (argsOf (Machine.ThreadContext.capture (atPrefix l ds)))
      (atPrefix l ds).external mainCaller = some t) :
    NativeSlice l ds H [] (launchThread Img.image (atPrefix l ds) l.tid (some t)) := by
  let s := atPrefix l ds
  let c := chatCaller s
  let a := chatActivationAt l ds H
  have ready := chatEntryAtCut cut here a.persistent a.exit a.fault
  obtain ⟨t',en,ag,run,_⟩ := enterChat here
  cases Option.some.inj (en.symm.trans entered)
  have name := Alloc.startEntry c mainCaller
  obtain rfl := Option.some.inj (entered.symm.trans name)
  have phys := Llama2c.ChatLoop.ChatPhysInv.ofCut cut here
  apply PrologueSlice.leg (base := []) cut pureLocal (PrologueSlice.Prefix.start (by simpa using exhausted) (by rw [List.append_nil]; rfl) phys ag) run
    (PrologueSlice.setupPath ready.room cut.kernel.filesApart) (fun h => (by decide : "chat" ≠ "malloc") (congrArg Thread.fn h)) (by simpa using paid) (by decide : paidPageCap [256000] 0 ≤ chatPageCap 512) (by simpa using NativeReplies.start (l := l) (entry := ds))
  intro turns y m h atMalloc timers history
  obtain ⟨k,times,eq⟩ := PrologueSlice.prologueTimers c timers
  subst m
  let c' := {c with mem := k}
  let hc := Alloc.heap c (heapEnv l) H 0x418078 (chatCheckpoint s) (chatAllocationKeep s)
  let hc' := Alloc.heap c' (heapEnv l) H 0x418078 (chatCheckpoint s) (chatAllocationKeep s)
  have pre0 : (mallocSpec replyRule).pre hc (Alloc.args c) (Alloc.stored c) := ⟨ready.heap,heapReplyRule _⟩
  have shifted : TimersExpired hc.call.mem hc'.call.mem := timers
  have pre : (mallocSpec replyRule).pre hc' (Alloc.args c') (Alloc.stored c') :=
    ProvableZdr.Llama2c.RunState.Machine.mallocAtObservedStore pre0 shifted
  have running : Running y l.tid (Alloc.atMalloc c' mainCaller) := atMalloc
  have rel := ScratchDepth.Interior.running_relation h.agrees running
  have mem : hc'.call.mem = y.machine.external := rel.store
  have atY : atPrefix l (ds ++ turns) = y.machine := by simpa only [List.append_nil] using h.atX
  have before : ChatPaid l ds (ds ++ turns) H [256000] 0 :=
    PrologueSlice.travelPaid cut paid (by simpa only [List.append_nil] using h.ordinary) (atY ▸ mem ▸ pre.1.inv)
  have rsp : reg y.machine .rsp = Alloc.sp c - 8 := by
    have ev := congrArg (Value.get 64) (rel.boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
    change Alloc.bottom c+1024 = reg y.machine .rsp at ev
    rw [←ev]; unfold Alloc.sp; bv_omega
  obtain ⟨floor,top⟩ := PrologueSlice.tokenSlotBounds cut
  have kernel := (PrologueSlice.physTimers phys times).kernel
  have admission := PrologueSlice.tokenAdmission (ck := chatCheckpoint s) (rest := chatAllocationKeep s)
    before atY (by simpa only [List.append_nil] using h.exhausted) h.agrees h.phys running pre (rsp ▸ floor)
    {s with external := k} rfl kernel (PrologueSlice.roomTimers times ready.room) top
  apply Or.inl
  rw [List.nil_append]
  apply PrologueSlice.flatten
  apply alloc (PrologueSlice.Handoff l ds H) admission rfl rfl
  intro p z active u out i y' rs J body running' ret go history' closed
  exact .inl (PrologueSlice.resume (entry := ds ++ turns) cut here pureLocal (by simpa only [List.append_nil] using history) shifted body running' ret go history' closed)

end ProvableZdr.Llama2c.Parts.Chat
