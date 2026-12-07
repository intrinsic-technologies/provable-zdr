import ProvableZdr.Llama2c.BuildTokenizer.Machine.TokFaultExit
import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Walk
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Encode
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Quantize
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode
import ProvableZdr.Llama2c.ChatLoop.FaultExpiry
import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatWalk

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

namespace ChatFaultAt

open Mallocng.ScratchDepth.Interior Observe
open Llama2c.Main.Exit Llama2c.BuildTokenizer.Machine
open Certificates.ChatCode.Locality

private def faultPCs : List (BitVec 64) :=
  [0x404a04, 0x404817, 0x4048fe, 0x401950, 0x401987]

private theorem faultPC {l u rs} (h : ChatFault l Img.instrs.knows l.tid u rs) :
    ∃ pc ∈ faultPCs, Thread.pc Img.image u = some pc := by
  rcases h.2.2.1 with (h | h | h) | ⟨site,h,_⟩
  · exact ⟨0x404a04, by decide, h.pcAt⟩
  · exact ⟨0x404817, by decide, h.pcAt⟩
  · exact ⟨0x4048fe, by decide, h.pcAt⟩
  · exact ⟨site.pc,by cases site <;> decide,h.pcAt⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
private theorem faultOwners :
    Img.entries.all (fun e => ["encode", "quantize"].contains e.fn.name ||
      (0 :: Linux.Decode.tableVals e.fn.code.offsets).all (fun off =>
        !faultPCs.contains (e.place.base + BitVec.ofNat 64 off))) = true := by decide +kernel

private theorem faultLocal {l u rs x} (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (h : ChatFault l Img.instrs.knows l.tid u rs) : ExpiryLocal Img.code u.cursor.body := by
  have table : Startup.Locality.Table ["encode", "quantize"] :=
    .cons (F := Img.Fn.encode.ir Img.place_encode) rfl Encode.blocks
      (.cons (F := Img.Fn.quantize.ir Img.place_quantize) rfl Quantize.blocks .nil)
  apply table.cursor (running_relation ag run).boundary
  obtain ⟨pc, mem, atPC⟩ := faultPC h
  change (Img.image.entry u.fn).map _ = some pc at atPC
  obtain ⟨e, found, offset⟩ := Option.map_eq_some_iff.mp atPC
  obtain ⟨entry, name⟩ := Image.ofList_entry_eq_some found
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp faultOwners e entry) with good | excludes
  · rw [← name]; exact List.contains_iff_mem.mp good
  · have absent := List.all_eq_true.mp excludes _
      (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets
        (e.fn.code.firsts.get u.label + u.index)))
    change e.place.base + BitVec.ofNat 64 _ = pc at offset
    simp only [offset, List.contains_iff_mem.mpr mem, Bool.not_true] at absent
    cases absent

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
private theorem checkedSites :
    faultPCs.all (fun pc => checkedPC pc && (requirement pc == .ordinary)) = true := by
  delta checkedPC X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [← Array.findSome?_toList]
  decide +kernel

private theorem outsideSites :
    ∀ pc ∈ faultPCs, pc ≠ 0x40639d ∧ pc ≠ 0x406040 ∧ pc ≠ 0x401040 := by
  intro pc mem
  simp only [faultPCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem faultAfterTimers {l : Launch} {u : Thread KernelData} {rs k k'} (times : TimersExpired k k')
    (loc : ExpiryLocal Img.code u.cursor.body) (cur : k.current = some l.tid)
    (low : LaunchState.LowPages (Memory.space k))
    (h : ChatFault l Img.instrs.knows l.tid (u.withStore k) rs) :
    ChatFault l Img.instrs.knows l.tid (u.withStore k') rs := by
  induction times with
  | refl => exact h
  | @expire before _ file _ st dl tm _ _ _ _ ih =>
    exact ih cur low (chatFaultExpired (l := l) (u := u.withStore before) loc cur low h file st dl tm)

/-- Each timer-shifted cursor retains the certified store and its instruction observation. -/
theorem cursor {l u rs x} (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (low : LaunchState.LowPages (Memory.space x.machine.external))
    (fault : ChatFault l Img.instrs.knows l.tid u rs) : TokStoreCursor l u := by
  have store := (running_relation ag run).store
  obtain ⟨pc, member, atPC⟩ := faultPC fault
  have rip {y : State Img.image} {t} (agree : Agrees Img.instrs.lifting y)
      (active : Running y l.tid t) (shift : Shifted u t) : y.machine.RIP = pc := by
    obtain ⟨_, _, rfl⟩ := shift
    exact Option.some.inj ((agree.running active).2.2.2.symm.trans atPC)
  constructor
  · rintro _ ⟨k,times,rfl⟩
    have h := faultAfterTimers (u := u) times (faultLocal ag run fault)
      (store ▸ run.current) (store ▸ low) (by simpa only [Thread.withStore_eq_self rfl] using fault)
    exact h.2.1
  · intro y t agree active shift
    exact SiteState.ofPC pc (rip agree active shift) (outsideSites pc member)
  · intro y t agree active shift i
    have eqn := rip agree active shift
    obtain ⟨checked, kind⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkedSites pc member)
    have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
    refine ⟨by simp [Composition.callAt], fun q hq => ?_⟩
    simp only [Composition.decodeAt, List.mem_singleton] at hq
    subst q
    refine decoded eqn ?_ checked ?_
    · rw [← eqn]
      exact fetch agree active (eqn ▸ bounds.1) (eqn ▸ bounds.2)
    · rw [beq_iff_eq.mp kind]
      trivial

end ChatFaultAt

/-- Certified store faults give ToCut under the chat suffix bound. -/
theorem chatFaultAt :
  ∀ (l : Launch)
    (device : PipeDevice l)
    (ds : List Decision)
    (H : HeapState)
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (exhausted : (Ladder.trace Spec.P l.initial ds).ending = .exhausted)
    (calls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H)),
  ∀ p x u rs,
      (Parts.Chat.ChatWalkInv l ds H) p x →
      (Ladder.trace Spec.P l.initial (ds ++ p)).ending = .exhausted →
      atPrefix l (ds ++ p) = x.machine →
      Agrees Img.instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
      Public.outcomes.StoreFaultEvidence Img.instrs.knows Img.image l.tid u →
      ChatFault l Img.instrs.knows l.tid u rs →
      ToCut l (RowStop l .chat (atPrefix l ds)) x.machine (Parts.Chat.chatSuffix l) := by
  intro l _ ds H _ _ _ _ p x u rs inv _ _ ag run only _ fault
  have k := inv.phys.kernel
  have state : Llama2c.BuildTokenizer.Machine.TokStoreState l x :=
    ⟨inv.phys.safe, ag, only, k.quiet, k.taskProcess, k.socketAbsent,
      u, run, ChatFaultAt.cursor ag run k.low fault⟩
  apply (Llama2c.BuildTokenizer.Machine.finishTokStore state _).1.weaken
  unfold Parts.Chat.chatSuffix Parts.Chat.walkBudget
  have := k.armedBound
  omega

end ProvableZdr.Llama2c.Parts.Chat
