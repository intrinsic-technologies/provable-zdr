import ProvableZdr.Llama2c.Parts.Heap.BodyUser.Span
import ProvableZdr.Llama2c.ChatLoop.HeapVisitCarry
import ProvableZdr.Llama2c.Parts.ChatStages

namespace ProvableZdr.Llama2c.Parts.Heap.BodyUser

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

private theorem loadTimes {a b} (t : TimersExpired a b) (p : BitVec 64) (bits : Nat) :
    memLoad b p bits = memLoad a p bits := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem spentTimes {a b} (t : TimersExpired a b) (l : Launch) :
    Loop.pipeSpent l b = Loop.pipeSpent l a := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem heldTimes {l ds H tokens m J ph epoch user pos k}
    (p : ChatPersistent l (atPrefix l ds) m)
    (held : Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop tokens) m J ph epoch user pos)
    (t : TimersExpired m k) :
    Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop tokens) k J ph epoch user pos := by
  induction t with
  | refl => exact held
  | @expire m _ file desc st dl tm found target armed _ ih =>
    have one := TimersExpired.expire tm found target armed (.refl _)
    have visit : ChatVisitHeap l (atPrefix l ds) m J := held.facts
    have moved := visit.afterLocal (m' := expiredKernel m file st dl tm) (W := []) p rfl rfl
      (by simp) (fun _ _ _ => rfl)
    exact ih (p.afterTimers one) ⟨held.toPipeMemoryAt.afterTimers one,moved.1,held.reserve.transport rfl rfl⟩

theorem stateTimes {l ds H tokens pos v m k J ph ep user}
    (h : Loop.ReservedPipeState l ((chatActivationAt l ds H).loop tokens) pos v m)
    (mem : Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop tokens) k J ph ep user pos)
    (t : TimersExpired m k) :
    Loop.ReservedPipeState l ((chatActivationAt l ds H).loop tokens) pos v k :=
  {h with memory := ⟨J,ph,ep,user,mem⟩
          count := h.count.trans (loadTimes t _ _).symm
          spent := spentTimes t l ▸ h.spent }

theorem selectTimes {c s pos fresh v m k} (h : Loop.Selected c s pos fresh v m)
    (t : TimersExpired m k) : Loop.Selected c s pos fresh v k :=
  {h with count := h.count.trans (loadTimes t _ _).symm}

private theorem loopCap {v : Nat} (hv : v ≤ 512) : paidPageCap (loopFixed v) v ≤ chatPageCap 512 := by
  have fixed : ((loopFixed v).map Budget.need).sum ≤ 457 := by
    cases v <;> simp only [loopFixed,Nat.succ_ne_zero,↓reduceIte] <;> decide
  change beforeSamplerPages + _ + v * 24 ≤ beforeSamplerPages + 457 + 512 * 24
  omega

/-- Run a certified limit path and transport the same selected heap and reply history
to the actual handoff prefix, including any intervening schedules and timer expiries. -/
theorem limitLeg {l ds H p x start target J pos} (cut : CutState l .chat ds H)
    (locality : ChatPureLocal) (root : LoopCut l ds p x J pos) (cap : pos ≤ 512)
    (run : Running x l.tid start) (path : Walk start target) (different : start ≠ target)
    (store : target.cursor.store = x.machine.external)
    (finish : ∀ {q y k}, TimersExpired target.cursor.store k → Running y l.tid (target.withStore k) →
      LoopCut l ds q y J pos → ∃ s, StageAt l ds H s q y) : NativeSlice l ds H p x := by
  obtain ⟨rs,hist,trace⟩ := root.history
  obtain ⟨visits,hv,paid,slot⟩ := root.paid
  apply leg cut locality (Prefix.start root.exhausted root.machine root.phys root.agrees) run path different
    paid (loopCap (Nat.le_trans hv cap)) hist
  intro turns y k h atTarget timers history
  have mem : k = y.machine.external := (running_relation h.agrees atTarget).store
  have elapsed : TimersExpired x.machine.external k := store ▸ timers
  have gap := OrdinaryTravel.noReturn h.ordinary (OrdinaryTravel.OutsideHeap.noCrossing
    (paid.closed.receipts.closed cut.closed))
  have carry {a b : KernelData} (t : TimersExpired a b) (old : HeapInv (heapEnv l) a J) :
      HeapInv (heapEnv l) b J := by
    induction t with
    | refl => exact old
    | expire _ _ _ _ _ ih => exact ih old.expired
  have inv := carry elapsed (root.machine ▸ paid.selected.1.inv)
  have travel : ChatPaid l ds ((ds ++ p) ++ turns) J (loopFixed visits) visits :=
    ⟨paid.selected.travel gap (h.atX ▸ mem ▸ inv),
      fun K ns j log => paid.pages K ns j (receiptsBeforeGap log gap),
      paid.closed.gap (List.prefix_append ..) h.ordinary⟩
  apply finish timers atTarget
  constructor
  · exact ⟨by simpa only [List.append_assoc] using h.exhausted,
      by simpa only [List.append_assoc] using h.atX,h.agrees,h.phys,
      mem ▸ root.persistent.afterTimers elapsed,rs,by simpa only [List.append_assoc] using history,trace⟩
  · refine ⟨visits,hv,by simpa only [List.append_assoc] using travel,?_⟩
    rwa [←mem,loadTimes elapsed]

end ProvableZdr.Llama2c.Parts.Heap.BodyUser
