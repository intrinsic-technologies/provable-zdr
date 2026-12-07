import ProvableZdr.Llama2c.Calls.HeapApart
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- Preserving bytes outside the write set retains BytePiecesOk and the sorted-pointer word. -/
theorem bytePieces :
  ∀ (l : Launch)
    (ds : List Decision)
    (H₀ : HeapState)
    (cut : CutState l .chat ds H₀)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (tokens : BitVec 64)
    (site : Compute.Greedy.Site)
    (pos : Nat)
    (fresh : Bool)
    (regs : Regs)
    (k : KernelData)
    (H : HeapState)
    (phase : ChatInputPhase)
    (epoch : KernelData)
    (user : List UInt8)
    (selected : Loop.Selected (⟨chatCaller (atPrefix l ds), tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩ : Loop.Context) site pos fresh regs k)
    (memory : Loop.PipeMemoryAt l (⟨chatCaller (atPrefix l ds), tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩ : Loop.Context) k H phase epoch user)
    (persistent : ChatPersistent l (atPrefix l ds) k)
    (limit : pos < 512)
    (nonNull : QuantBuffersNonNull k (mainBase (atPrefix l ds) + 80))
    (owned : Parts.Forward.RunBuffersOwned (atPrefix l ds) k H)
    (visit : ChatVisitHeap l (atPrefix l ds) k H),
  let touched := [(word regs 4 - 8, 8)] ++ (Parts.Forward.positionWrites (atPrefix l ds) regs k)
  ∀ store, KeptBytes k store touched →
      BytePiecesOk store (word (chatCaller (atPrefix l ds)).args 6) ∧
      memLoad store (mainBase (atPrefix l ds) + 384) 64 = memLoad k (mainBase (atPrefix l ds) + 384) 64 := by
  intro l ds H₀ cut here tokens site pos fresh regs k H phase epoch user selected memory
    persistent limit nonNull owned visit
  let entry := atPrefix l ds
  let top := mainBase entry + 968
  intro touched store kept
  have sp : word regs 4 = top - BitVec.ofNat 64 3352 :=
    selected.stack.trans (chatCaller_sp_eq entry)
  have ret : word regs 4 - 8 = top - BitVec.ofNat 64 3360 := by rw [sp]; bv_omega
  have scratch : word regs 4 - 496 = top - BitVec.ofNat 64 3848 := by rw [sp]; bv_omega
  have atTop (d : Nat) (hd : d ≤ 32712) : (top - BitVec.ofNat 64 d).toNat = top.toNat - d :=
    persistent.window.at_ hd
  have low : 32712 ≤ top.toNat := persistent.window.low
  have high : top.toNat + 56 ≤ Memory.userLimit := persistent.window.high
  have mb : (mainBase entry).toNat = top.toNat - 968 := persistent.frameNat.1
  have bound : (mainBase entry).toNat + 976 ≤ Memory.userLimit := persistent.frameNat.2.2.2.2
  have foreign : FileHeap.Foreign (heapEnv l) (mainBase entry) 976 := by
    have addr : mainBase entry = top - BitVec.ofNat 64 968 := by dsimp [top]; bv_omega
    rw [addr]
    exact persistent.window.foreignAt persistent.layout.stackForeign (by decide) (by decide)
  have frame (x : BitVec 64) (lo : (mainBase entry).toNat ≤ x.toNat)
      (hi : x.toNat < (mainBase entry).toNat + 976) : memByte store x = memByte k x := by
    apply kept.bytes x (by omega)
    intro w hw
    apply persistent.window.injective.apart (by omega)
    all_goals
      simp only [touched, Parts.Forward.positionWrites, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_map] at hw
      rcases hw with rfl | rfl | ⟨f, _, rfl⟩
    · change (word regs 4 - 8).toNat + 8 ≤ _
      rw [ret, atTop 3360 (by decide)]; omega
    · change (word regs 4 - 496).toNat + 488 ≤ _
      rw [scratch, atTop 3848 (by decide)]; omega
    · have ha := (owned f).2
      obtain ⟨r, hr, _, _, upper⟩ := visit.mainHeap.inv.1.allocsGroup _ ha
      exact Nat.le_trans upper (visit.mainHeap.inv.1.regionsLow r hr)
    · right
      change (word regs 4 - 8).toNat + 8 ≤ x.toNat
      rw [ret, atTop 3360 (by decide)]; omega
    · right
      change (word regs 4 - 496).toNat + 488 ≤ x.toNat
      rw [scratch, atTop 3848 (by decide)]; omega
    · have dis := (Llama2c.Calls.alloc_foreign visit.mainHeap.inv (owned f).2 foreign).symm
      exact NumDisjoint.within (show Within (x, 1) (mainBase entry, 976) from ⟨lo, by dsimp only; omega⟩)
        ⟨Nat.le_refl _, Nat.le_refl _⟩ dis
  rw [chatTokObj_of_cut cut]
  refine ⟨?_, persistent.mainFrameLoad frame (by decide) (by decide)⟩
  apply (persistent.mainFieldsAfter (k := store) ?_).2.1
  intro off bits fit _
  by_cases pos : 0 < bits / 8
  · exact persistent.mainFrameLoad frame pos fit
  · apply memLoad_congr
    intro i hi
    omega

end ProvableZdr.Llama2c.Parts.Forward
