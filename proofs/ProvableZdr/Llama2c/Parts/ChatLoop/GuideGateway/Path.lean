import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Guides
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites

namespace ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat Parts.Chat.NativePrompt
open Llama2c.Main.BuildTokenizerSampler

private def ordinaryOffsets (e : Entry KernelData) : Prop :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all (fun off =>
    MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 off)) = true

private theorem ordinaryAt {e : Entry KernelData} {base s} {u : Thread KernelData}
    (entry : Img.image.entry u.fn = some e) (pcs : ordinaryOffsets e)
    (at_ : ThreadAt Img.instrs base u s) : MallocReach.ordinaryPC s.RIP = true := by
  obtain ⟨e', found, rip⟩ := at_.rip
  cases Option.some.inj (found.symm.trans entry)
  rw [rip]
  exact List.all_eq_true.mp pcs _
    (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets _))

/-- Every proper prefix of this block is still at the same function, label and stack.
    Its remaining body preserves the file bytes under writable-page separation. -/
private theorem blockPath {l : Launch} {t : Thread KernelData} {e : Entry KernelData} {n}
    (entry : Img.image.entry t.fn = some e) (pcs : ordinaryOffsets e)
    (limit : t.index + n ≤ (e.func.counts t.label).length)
    (member : Certificates.ChatCode.RegisteredExt.chatAllocMember t.fn)
    (reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label)
    (stack : ChatStack t.stack) (outside : t.fn ≠ "main")
    (body : BodyKeeps t.cursor.body) (apart : Basic.Space.FilesApart t.cursor.store) :
    PurePath l t n := by
  intro i u v lt prefix_ go
  induction prefix_ generalizing n with
  | zero =>
    exact ⟨member, reach, stack, outside, ordinaryAt entry pcs,
      (body.next ⟨apart, rfl, fun _ _ _ _ => rfl⟩ go).2⟩
  | @succ i t mid u step tail ih =>
    have func : Img.image.func t.fn = some e.func := by simp [Image.func, Entry.func, entry]
    have inside : t.index + 1 < (e.func.counts t.label).length := by omega
    rw [Thread.step_inside func inside] at step
    split at step
    · rename_i c move
      cases step
      have kept := body.advance move (show Files t.cursor.store t.cursor.store from
        ⟨apart, rfl, fun _ _ _ _ => rfl⟩)
      apply ih entry (n := n-1) _ member reach stack outside kept.1 kept.2.1 (by omega) go
      change t.index + 1 + (n - 1) ≤ (e.func.counts t.label).length
      omega
    · contradiction

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

private theorem chatOrdinary : ordinaryOffsets ⟨Img.Fn.chat.fn, Img.place_chat⟩ := by unfold ordinaryOffsets; decide +kernel
private theorem fgetsOrdinary : ordinaryOffsets ⟨Img.Fn.fgets.fn, Img.place_fgets⟩ := by unfold ordinaryOffsets; decide +kernel
private theorem strlenOrdinary : ordinaryOffsets ⟨Img.Fn.strlen.fn, Img.place_strlen⟩ := by unfold ordinaryOffsets; decide +kernel

theorem mainStack : ChatStack mainCaller := ⟨[], rfl, by simp [ChatFrames]⟩

theorem innerStack (label : Nat) (pc) :
    ChatStack (.call "chat" label pc :: mainCaller) := by
  refine ⟨[.call "chat" label pc], rfl, ?_⟩
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  exact ⟨_, _, _, rfl, by left; decide +kernel, by rw [Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore (by decide)]; trivial⟩

theorem chatBlock {l n} {t : Thread KernelData} (fn : t.fn = "chat") (stack : ChatStack t.stack)
    (limit : t.index + n ≤ (Img.Fn.chat.counts t.label).length)
    (body : BodyKeeps t.cursor.body) (apart : Basic.Space.FilesApart t.cursor.store) :
    PurePath l t n := by
  exact blockPath (e := ⟨Img.Fn.chat.fn, Img.place_chat⟩) (by rw [fn]; rfl) chatOrdinary limit
    (by rw [fn]; left; decide +kernel) (by rw [fn, Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore (by decide)]; trivial)
    stack (by rw [fn]; decide) body apart

theorem fgetsBlock {l n} {t : Thread KernelData} (fn : t.fn = "fgets") (stack : ChatStack t.stack)
    (limit : t.index + n ≤ (Img.Fn.fgets.counts t.label).length)
    (body : BodyKeeps t.cursor.body) (apart : Basic.Space.FilesApart t.cursor.store) :
    PurePath l t n :=
  blockPath (e := ⟨Img.Fn.fgets.fn, Img.place_fgets⟩) (by rw [fn]; rfl) fgetsOrdinary limit
    (by rw [fn]; left; decide +kernel) (by rw [fn, Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore (by decide)]; trivial)
    stack (by rw [fn]; decide) body apart

theorem strlenPC {t : Thread KernelData} {base s} (fn : t.fn = "strlen")
    (at_ : ThreadAt Img.instrs base t s) : MallocReach.ordinaryPC s.RIP = true :=
  ordinaryAt (e := ⟨Img.Fn.strlen.fn, Img.place_strlen⟩) (by rw [fn]; rfl) strlenOrdinary at_

end ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
