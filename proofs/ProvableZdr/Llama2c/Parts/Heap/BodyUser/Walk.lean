import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.ChatLoop.Alloc.Game
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Chat.Part1
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TimerStep
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode
import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Heap.BodyUser
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior Img.Fn.chat

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private def labels : List Nat := [22,23,24,34,35,45]

noncomputable def pcs := labels.flatMap fun k =>
  (List.range (Img.Fn.chat.counts k).length).map (Img.Fn.chat.code.firsts.get k + ·)

private noncomputable abbrev F := ir Img.place_chat

/-- An instruction path in the limit and token-selection blocks, with per-cursor evidence for a run or timer step. -/
inductive Walk : Thread KernelData → Thread KernelData → Prop where
  | done (u) : Walk u u
  | step {u v w} (fn : u.fn = "chat") (stack : u.stack = mainCaller)
      (pc : Img.Fn.chat.code.firsts.get u.label + u.index ∈ pcs)
      (body : BodyKeeps u.cursor.body) (loc : ExpiryLocal Img.code u.cursor.body)
      (go : u.step Img.image = .next v) (rest : Walk v w) : Walk u w

theorem Walk.trans {u v w} (path : Walk u v) (rest : Walk v w) : Walk u w := by
  induction path with
  | done => exact rest
  | step fn stack pc body loc go _ ih => exact .step fn stack pc body loc go (ih rest)

theorem Walk.expire {u v} (path : Walk u v) (file st dl tm) :
    Walk (u.withStore (expiredKernel u.cursor.store file st dl tm))
      (v.withStore (expiredKernel v.cursor.store file st dl tm)) := by
  induction path with
  | done => exact .done _
  | step fn stack pc body loc go _ ih => exact .step fn stack pc body loc (stepExpiredOfLocal loc go ..) ih

theorem Walk.files {u v} (path : Walk u v) : v.cursor.store.openFiles = u.cursor.store.openFiles := by
  induction path with
  | done => rfl
  | step _ _ _ _ _ go _ ih => exact ih.trans (by rw [thread_step_store go])

theorem withinBlock {n t u} (path : StepsN Img.image n t u) (fn : t.fn = "chat")
    (stack : t.stack = mainCaller) (within : t.index+n ≤ (F.counts t.label).length)
    (bound : t.label ∈ labels)
    (keeps : BodyKeeps t.cursor.body) (loc : ExpiryLocal Img.code t.cursor.body)
    (apart : Basic.Space.FilesApart t.cursor.store) : Walk t u := by
  induction path with
  | zero => exact .done _
  | @succ j t v u go path ih =>
    have inside : t.index < (F.counts t.label).length := by omega
    refine .step fn stack (List.mem_flatMap.mpr ⟨_,bound,
      List.mem_map.mpr ⟨t.index,List.mem_range.mpr inside,rfl⟩⟩) keeps loc go ?_
    cases j with
    | zero => cases path; exact .done _
    | succ j =>
      have lookup : Img.image.func t.fn = some F := fn ▸ ForwardSite.lookup
      have inside : t.index+1 < (F.counts t.label).length := by omega
      rw [Thread.step_inside lookup inside] at go
      split at go
      · rename_i cursor moved
        cases go
        have files : Files t.cursor.store t.cursor.store := ⟨apart,rfl,fun _ _ _ _ => rfl⟩
        have kept := keeps.advance moved files
        exact ih fn stack (by change t.index+1+(j+1) ≤ (F.counts t.label).length; omega) bound kept.1
          (loc.advance moved 0 {} ⟨.monotonic,0⟩ default).2.1 kept.2.1
      · cases go

private theorem checkPC : pcs.all (fun i =>
    let pc := Img.place_chat.pc Img.Fn.chat.code i
    Observe.checkedPC pc && decide (Observe.requirement pc = .ordinary)) = true := by
  delta Observe.checkedPC X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [← Array.findSome?_toList]
  decide +kernel

theorem walkDecode {l x u} (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (fn : u.fn = "chat") (bound : Img.Fn.chat.code.firsts.get u.label + u.index ∈ pcs) : ChatDecode l x := by
  obtain ⟨e,found,rip⟩ := (running_relation ag run).boundary.rip
  rw [fn] at found
  cases Option.some.inj ((show Img.image.entry "chat" = some ⟨Img.Fn.chat.fn,Img.place_chat⟩ from rfl).symm.trans found)
  obtain ⟨check,req⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkPC _ bound)
  change x.machine.RIP = Img.place_chat.pc Img.Fn.chat.code (Img.Fn.chat.code.firsts.get u.label + u.index) at rip
  rw [←rip] at check req
  have limits := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have h := Observe.decoded rfl (Observe.fetch ag run limits.1 limits.2) check (of_decide_eq_true req ▸ trivial)
  intro _ i _ _ _
  refine ⟨by simp [Composition.callAt],?_⟩
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact h

end ProvableZdr.Llama2c.Parts.Heap.BodyUser
