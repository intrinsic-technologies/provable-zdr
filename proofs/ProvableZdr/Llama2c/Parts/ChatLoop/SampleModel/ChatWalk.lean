import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.Path
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck


namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior Img

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000


private theorem chatOrdinary {a : Thread KernelData} (fn : a.fn = "chat")
    (stack : ChatStack a.stack) : Ordinary a := by
  refine ⟨fn ▸ Or.inl (by decide),fn ▸ trivial,stack,fn ▸ (by decide),?_⟩
  intro base s boundary
  obtain ⟨e,hit,rip⟩ := boundary.rip
  rw [fn] at hit
  cases Option.some.inj ((show image.entry "chat" = some ⟨Fn.chat.fn,place_chat⟩ from rfl).symm.trans hit)
  rw [rip]
  have table : (0 :: Linux.Decode.tableVals Fn.chat.code.offsets).all
      (fun k => MallocReach.ordinaryPC (place_chat.base + BitVec.ofNat 64 k)) = true := by decide +kernel
  exact List.all_eq_true.mp table _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _))

private theorem chatBlock {n a b} (path : StepsN image n a b) (fn : a.fn = "chat")
    (stack : ChatStack a.stack) (within : a.index + n ≤ (Fn.chat.counts a.label).length)
    (body : BodyKeeps a.cursor.body) (apart : Basic.Space.FilesApart a.cursor.store) : Walk n a b := by
  induction path with
  | zero => exact .done _
  | @succ i a u b go tail ih =>
    refine .step (chatOrdinary fn stack) body go ?_
    cases i with
    | zero => cases tail; exact .done _
    | succ j =>
      have hit : image.func a.fn = some (Fn.chat.ir place_chat) := fn ▸ ForwardSite.lookup
      have inside : a.index + 1 < (Fn.chat.counts a.label).length := by omega
      rw [Thread.step_inside hit inside] at go
      split at go
      · rename_i c move
        cases go
        have kept := body.advance move (show Files a.cursor.store a.cursor.store from ⟨apart,rfl,fun _ _ _ _ => rfl⟩)
        exact ih fn stack (by change a.index+1+(j+1) ≤ (Fn.chat.counts a.label).length; omega) kept.1 kept.2.1
      · cases go

private theorem mainStack : ChatStack mainCaller := ⟨[],rfl,by intro fr h; cases h⟩

private theorem Walk.files {n a b} (w : Walk n a b) {m} (files : Files m a.cursor.store) :
    Files m b.cursor.store := by
  induction w with
  | done => exact files
  | step h body go tail ih => exact ih (body.next files go)

def WalkLe (bound : Nat) (t u : Thread KernelData) : Prop :=
  Basic.Space.FilesApart t.cursor.store → ∃ n, n ≤ bound ∧
    Walk n (t.withStack (t.stack ++ mainCaller)) (u.withStack (u.stack ++ mainCaller))

theorem WalkLe.steps {B t u} (h : WalkLe B t u) (apart : Basic.Space.FilesApart t.cursor.store) :
    StepsLe image B (t.withStack (t.stack ++ mainCaller)) (u.withStack (u.stack ++ mainCaller)) := by
  obtain ⟨n,le,walk⟩ := h apart
  exact ⟨n,le,walk.steps⟩

theorem WalkLe.trans {B C t u v} (h : WalkLe B t u) (k : WalkLe C u v) : WalkLe (B+C) t v := by
  intro apart
  obtain ⟨i,hi,one⟩ := h apart
  have frame := one.files (m := t.cursor.store) ⟨apart,rfl,fun _ _ _ _ => rfl⟩
  obtain ⟨j,hj,two⟩ := k frame.1
  exact ⟨i+j,Nat.add_le_add hi hj,one.trans two⟩

theorem WalkLe.mono {B C t u} (h : WalkLe B t u) (le : B ≤ C) : WalkLe C t u := by
  intro apart
  obtain ⟨n,hn,walk⟩ := h apart
  exact ⟨n,Nat.le_trans hn le,walk⟩
private theorem keep13 : BodyKeeps (Fn.chat.b13 place_chat) := by check_file_body Fn.chat.b13
private theorem keep14 : BodyKeeps (Fn.chat.b14 place_chat) := by check_file_body Fn.chat.b14
private theorem keep15 : BodyKeeps (Fn.chat.b15 place_chat) := by check_file_body Fn.chat.b15
private theorem keep16 : BodyKeeps (Fn.chat.b16 place_chat) := by check_file_body Fn.chat.b16
private theorem keep17 : BodyKeeps (Fn.chat.b17 place_chat) := by check_file_body Fn.chat.b17
private theorem keep18 : BodyKeeps (Fn.chat.b18 place_chat) := by check_file_body Fn.chat.b18
private theorem keep36 : BodyKeeps (Fn.chat.b36 place_chat) := by check_file_body Fn.chat.b36
private theorem keep37 : BodyKeeps (Fn.chat.b37 place_chat) := by check_file_body Fn.chat.b37
private theorem keep38 : BodyKeeps (Fn.chat.b38 place_chat) := by check_file_body Fn.chat.b38
private theorem keep39 : BodyKeeps (Fn.chat.b39 place_chat) := by check_file_body Fn.chat.b39
private theorem keep40 : BodyKeeps (Fn.chat.b40 place_chat) := by check_file_body Fn.chat.b40
private theorem keep41 : BodyKeeps (Fn.chat.b41 place_chat) := by check_file_body Fn.chat.b41

theorem chatBlockRun {t u : Thread KernelData} {B} (fn : t.fn = "chat")
    (idx : t.index = 0) (stack : t.stack = [])
    (go : t.blockStep image = .next u) (body : BodyKeeps t.cursor.body)
    (pos : 0 < (Fn.chat.counts t.label).length) (cost : max 1 (Fn.chat.counts t.label).length ≤ B) :
    WalkLe B t u := by
  intro apart
  have hit : image.func t.fn = some (Fn.chat.ir place_chat) := fn ▸ ForwardSite.lookup
  have path := (StepsN.of_blockStep hit go).append mainCaller
  refine ⟨_,?_,chatBlock path fn ?_ ?_ body apart⟩
  · change max 1 ((Fn.chat.counts t.label).length - t.index) ≤ B
    simpa only [idx,Nat.sub_zero] using cost
  · change ChatStack (t.stack ++ mainCaller)
    simpa only [stack,List.nil_append] using mainStack
  · change t.index + max 1 ((Fn.chat.counts t.label).length - t.index) ≤ (Fn.chat.counts t.label).length
    simp only [idx,Nat.sub_zero,Nat.zero_add]
    omega

open Compute.Greedy
theorem setupBlock {s v m u B} (go : (ForwardSite.block s v m).blockStep image = .next u)
    (cost : max 1 (Fn.chat.counts (ForwardSite.label s)).length ≤ B) :
    WalkLe B (ForwardSite.block s v m) u :=
  chatBlockRun rfl rfl rfl go (by cases s <;> first | exact keep13 | exact keep36)
    (by change 0 < (Fn.chat.counts (ForwardSite.label s)).length; cases s <;> decide) cost

theorem phaseBlock {s : Compute.Greedy.Site} {p : Phase} {v m u B} (active : p ≠ .finish)
    (go : (s.atPhase p place_chat v m).blockStep image = .next u)
    (cost : max 1 (Fn.chat.counts (s.label p)).length ≤ B) :
    WalkLe B (s.atPhase p place_chat v m) u :=
  chatBlockRun rfl rfl rfl go (by
    cases s <;> cases p <;> first | contradiction | exact keep14 | exact keep15 | exact keep16 | exact keep17 | exact keep18 | exact keep37 | exact keep38 | exact keep39 | exact keep40 | exact keep41)
    (by change 0 < (Fn.chat.counts (s.label p)).length; cases s <;> cases p <;> decide) cost

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
