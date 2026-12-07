import ProvableZdr.Llama2c.ChatLoop.QuantizeFaultSite
import ProvableZdr.Llama2c.ChatLoop.ForwardSite
import ProvableZdr.Llama2c.ChatLoop.Loop.Model
import ProvableZdr.Llama2c.ChatLoop.Public.State
import ProvableZdr.Llama2c.Compute.Forward.Run.Fault

namespace ProvableZdr.Llama2c.ChatLoop.ForwardSite

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open Compute.Forward
open Compute.Greedy (Site)

set_option maxRecDepth 14000

/-- Caller-side `ForwardSite` admission when `xq.q = 0 ∨ xq.s = 0`
    (faults in layer 0's QKV `quantize` at `0x401950` or `0x401987`). -/
structure XqFaultInput (s : Site) (v : Regs) (m : KernelData) (q scales : BitVec 64) : Prop where
  model : Readable m (word v 4 + 24) 8
  push : Writable Img.code m (word v 4 - 8) 8
  forward : Run.XqFaultPre (call s v m) (position s v).toNat (token s v).toNat q scales

/-- Caller-side `ForwardSite` admission when `xq` is non-null and `hq.q = 0 ∨ hq.s = 0`
    (faults in layer 0's FFN-down `quantize` at `0x401950` or `0x401987`). -/
structure HqFaultInput (s : Site) (v : Regs) (m : KernelData) (file q scales hq hs : BitVec 64) : Prop where
  model : Readable m (word v 4 + 24) 8
  push : Writable Img.code m (word v 4 - 8) 8
  forward : Run.HqFaultPre (call s v m) (position s v).toNat (token s v).toNat file q scales hq hs

/-- Unified null-quantization-buffer fault admission at either `chat` forward call site. -/
inductive FaultInput (s : Site) (v : Regs) (m : KernelData) : Prop where
  | xq (q scales : BitVec 64) : XqFaultInput s v m q scales → FaultInput s v m
  | hq (file q scales hq hs : BitVec 64) : HqFaultInput s v m file q scales hq hs → FaultInput s v m

private theorem forwardLookup :
    Img.image.func "forward" = some (Img.Fn.forward.ir Img.place_forward) :=
  Image.ofList_func (code := Img.code) Img.namesNodup
    (e := ⟨Img.Fn.forward.fn, Img.place_forward⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

/-- At either `chat` forward site, under `FaultInput`, execution enters `forward` and reaches
    a certified `quantize` null-store fault (`0x401950` or `0x401987`) within `Loop.modelBudget`
    steps, modifying only memory backing. -/
theorem fault {s v m} (p : FaultInput s v m) :
    ∃ (site : Compute.Quantize.NullStore) (n : Nat) (u : Thread KernelData) (W : List Range),
      n ≤ Loop.modelBudget ∧
      StepsN Img.image n (block s v m) u ∧
      KeptBytes m u.cursor.store W ∧
      ∀ (frames : List (Frame KernelData)) (k : KernelData),
        (Memory.space k).mappingAt? 0 = none →
        Llama2c.BuildTokenizer.Encode.FaultAt site.pc 0 ((u.withStack frames).withStore k) ∧
        Llama2c.BuildTokenizer.Represented.WordAt ((u.withStack frames).withStore k) site.indexReg 0 := by
  have hModel : Readable m (word v 4 + 24) 8 := by cases p with | xq _ _ h => exact h.model | hq _ _ _ _ _ h => exact h.model
  have hPush : Writable Img.code m (word v 4 - 8) 8 := by cases p with | xq _ _ h => exact h.push | hq _ _ _ _ _ h => exact h.push
  have hPos : (position s v).toNat < 512 := by
    cases p with
    | xq _ _ h => exact h.forward.position
    | hq _ _ _ _ _ h => exact h.forward.position
  have hPre : Run.FaultPre (call s v m) (position s v).toNat (token s v).toNat := by
    cases p with
    | xq q sc h => exact .xq q sc h.forward
    | hq file q sc hq hs h => exact .hq file q sc hq hs h.forward
  let chatFrame : Frame KernelData := .call "chat" (s.label .temperature) (some ⟨64, pc s⟩)
  have stepCall := setup s hModel hPush
  have enterFwd : Thread.enterFn Img.image "forward" (call s v m).args (call s v m).mem [chatFrame] =
      some ((Compute.Forward.Scores.atBlock 0 (Img.Fn.forward.b0 Img.place_forward)
        (call s v m).args (call s v m).mem).withStack [chatFrame]) := by
    rw [Thread.enterFn_of_func forwardLookup, Thread.enter_of_func forwardLookup]
    rfl
  rw [enterFwd] at stepCall
  change (block s v m).blockStep Img.image =
    .next ((Compute.Forward.Scores.atBlock 0 (Img.Fn.forward.b0 Img.place_forward)
      (call s v m).args (call s v m).mem).withStack [chatFrame]) at stepCall
  have hCount : max 1 (counts (label s)).length ≤ 8 := by cases s <;> decide
  obtain ⟨m0, hm0, path0⟩ := StepsLe.blockAt lookup stepCall hCount
  have pushed : KeptBytes m (call s v m).mem [(word v 4 - 8, 8)] := KeptBytes.store ..
  obtain ⟨site, n1, u, W1, hn1, pathF, keptF, atSite⟩ := Run.forwardFault hPre
  have hBudget : m0 + n1 ≤ Loop.modelBudget := by
    unfold Loop.modelBudget Run.perLayer Heads.Layer.costPerHead at *
    omega
  refine ⟨site, m0 + n1, u.withStack (u.stack ++ [chatFrame]), [(word v 4 - 8, 8)] ++ W1,
    hBudget, path0.trans (pathF.append [chatFrame]), pushed.trans keptF, ?_⟩
  intro frames k hole
  exact atSite frames k hole

/-- Timer-aware `CallsSegment` discharging `LoopPositionStep` / `ChatPositionQuantNullFault`
    when any quantization buffer (`xq.q`, `xq.s`, `hq.q`, `hq.s`) is null. -/
theorem faultSegment
    {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {base acc : List α}
    {a : Public.Activation} {st : Public.Frames}
    {s : Site} {v : Regs} {m : KernelData}
    (input : FaultInput s v m)
    (hole : (Memory.space m).mappingAt? 0 = none)
    (low : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space m))
    (process : Llama2c.BuildTokenizer.FaultProcess m a.tid)
    (task : CallsTaskEntry m a.tid)
    (logged : Public.Logged obs base acc)
    (onFault : ∀ u rs,
      Nonempty (StoreFaultThread Img.instrs.knows Img.image a.tid u) →
      QuantizeFaultSite u →
      Public.history.holds rs →
      a.fault K a.tid u rs) :
    CallsSegment L a.tid obs
      (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
      Loop.modelBudget acc
      ((block s v m).withStack st) := by
  obtain ⟨site, n, u, W, hn, path, kept, atSite⟩ := fault input
  have pathSt := path.append st
  have loc : ExpiryLocalImage Img.image → ExpiryLocal Img.image.code (body s) :=
    fun loc => loc "chat" _ (label s) _ lookup (by cases s <;> rfl)
  refine (CallsInvariant.steps (b := 0) loc pathSt ?_).mono (by omega)
  apply Musl.Stdio.CallReturn.afterExpiries
  intro k elapsed
  have spaceU : Memory.space u.cursor.store = Memory.space m := kept.space
  have spaceK : Memory.space k = Memory.space m :=
    (congrArg (·.getD {}) elapsed.memory.1).trans spaceU
  have ⟨atFault, idx⟩ := atSite (u.stack ++ st) k (spaceK ▸ hole)
  obtain ⟨_, memEq⟩ := kept.eq
  have taskU : CallsTaskEntry u.cursor.store a.tid :=
    task.of_tasks (by rw [memEq]) (by rw [memEq])
  have taskK : CallsTaskEntry k a.tid :=
    taskU.of_tasks elapsed.memory.2.2.1 elapsed.memory.2.2.2
  have procK : Llama2c.BuildTokenizer.FaultProcess k a.tid :=
    Llama2c.BuildTokenizer.Encode.faultProcessAfterTimers (process.kept kept) elapsed
  have cert : Nonempty (StoreFaultThread Img.instrs.knows Img.image a.tid
      ((u.withStack (u.stack ++ st)).withStore k)) :=
    site.thread atFault idx taskK.current procK (spaceK ▸ low)
  obtain ⟨rs, hHist, rfl⟩ := logged
  exact CallsEnd.of_representedStoreFault rfl (Classical.choice cert) (rs := rs)
    (onFault _ rs cert ⟨site, atFault, idx⟩ hHist) rfl

end ProvableZdr.Llama2c.ChatLoop.ForwardSite
