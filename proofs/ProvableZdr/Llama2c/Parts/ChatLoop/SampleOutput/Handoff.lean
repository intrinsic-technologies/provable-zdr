import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Route
import ProvableZdr.Llama2c.ChatLoop.HeapVisitCarry

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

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

/-- The selected registers, the post-increment counters and the byte budget
    refer to the same sample across all three branches. -/
structure CounterFacts (l : Launch) (ds : List Decision) (H : HeapState) (t : Selection)
    (out : Regs) : Prop where
  short : t.pos < 512
  visits : t.visits ≤ t.pos + 1
  selected : Loop.Selected ((chatActivationAt l ds H).loop t.tokens) t.site t.pos t.fresh t.v t.m
  sampled : ForwardSite.Sampled t.site t.v out t.m

theorem CounterFacts.index {l ds H t out} (f : CounterFacts l ds H t out) :
    Assistant.index out = Assistant.index t.v := congrArg (BitVec.setWidth 32) f.sampled.rbx

theorem CounterFacts.length {l ds H t out} (f : CounterFacts l ds H t out) :
    Assistant.length out = Assistant.length t.v := congrArg (BitVec.setWidth 32) f.sampled.r12

theorem CounterFacts.cost {l ds H t out} (f : CounterFacts l ds H t out)
    {piece : Nat} (small : piece ≤ Llama2c.maxPiece) :
    prefixLimit t.pos + Output.guideBytes t.pos t.fresh +
        Output.actionBytes piece (Output.action (Output.pending out) (Output.eos t.site out))
      ≤ prefixLimit (t.pos + 1) := by
  rw [Nat.add_assoc, Output.routeCharge _ _ _ _ _ f.sampled.token]
  apply Llama2c.ChatLoop.advance (Nat.le_refl _) small _ (Nat.le_refl _)
  intro fresh
  rw [f.index, f.length]
  exact f.selected.forced fresh

theorem CounterFacts.limit {l ds H t out} (f : CounterFacts l ds H t out)
    {p x w m phase epoch user} (atLimit : Loop.AtLimit t.site out w)
    (mem : Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop t.tokens)
      m t.J phase epoch user (t.pos + 1))
    (count : memLoad m (Alloc.sp (chatActivationAt l ds H).caller + 92) 32 = Assistant.length t.v)
    (spent : Loop.pipeSpent l m ≤ prefixLimit (t.pos+1))
    (run : Running x l.tid (Output.atAction t.site .next w m mainCaller))
    (mark : Mark l ds t.J t.visits p x) : StageAt l ds H .limit p x := by
  have pos := Loop.progress f.sampled atLimit (f.selected.position ▸ f.short)
  refine ⟨t.tokens,t.site,t.pos,out,w,m,t.J,phase,epoch,user,f.short,
    pos.1.trans (congrArg (· + 1) f.selected.position),atLimit,?_,mem,run,mark.loopCut f.visits⟩
  refine ⟨⟨t.J,phase,epoch,user,mem⟩,atLimit.stack.trans (f.sampled.stack.trans f.selected.stack),
    atLimit.sampler.trans (f.sampled.sampler.trans f.selected.sampler),
    atLimit.controls.trans (f.sampled.controls.trans f.selected.controls),?_,
    atLimit.count.trans (f.length.trans count.symm),?_,pos.2.2,spent⟩
  · rw [atLimit.df,f.sampled.df]
    exact f.selected.df
  · rw [atLimit.bx,atLimit.count,f.index,f.length]
    exact f.selected.indexBound

theorem loadTimes {a b} (t : TimersExpired a b) (ptr : BitVec 64) (bits : Nat) :
    memLoad b ptr bits = memLoad a ptr bits := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem mapChunk {mode l ds J visits p x mid dest}
    (first : Chunk mode l ds J visits mid p x)
    (next : ∀ {q y}, mid q y → dest q y) : Chunk mode l ds J visits dest p x := by
  obtain ⟨live,here,step⟩ := first
  exact ⟨live,here,fun h => ⟨(step h).1, fun stop go eff => ((step h).2 stop go eff).imp_right next⟩⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
