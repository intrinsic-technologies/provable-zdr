import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.Call

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Parts.Chat
open Parts.Chat.NativePrompt ScratchDepth.Interior

set_option maxRecDepth 16000

/-- The null-store address and the scaled index remain represented in the
    retimed thread on its actual caller stack. -/
theorem faultResult {l ds H} {t : Selection} {p x}
    (src : SelectedAt l ds H t p x)
    (fault : FaultInputAtPos l (atPrefix l ds))
    (null : ¬ QuantBuffersNonNull t.m (mainBase (atPrefix l ds) + 80)) :
    ∃ n u, 0 < n ∧ Walk n ((ForwardSite.block t.site t.v t.m).withStack mainCaller) u ∧ Ordinary u ∧
      ∀ {k rs}, TimersExpired u.cursor.store k → Public.history.holds rs →
        ChatFault l Img.instrs.knows l.tid (u.withStore k) rs := by
  obtain ⟨phase,epoch,user,short,_,selected,mem,_,run,mark⟩ := src
  have same : t.m = x.machine.external := (running_relation mark.agrees run).store
  have alive : ChatPersistent l (atPrefix l ds) t.m := same ▸ mark.persistent
  have input := fault selected mem alive short null
  let c := ForwardSite.call t.site t.v t.m
  let enter := Compute.Forward.Scores.atBlock 0 (Img.Fn.forward.b0 Img.place_forward) c.args c.mem
  have ready : Compute.Forward.Run.FaultPre c (ForwardSite.position t.site t.v).toNat (ForwardSite.token t.site t.v).toNat := by
    cases input with
    | xq q sc h => exact .xq q sc h.forward
    | hq file q sc hq hs h => exact .hq file q sc hq hs h.forward
  have rd : Readable t.m (word t.v 4+24) 8 := by cases input with | xq _ _ h => exact h.model | hq _ _ _ _ _ h => exact h.model
  have wr : Writable Img.code t.m (word t.v 4-8) 8 := by cases input with | xq _ _ h => exact h.push | hq _ _ _ _ _ h => exact h.push
  have lookup : Img.image.func "forward" = some (Img.Fn.forward.ir Img.place_forward) := by rfl
  have first : Thread.enterFn Img.image "forward" c.args c.mem [] = some enter := by
    rw [Thread.enterFn_of_func lookup,Thread.enter_of_func lookup]; rfl
  obtain ⟨site,k,u,W,_,inner,innerKept,atSite⟩ := Compute.Forward.Run.forwardFault ready
  obtain ⟨n,positive,walk,labels,_⟩ := forwardPrefix rd wr first inner mark.agrees run (same ▸ mark.phys.kernel.filesApart)
  have kept := (KeptBytes.store t.m (word t.v 4-8) (ForwardSite.pc t.site)).trans innerKept
  let frames := u.stack ++ (forwardFrames t.site ++ mainCaller)
  refine ⟨n+k,u.withStack frames,by omega,walk,labels,?_⟩
  intro k rs elapsed history
  have space : Memory.space k = Memory.space t.m :=
    (congrArg (·.getD {}) elapsed.memory.1).trans kept.space
  obtain ⟨atFault,index⟩ := atSite frames k (space ▸ alive.zero)
  obtain ⟨_,backing⟩ := kept.eq
  have task : CallsTaskEntry u.cursor.store l.tid :=
    mem.task.of_tasks (by rw [backing]) (by rw [backing])
  have current : k.current = some l.tid := elapsed.memory.2.2.1.trans task.current
  have process := Llama2c.BuildTokenizer.Encode.faultProcessAfterTimers (alive.process.kept kept) elapsed
  exact ⟨rfl,site.thread atFault index current process (space ▸ alive.low),
    .inr ⟨site,atFault,index⟩,history⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
