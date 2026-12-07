import ProvableZdr.Llama2c.RunState.Machine.BackReturn
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnMemory
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix
import ProvableZdr.Llama2c.CallLegs.LinkedReentry
import ProvableZdr.Llama2c.CallLegs.RowFrame

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.Main

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

private theorem savedLater {l ds d t} (saved : Saved l .transformerBack ds)
    (sp : reg t .rsp=reg (atPrefix l ds) .rsp) (at_ : atPrefix l (ds++[d])=t)
    (stores : ReturnStores (atPrefix l ds).external t.external) : Saved l .transformerBack (ds++[d]) := by
  obtain ⟨entered,tail,history,main,_,depth,ret,bank⟩ := saved
  refine ⟨entered,tail++[d],(congrArg (· ++ [d]) history).trans (List.append_assoc ..),main,trivial,?_,?_,?_⟩
  · rw [at_,sp];exact depth
  · rw [at_];exact stores.words ret
  · intro w hw;rw [at_];exact stores.words (bank w hw)

/-- When an unrelated timer fires just after the return, the extended trace
    still witnesses the same transformer, heap and physical stack pointer. -/
theorem backAfterTrigger {l s file answers t} (here : Here carry l .transformerBack s)
    (go : Engine.step P s (.trigger file answers)=.next t []) :
    Here carry l .transformerBack t ∧ reg t .rsp=reg s .rsp := by
  obtain ⟨ds,H,ex,rfl,cut⟩ := here.2.1
  let s := atPrefix l ds
  let d := Decision.trigger file answers
  rcases engine_trigger_every P s file answers with reject|⟨timer,st,dl,tm,found,target,armed,fire,_⟩
  · rw [reject] at go;cases go
  rw [fire] at go;cases go
  let z := {s with external:=expiredKernel s.external file st dl tm}
  have stores : ReturnStores s.external z.external := .expire .start found target armed tm
  have away : publicRequest s s.RIP=none := by
    change publicRequest s (ThreadContext.capture s).RIP=none
    rw [here.1.1.rip];rfl
  obtain ⟨span,at_⟩ := (OutsidePrefix.start ex).next (d:=d) (by simpa only [List.append_nil] using fire)
    (by simpa only [List.append_nil] using away)
  change OutsidePrefix l ds [d] at span
  change atPrefix l (ds++[d])=z at at_
  have re := cut.reentry
  have reentry : Reentry z := ⟨re.cpl,re.thread,re.processor.external _,re.syscall.external _,
    fun image linked task selected => re.code image linked task selected⟩
  have old : BuildTokenizerSampler.TransformerBackSlot l ds H s := cut.extra
  have history : TimersExpired s.external z.external := (TimersExpired.refl _).appendExpiry tm found target armed
  have shifted := backSlotAfterExpiries s history old
  have frontBound : ∀ K ns k, Receipts l (ds++[d]) K ns k →
      K.dataPages ≤ (throughState.reverse.map Budget.need).sum := by
    intro K ns k receipt
    exact cut.extra.frontBound K ns k
      (BuildTokenizerSampler.receiptsBeforeGap receipt
        (OrdinaryTravel.noReturn span.noEntry cut.closed.noCrossing))
  have slot : BuildTokenizerSampler.TransformerBackSlot l (ds++[d]) H z :=
    ⟨shifted.toMainLocals,shifted.built,cut.closed.travel ⟨_,rfl⟩ span.noEntry,frontBound,
      shifted.path,shifted.modelFd,shifted.freeFd,shifted.unmapped,shifted.zero,shifted.control,shifted.compute⟩
  have layout : Cut.transformerBack.layout l z :=
    ⟨stores.words here.1.2.1.1,stores.words here.1.2.1.2⟩
  have endStores : ReturnStores s.external (atPrefix l (ds++[d])).external := at_ ▸ stores
  have bd : SiteBoundary l .transformerBack (ds++[d]) := endStores.boundary cut (by decide) here.1 span
    (at_ ▸ here.1.1.current) (at_ ▸ here.1.1.user) (at_ ▸ here.1.1.rip) (at_ ▸ layout)
    cut.budget (at_ ▸ reentry) (savedLater cut.saved (t:=z) rfl at_ stores) (at_ ▸ slot)
  refine ⟨?_,rfl⟩
  change Here carry l .transformerBack z
  rw [←at_]
  exact bd.1

end ProvableZdr.Llama2c.RunState.Machine
