import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.Normal
import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Output
import ProvableZdr.Llama2c.ChatLoop.HeapVisitCarry

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

set_option maxRecDepth 16000

private theorem loadTimes {m k} (elapsed : TimersExpired m k) (ptr : BitVec 64) (bits : Nat) :
    memLoad k ptr bits = memLoad m ptr bits := by
  induction elapsed with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem spentTimes {a b} (t : TimersExpired a b) (l : Launch) :
    Loop.pipeSpent l b = Loop.pipeSpent l a := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem heldTimes {l ds H tokens m J ph epoch user pos k}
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

private theorem piecesTimes {m k tok} (elapsed : TimersExpired m k) (pieces : BytePiecesOk m tok) :
    BytePiecesOk k tok := by
  intro byte
  rw [loadTimes elapsed, loadTimes elapsed (Decode.byteAddress tok byte + 1)]
  exact pieces byte

/-- Data needed at the end of the untimed model execution. Keep the same loop
    visit while the native transport accounts for timer deliveries. -/
structure Result (l : Launch) (ds : List Decision) (H : HeapState) (t : Selection)
    (out : Regs) (store : KernelData) : Prop where
  sampled : ForwardSite.Sampled t.site t.v out t.m
  held : ∃ phase epoch user, Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop t.tokens)
    store t.J phase epoch user (t.pos + 1)
  count : memLoad store (Alloc.sp (chatCaller (atPrefix l ds)) + 92) 32 = Assistant.length t.v
  pieces : BytePiecesOk store (word (chatCaller (atPrefix l ds)).args 6)
  alive : ChatPersistent l (atPrefix l ds) store
  spent : Loop.pipeSpent l store = Loop.pipeSpent l t.m
  slot : memLoad store (mainBase (atPrefix l ds) + 384) 64 =
    memLoad t.m (mainBase (atPrefix l ds) + 384) 64

theorem normalResult {l ds H} {t : Selection} {p x}
    (src : SelectedAt l ds H t p x)
    (model : ChatPositionModelAtPos l (atPrefix l ds))
    (nonnull : QuantBuffersNonNull t.m (mainBase (atPrefix l ds) + 80)) :
    ∃ out store n,
      Walk n ((ForwardSite.block t.site t.v t.m).withStack mainCaller)
        ((t.site.atPhase .finish Img.place_chat out store).withStack mainCaller) ∧
      Result l ds H t out store := by
  obtain ⟨phase,epoch,user,short,_,selected,mem,_,run,mark⟩ := src
  have same : t.m = x.machine.external := (running_relation mark.agrees run).store
  obtain ⟨arrays,writes,admits,layout,text,apart,buffer,retain⟩ :=
    model selected mem (same ▸ mark.persistent) short nonnull
  obtain ⟨out,store,n,steps,sampled,frame⟩ := sampleChecked admits mark.agrees run (same ▸ mark.phys.kernel.filesApart)
  obtain ⟨held,count,spent⟩ := mem.toPipeMemoryAt.afterWrites rfl frame layout text apart buffer
  obtain ⟨per,pieces,visit,slot⟩ := retain store frame
  have sorted : ((chatActivationAt l ds H).loop t.tokens).sortedSlot = mainBase (atPrefix l ds) + 384 := by
    change (chatCaller (atPrefix l ds)).rsp + 8 + 384 = _
    rw [chatCaller_rsp]
    rfl
  have reserve := mem.reserve
  rw [sorted] at reserve
  refine ⟨out,store,n,steps,sampled,⟨phase,epoch,user,held,visit,?_⟩,
    count.trans selected.count.symm,pieces,per,spent,slot⟩
  rw [sorted]
  exact encodeReserve.transport reserve (currentProcess_of_kept_pw frame) slot

theorem Result.handoff {l ds H t p x q y out store}
    (r : Result l ds H t out store) (src : SelectedAt l ds H t p x)
    (cur : Cursor l ds t.J t.visits q y)
    (run : Running y l.tid ((t.site.atPhase .finish Img.place_chat out y.machine.external).withStack mainCaller))
    (elapsed : TimersExpired store y.machine.external) :
    SampledAt l ds H t q y := by
  obtain ⟨_,_,_,short,visits,selected,_,spent,old,mark⟩ := src
  obtain ⟨phase,epoch,user,mem⟩ := r.held
  have held := heldTimes r.alive mem elapsed
  have same : t.m = x.machine.external := (running_relation mark.agrees old).store
  refine ⟨out,y.machine.external,phase,epoch,user,short,visits,selected,r.sampled,held,
    (loadTimes elapsed _ _).trans r.count,piecesTimes elapsed r.pieces,?_,run,
    cur.mark (r.alive.afterTimers elapsed) held.heap ?_⟩
  · rwa [spentTimes elapsed, r.spent]
  · rw [loadTimes elapsed, r.slot, same]
    exact mark.sorted

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
