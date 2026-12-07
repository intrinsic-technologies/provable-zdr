import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ChatEndpoint
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.InstructionHistory
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.OrdinaryCut
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Thread
import ProvableZdr.Llama2c.CallLegs.LinkedReentry

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng
open Cleanup.InstructionFacts
set_option maxRecDepth 14000

structure ModeSource (l : Launch) (ds : List Decision) (H : HeapState) (g : KernelState) : Prop where
  timed : Retimed l ds H g
  object : SamplerBackSlot l ds H g

theorem ModeSource.start {l ds H} (cut : CutState l .samplerBack ds H)
    (at_ : At l .samplerBack (atPrefix l ds)) : ModeSource l ds H (atPrefix l ds) :=
  ⟨Retimed.start (by decide) cut at_,cut.extra.1⟩

theorem ModeSource.expired {l ds H g} (src : ModeSource l ds H g) (e : Expiration)
    (armed : e.armed g.external) : ModeSource l ds H (e.atState g) := by
  obtain ⟨objects,fields,closed,allocated,distinct⟩ := src.object
  exact ⟨src.timed.expired e armed objects.noFiles,e.tokenized objects armed,
    ⟨fields.vocab,fields.options,fields.seed⟩,closed,allocated,distinct⟩

theorem ModeSource.layout {l ds H g} (src : ModeSource l ds H g) :
    LegPlans.Layout .chat (argsOf (Machine.ThreadContext.capture g)) g.external := by
  let base := reg g .rsp
  have sp : word (argsOf (Machine.ThreadContext.capture g)) 4=base := by simp only [word,argsOf_get]; rfl
  have r12 : word (argsOf (Machine.ThreadContext.capture g)) 12=reg g .r12 := by simp only [word,argsOf_get]; rfl
  have objects := src.object.1
  have win := objects.heap.window
  have rd := win.readAt (by decide : 968≤32712) (by decide : 64≤968+56)
  have wr := win.writeAt (by decide : 912≤32712) (by decide : 8≤912)
  have at56 : base+56=(base+968)-912 := by bv_omega
  dsimp only [LegPlans.Layout]
  rw [sp]
  refine ⟨_,objects.mode,?_,at56 ▸ wr,objects.user,objects.system,?_⟩
  · change Readable g.external ((base+968)-968) 64 at rd
    rw [BitVec.add_sub_cancel] at rd
    exact rd
  · rw [r12,objects.steps]; rfl

/-- At the physical chat CALL, the prefix and original saved frame accompany
the three application objects and the allocator's returned probabilities. -/
theorem chatBoundaryAtCall {l ds H g x y turns inside c frames} (cut : CutState l .samplerBack ds H)
    (src : ModeSource l ds H g) (entry : atPrefix l ds=x.machine)
    (normal : (Ladder.trace P l.initial ds).ending=.exhausted) (walk : Travel Img.instrs x inside turns y)
    (args : LegPlans.ChatArgs (argsOf (Machine.ThreadContext.capture g)) g.external c)
    (ret : c.ret=0x401293)
    (active : AtThread l.tid y ⟨"chat",0,0,⟨c.args,Img.Fn.chat.b0 Img.place_chat,c.mem⟩,frames⟩) :
    SiteBoundary l .chat (ds++turns) := by
  obtain ⟨ex,endpoint,ordinary⟩ := walk.prefix normal entry
  have rel := active.relation
  obtain ⟨slot,layout,stack,bx,bp,sampler,user,system,limit⟩ := chatEndpoint src.object args ret rel
  obtain ⟨e,found,rip⟩ := rel.boundary.rip
  change Img.image.entry "chat"=some e at found
  have fn : Img.image.entry "chat"=some ⟨Img.Fn.chat.fn,Img.place_chat⟩ :=
    Image.ofList_entry (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.chat.fn,Img.place_chat⟩) (i:=27) rfl
  cases Option.some.inj (found.symm.trans fn)
  have pc : (Machine.ThreadContext.capture y.machine).RIP=Cut.chat.pc := rip
  have atPC : AtPC l y.machine Cut.chat.pc :=
    ⟨⟨_,ex,endpoint⟩,active.running.current,active.running.user,pc⟩
  have ready := Reentry.ofRunning Img.instrs rfl active.agrees active.running .chat pc
  have base := src.timed.base
  have frame : KeptBytes g.external y.machine.external [(reg g .rsp-8,8),(reg g .rsp+56,8)] := by
    have stored : c.mem=y.machine.external := rel.store
    have sp : word (argsOf (Machine.ThreadContext.capture g)) 4=reg g .rsp := by
      simp only [word,argsOf_get]; rfl
    rw [←stored,←sp]
    exact args.writes
  rw [base] at frame
  have stackBase := stack.trans base
  apply mainCallBoundary .chat cut src.timed ordinary ex
  · exact endpoint ▸ atPC
  · exact endpoint ▸ layout
  · exact endpoint ▸ ready
  · exact ⟨endpoint ▸ slot, ReceiptPagesAt.afterGap cut.extra.2
      (CallLegs.OrdinaryTravel.noReturn ordinary cut.closed.noCrossing)⟩
  · exact base ▸ src.object.1.toMainLocalsMem
  · exact endpoint ▸ (stackBase ▸ slot.locals)
  · exact endpoint ▸ stackBase
  · change reg _ .rdi=_ ∧ reg _ .rsi=_ ∧ reg _ .rdx=_ ∧ reg _ .rcx=_ ∧ reg _ .r8=_ ∧ reg _ .r9=_
    rw [endpoint,←base]
    exact ⟨bx,bp,sampler,user,system,limit⟩
  · exact endpoint ▸ frame
  · exact fun _ => chatWritesInMain

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
