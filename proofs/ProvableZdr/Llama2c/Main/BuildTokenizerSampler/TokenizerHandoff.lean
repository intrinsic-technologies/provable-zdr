import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerProgram
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.OrdinaryCut
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.InstructionHistory
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Thread
import ProvableZdr.Llama2c.CallLegs.LinkedReentry

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng
open Cleanup.InstructionFacts
set_option maxHeartbeats 1400000

set_option maxRecDepth 18000

structure TokenizerSource (l : Launch) (ds : List Decision) (H : HeapState) (g : KernelState) : Prop where
  timed : Retimed l ds H g
  object : TransformerBackSlot l ds H g
  dimensions : Cut.transformerBack.layout l g

theorem TokenizerSource.start {l ds H} (before : CutState l .transformerBack ds H)
    (at_ : At l .transformerBack (atPrefix l ds)) : TokenizerSource l ds H (atPrefix l ds) :=
  ⟨Retimed.start (by decide) before at_,before.extra,at_.2.1⟩

theorem TokenizerSource.expired {l ds H g} (src : TokenizerSource l ds H g)
    (e : Expiration) (armed : e.armed g.external) : TokenizerSource l ds H (e.atState g) := by
  have old := src.object
  have main : MainLocals l H (e.atState g) (reg g .rsp) :=
    ⟨e.locals old.toMainLocalsMem armed,old.steps,old.seed,old.options,old.transformer⟩
  have tr := old.built
  have c := old.compute
  exact ⟨src.timed.expired e armed old.noFiles,⟨main,
    ⟨tr.object,tr.owns,tr.distinct,tr.classifier,tr.fd,e.descriptor armed tr.descriptor,tr.length,tr.mapping⟩,
    old.prior,old.frontBound,old.path,e.descriptor armed old.modelFd,old.freeFd,old.unmapped,old.zero,
    old.control,c.of_space_backing rfl rfl⟩,src.dimensions⟩

theorem TokenizerSource.layout {l ds H g} (src : TokenizerSource l ds H g) :
    TokenizerLayout (argsOf (Machine.ThreadContext.capture g)) g.external :=
  by
    let base := reg g .rsp
    let v := argsOf (Machine.ThreadContext.capture g)
    have sp : word v 4=base := by simp only [v,word,argsOf_get]; rfl
    have steps : word v 12=reg g .r12 := by simp only [v,word,argsOf_get]; rfl
    have win := src.object.heap.window
    have atOffset (off : Nat) (hi : off≤968) : base+BitVec.ofNat 64 off=(base+968)-BitVec.ofNat 64 (968-off) := by
      rw [←BitVec.ofNat_sub_ofNat_of_le 968 off (by omega) hi]; bv_omega
    have read (off n : Nat) (hi : off+n≤968) : Readable g.external (base+BitVec.ofNat 64 off) n := by
      rw [atOffset off (by omega)]; exact win.readAt (by omega) (by omega)
    have load (off : Nat) (hi : off+4≤968) (v : Nat) (fits : v<2^32)
        (w : Composition.Word g (base+BitVec.ofNat 64 off) 4 v) :
        memLoad g.external (base+BitVec.ofNat 64 off) 32=BitVec.ofNat 32 v := by
      apply loadOfWord (read off 4 hi) (by decide) _ w fits
      have addr := win.at_ (by omega : 968-off≤32712)
      change ((base+968)-BitVec.ofNat 64 (968-off)).toNat=(base+968).toNat-(968-off) at addr
      rw [atOffset off (by omega),addr]
      have top := src.object.top
      dsimp only [base] at *
      omega
    change TokenizerLayout v g.external
    unfold TokenizerLayout
    rw [sp,steps,src.object.steps]
    exact ⟨rfl,read 104 4 (by decide),load 104 (by decide) 4096 (by decide) src.dimensions.1,
      read 16 8 (by decide),read 100 4 (by decide),load 100 (by decide) 32000 (by decide) src.dimensions.2,src.object.mode.retWrite⟩

private theorem tokenizerAddress {tid y c} (active : AtThread tid y (tokenizerTarget c)) :
    (Machine.ThreadContext.capture y.machine).RIP=Cut.tokenizer.pc := by
  obtain ⟨e,found,rip⟩ := active.relation.boundary.rip
  change Img.image.entry "build_tokenizer"=some e at found
  have fn : Img.image.entry "build_tokenizer"=some ⟨Img.Fn.build_tokenizer.fn,Img.place_build_tokenizer⟩ :=
    Image.ofList_entry (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.build_tokenizer.fn,Img.place_build_tokenizer⟩) (i:=20) rfl
  cases Option.some.inj (found.symm.trans fn)
  exact rip

private theorem tokenizerRegistersAtCall {tid y c} (active : AtThread tid y (tokenizerTarget c)) :
    c.rsp=reg y.machine .rsp ∧ word c.args 7=reg y.machine .rdi ∧
    word c.args 6=reg y.machine .rsi := by
  have same (i : Nat) (hi : i<Reg.count) (listed : (i,i)∈entryMap (Img.Fn.build_tokenizer.live 0)) :
      c.args[i]=(argsOf (Machine.ThreadContext.capture y.machine))[i] := by
    rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
    exact (active.relation.boundary.at_knows i i listed).2
  have atReg (i : Nat) (hi : i<Reg.count) (listed : (i,i)∈entryMap (Img.Fn.build_tokenizer.live 0)) :
      word c.args i hi=word (argsOf (Machine.ThreadContext.capture y.machine)) i hi := by
    exact congrArg (Value.get 64) (same i hi listed)
  refine ⟨?_,?_,?_⟩
  · have sp := atReg 4 (by decide) (by decide +kernel)
    simpa only [word,argsOf_get] using! sp
  · have di := atReg 7 (by decide) (by decide +kernel)
    simpa only [word,argsOf_get] using! di
  · have si := atReg 6 (by decide) (by decide +kernel)
    simpa only [word,argsOf_get] using! si

private theorem pathWordKept {l H s base m} (loc : MainLocalsMem l H s base)
    (fr : KeptBytes s.external m [(base-8,8)]) :
    memLoad m (base+16) 64=memLoad s.external (base+16) 64 := by
  have top := loc.heap.window.high
  have low := loc.heap.window.low
  have pos := loc.heap.window.at_ (by decide : 968≤32712)
  change ((base+968)-968).toNat=(base+968).toNat-968 at pos
  simp only [BitVec.add_sub_cancel] at pos
  have pushed : (base-8).toNat=base.toNat-8 := rsp_sub_toNat loc.mode.low
  have addr : (base+16).toNat=base.toNat+16 :=
    toNat_add_ofNat (a:=base) (n:=969) (by omega) (by decide : 16<969)
  apply fr.load_disj loc.heap.window.injective (by rw [addr]; omega)
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨by dsimp; omega,.inr (by change (base-8).toNat+8≤_; rw [addr]; omega)⟩

private theorem tokenizerBoundaryAtTarget {l ds H g x y turns inside c} (cut : CutState l .transformerBack ds H)
    (src : TokenizerSource l ds H g) (entry : atPrefix l ds=x.machine)
    (normal : (Ladder.trace P l.initial ds).ending=.exhausted) (walk : Travel Img.instrs x inside turns y)
    (args : TokenizerArguments (argsOf (Machine.ThreadContext.capture g)) g.external c)
    (ret : c.ret=0x401220) (active : AtThread l.tid y (tokenizerTarget c)) :
    SiteBoundary l .tokenizer (ds++turns) := by
  obtain ⟨ex,endpoint,ordinary⟩ := walk.prefix normal entry
  have rel := active.relation
  have slot := tokenizerEndpoint src.object args.1 args.2 ret rel
  have layout : Cut.tokenizer.layout l y.machine := ⟨slot.ret,slot.vocab⟩
  have pc := tokenizerAddress active
  obtain ⟨stack,di,si⟩ := tokenizerRegistersAtCall active
  let base := reg g .rsp
  have root : word (argsOf (Machine.ThreadContext.capture g)) 4=base := by simp only [word,argsOf_get]; rfl
  have stackBase : reg y.machine .rsp+8=reg (atPrefix l ds) .rsp := by
    rw [←stack,args.1.stack,root,BitVec.sub_add_cancel]
    exact src.timed.base
  have stored : y.machine.external=memStore g.external (base-8) LegPlans.Site.tokenizer.pc := by
    rw [←root]; exact rel.store.symm.trans args.1.store
  have fr : KeptBytes g.external y.machine.external [(base-8,8)] := by
    rw [stored]; exact KeptBytes.store ..
  have arg : reg y.machine .rdi=base+368 := di.symm.trans (args.1.obj.trans (congrArg (fun b : BitVec 64 => b+368) root))
  have name : reg y.machine .rsi=memLoad g.external (base+16) 64 := si.symm.trans (args.1.path.trans (congrArg (fun b : BitVec 64 => memLoad g.external (b+16) 64) root))
  have sourceBase : base=reg (atPrefix l ds) .rsp := src.timed.base
  have kept := pathWordKept src.object.toMainLocalsMem fr
  have atPC : AtPC l y.machine Cut.tokenizer.pc := ⟨⟨_,ex,endpoint⟩,active.running.current,active.running.user,pc⟩
  have ready := Reentry.ofRunning Img.instrs rfl active.agrees active.running .tokenizer pc
  apply mainCallBoundary (g:=g) (W:=[(base-8,8)]) (turns:=turns) .tokenizer cut src.timed ordinary ex
  · exact endpoint ▸ atPC
  · exact endpoint ▸ layout
  · exact endpoint ▸ ready
  · refine ⟨endpoint ▸ slot,?_⟩
    intro J fixed k history
    exact cut.extra.frontBound J fixed k
      (receiptsBeforeGap history (CallLegs.OrdinaryTravel.noReturn ordinary cut.closed.noCrossing))
  · rw [←sourceBase]; exact src.object.toMainLocalsMem
  · rw [endpoint,←stackBase]; exact slot.toMainLocalsMem
  · exact endpoint ▸ stackBase
  · change reg (atPrefix l (ds++turns)) .rdi=reg (atPrefix l ds) .rsp+368 ∧
      reg (atPrefix l (ds++turns)) .rsi=memLoad (atPrefix l (ds++turns)).external (reg (atPrefix l ds) .rsp+16) 64
    rw [endpoint,←sourceBase]
    exact ⟨arg,name.trans kept.symm⟩
  · exact endpoint ▸ fr
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact .inl (congrArg (fun b : BitVec 64 => ((b-8,8) : Range)) sourceBase)

theorem tokenizerHandoff {l ds H g x y turns u inside} (cut : CutState l .transformerBack ds H)
    (src : TokenizerSource l ds H g) (entry : atPrefix l ds=x.machine)
    (normal : (Ladder.trace P l.initial ds).ending=.exhausted) (walk : Travel Img.instrs x inside turns y)
    (run : StepsN Img.image 10 (tokenizerSource g) u) (active : AtThread l.tid y u) :
    SiteBoundary l .tokenizer (ds++turns) := by
  obtain ⟨c,args,ret,path⟩ := tokenizerProgram src.layout src.timed.kernel.filesApart
  have eq := Musl.Fmt.Scan.stepsPrefix' run path (Nat.le_refl 10)
  cases eq
  exact tokenizerBoundaryAtTarget cut src entry normal walk args ret active

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
