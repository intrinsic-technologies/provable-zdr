import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Stages

import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers

namespace ProvableZdr.Llama2c.Parts.Encode

open LinuxUser Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUserProofs LinuxUserProofs.VM Spec Musl.Stdio Llama2c.BuildTokenizer.Encode

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace SelectEncodeMalloc

/-- Resources that depend on the store at either call block. The register and
    position facts are common to every retiming of this block. -/
private structure Resources (l : Launch) (entry : KernelState) (J : HeapState)
    (v : Visit) (need : Nat) (m : KernelData) : Prop where
  persistent : ChatPersistent l entry m
  extras : ChatEncodeExtras l entry m J need
  stdio : PipeStdioInv l (FileHeap.owns J) [] {l.initial with external := m}
  input : ChatInputAt l {l.initial with external := m} v.phase
  task : CallsTaskEntry m l.tid
  spent : Loop.pipeSpent l m ≤ Loop.pipeSpent l v.outer.mem
  saved : EncodeFrameSaved entry v.outer v.tokens v.bytes v.user m

private theorem Resources.afterTimers {l entry J v need m k}
    (r : Resources l entry J v need m) (elapsed : TimersExpired m k) :
    Resources l entry J v need k := by
  induction elapsed with
  | refl => exact r
  | @expire m _ file desc st dl tm found target armed _ ih =>
    apply ih
    have time := TimersExpired.expire tm found target armed (.refl _)
    have p := r.persistent.afterTimers time
    have f := r.saved
    refine {
      persistent := p
      extras := ⟨mainHeapState_of_local (W := []) r.extras.mainHeap r.persistent.window
        r.persistent.layout rfl rfl (by simp) (fun _ _ _ => rfl),
        r.extras.maxTokenLen, ?_, p.zero, p.low, p.process, r.extras.dataRoom⟩
      stdio := Loop.stdioAfterTimers r.stdio time
      input := Guide.windowAfterTimers time r.input
      task := r.task.of_tasks rfl rfl
      spent := (Guide.spentAfterTimers l time) ▸ r.spent
      saved := {
        eos := f.eos
        ret := f.ret
        bx := f.bx
        bp := f.bp
        r12 := f.r12
        r13 := f.r13
        r14 := f.r14
        r15 := f.r15
        steps := f.steps
        saves := ⟨f.saves.bank, f.saves.ret⟩
        arr := f.arr
        prevUser := f.prevUser
        tr := f.tr
        tok := f.tok
        renderedPtr := f.renderedPtr
        formatPtr := f.formatPtr
        userText := f.userText
        rendered := f.rendered
      } }
    intro t ptr vocab stored nz
    obtain ⟨src,srt,keys⟩ := r.extras.sortedValid t ptr vocab stored nz
    exact ⟨src,⟨srt.read,fun i hi => ⟨(srt.entry i hi).ptr,(srt.entry i hi).str⟩,
      srt.id,srt.inside,srt.covers,srt.order⟩,keys⟩

private theorem loadAfter {m k} (elapsed : TimersExpired m k) (p : Ptr) :
    memLoad k p 64 = memLoad m p 64 := by
  induction elapsed with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem account {l ds J fixed visits p x}
    (ck : ChatCheckpoint l ds p x) (paid : ChatPaid l ds (ds ++ p) J fixed visits) :
    Account l ds J fixed visits p x := by
  refine ⟨⟨ck.exhausted,ck.machine,ck.agrees,ck.phys,ck.history⟩,
    ⟨p,[],by simp,paid,?_⟩,paid.pages,paid.closed⟩
  intro e stop rest eq lt
  have lens := congrArg List.length eq
  simp only [List.length_append,List.length_nil,Nat.add_zero] at lens lt
  omega

private theorem outerSP {l ds H v} (ready : Ready (Visit.ec v l ds H)) :
    v.outer.rsp = (mainBase (atPrefix l ds) + 968) - 3360 := by
  have h := ready.entry.passed
  change Prompt.Encode.Handoff v.site v.caller v.before v.outer.args v.outer.mem v.bytes at h
  have sp : word v.caller 4 = Alloc.sp (chatCaller (atPrefix l ds)) := ready.entry.stack
  change word v.outer.args 4 = _
  rw [h.rsp,sp,chatCaller_sp_eq]
  bv_omega

private theorem floorOfSP {l entry m} (p : ChatPersistent l entry m)
    (n : Nat) (hn : n ≤ 32712) :
    0x401100 ≤ ((mainBase entry + 968) - BitVec.ofNat 64 n).toNat := by
  rw [p.window.at_ hn]
  have base := p.layout.stackBase
  omega

end SelectEncodeMalloc

open SelectEncodeMalloc

/-- Select the typed malloc with its paid heap and caller frame, including retimed inputs. -/
theorem selectEncodeMalloc {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) (encode : ChatEncodeConcreteFacts l ds) : SelectMalloc l ds H := by
  intro a p x blockAt
  obtain ⟨tokens,pos,site,caller,before,outer,c,bytes,user,J,phase,visits,
    posLt,visitsLe,indexVisits,ck,paid,ready,passed,fit,saved,sp,textReg,
    array,obj,count,bos,controls,df,di,slot,extras,stdio,input,task,spent,budget,run⟩ := blockAt
  let v : Visit := {
    tokens := tokens
    pos := pos
    visits := visits
    site := site
    caller := caller
    before := before
    outer := outer
    bytes := bytes
    user := user
    phase := phase
  }
  let entry := atPrefix l ds
  have hReady : Ready (v.ec l ds H) := ready
  have outerSp := outerSP hReady
  have mem : c.mem = x.machine.external := (ScratchDepth.Interior.running_relation ck.agrees run).store
  have pers : ChatPersistent l entry c.mem := mem ▸ ck.persistent
  have tok : word (chatCaller entry).args 6 = mainBase entry + 368 := by
    have eqn : word (chatCaller entry).args 6 = reg entry .rsi := by
      simp only [chatCaller,word,argsOf_get]; rfl
    exact eqn.trans (chatEntryRegs cut).2.1
  have fs : word (chatCaller entry).args 53 = 0x418078 := cut.extra.locals.fs
  have context : Context l ds H v := {
    ready := ready
    caller := passed
    outerFloor := outerSp ▸ floorOfSP pers 3360 (by decide)
    tokenizer := tok
    fit := fit
    pos := posLt
    visits := visitsLe
    budget := budget
  }
  have floor : 0x401100 ≤ (c.rsp - 8).toNat := by
    have eqn : c.rsp - 8 = (mainBase entry + 968) - 3456 := by rw [sp,BitVec.sub_sub]; rfl
    rw [eqn]
    exact floorOfSP pers 3456 (by decide)
  refine ⟨v,J,c,context,?_,?_,run,floor,?_⟩
  · intro h
    subst a
    exact indexVisits rfl
  · apply account ck
    cases a <;> exact paid
  · intro k elapsed
    have r := Resources.afterTimers (v := v)
      (Resources.mk pers extras stdio input task spent saved) elapsed
    have slot' := (loadAfter elapsed (mainBase entry + 384))
    cases a with
    | index =>
      -- The index call spends its own reservation before establishing the
      -- frame for the scratch allocation.
      exact selectedIndexAt (a := chatActivationAt l ds H) (m := k)
        (c := ⟨c.args,k⟩) (s := site) (pos := pos) (vCaller := caller) (mBefore := before)
        (remNeed := (512 - (pos+1)) * Budget.need 57)
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ outerSp fs fit passed.bytesFit rfl sp textReg array
        (di rfl) obj count bos controls df (slot'.trans (slot.mpr rfl))
        r.persistent r.extras (Nat.le_refl _) r.stdio r.input r.task r.spent r.saved
    | scratch =>
      -- The scratch continuation carries the original return address and
      -- control registers through the eventual tail call to free.
      have handoff := hReady.entry.passed
      change Prompt.Encode.Handoff site caller before outer.args outer.mem bytes at handoff
      have retLow : outer.ret.toNat < Memory.userLimit := by
        rw [show outer.ret = Prompt.Encode.retPC (Prompt.Encode.repeated site) from handoff.returnWord]
        cases Prompt.Encode.repeated site <;> decide
      have ctrl : savedControls outer.args = savedControls (chatCaller entry).args :=
        handoff.controls.trans hReady.entry.controls
      have nz : memLoad k (mainBase entry + 384) 64 ≠ 0 := by
        intro zero
        exact Bool.noConfusion (slot.mp (slot'.symm.trans zero))
      exact selectedScratchAt (a := chatActivationAt l ds H) (m := k)
        (c := ⟨c.args,k⟩) (s := site) (pos := pos) (vCaller := caller) (mBefore := before)
        (remNeed := (512 - (pos+1)) * Budget.need 57)
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ outerSp retLow tok fs encode.mxcsr ctrl fit passed.bytesFit
        rfl sp textReg array obj count bos controls df nz r.persistent r.extras
        (by simp) r.stdio r.input r.task r.spent r.saved rfl (fun _ _ mh sv => ⟨mh,sv⟩)

end ProvableZdr.Llama2c.Parts.Encode
