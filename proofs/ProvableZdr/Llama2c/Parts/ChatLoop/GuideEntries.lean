import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Guides
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers

namespace ProvableZdr.Llama2c.Parts.ChatLoop.GuideEntries
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat
open Parts.Chat.NativePrompt
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem allocationRegs_p {a : Public.Activation} {o H' rs v}
    (arrived : Alloc.AtGuide a.caller a.env a.initialHeap a.tp a.checkpoint a.allocationKeep a.tid o H' rs v replyRule) :
    word v 4 = Alloc.sp a.caller ∧ word v 12 = word a.caller.args 1 ∧
      word v 13 = word a.caller.args 2 ∧
      savedControls v = savedControls a.caller.args := by
  obtain ⟨_, sp, _, cli, sam, _, _, ctrl⟩ := arrived.kept
  obtain ⟨_, rsp, _, _, user, sampler, _, _, controls⟩ := arrived.heap.returns
  have stack : word o.values 4 = Alloc.sp a.caller := by
    apply rsp.trans
    change Alloc.bottom a.caller + 1024 + 8 = Alloc.sp a.caller
    unfold Alloc.sp; bv_omega
  exact ⟨(congrArg (Value.get 64) sp).trans stack,
    (congrArg (Value.get 64) cli).trans user,
    (congrArg (Value.get 64) sam).trans sampler,
    ctrl.trans controls⟩

private theorem chatCaller_arg1_zero {l ds H} (cut : CutState l .chat ds H) :
    word (chatCaller (atPrefix l ds)).args 1 = 0 := by
  have hRegs := chatEntryRegs cut
  have hArg1 : word (chatCaller (atPrefix l ds)).args 1 = reg (atPrefix l ds) .rcx := by
    simp only [chatCaller, word, argsOf_get]; rfl
  exact hArg1.trans hRegs.2.2.2.1

private theorem chatCaller_arg9_512 {l ds H} (cut : CutState l .chat ds H) :
    (word (chatCaller (atPrefix l ds)).args 9).setWidth 32 = 512 := by
  have hRegs := chatEntryRegs cut
  have hArg9 : word (chatCaller (atPrefix l ds)).args 9 = reg (atPrefix l ds) .r9 := by
    simp only [chatCaller, word, argsOf_get]; rfl
  rw [hArg9, hRegs.2.2.2.2.2]; decide


private theorem fs {v w : Regs} (h : savedControls v = savedControls w) (hw : word w 53 = 0x418078) :
    word v 53 = 0x418078 := (congrArg Prod.fst h).trans hw

private theorem fsAtCut {l ds H} (cut : CutState l .chat ds H) :
    word (chatCaller (atPrefix l ds)).args 53 = 0x418078 := cut.extra.locals.fs

theorem admission {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) : Admission l ds H := by
  rintro ⟨site,tokens,pos,J,visits,sys,v,m,phase⟩ p x ⟨mark,bound,sysEq,h⟩
  dsimp only at sysEq bound
  subst sys
  cases site with
  | first => exact False.elim h
  | system =>
    obtain ⟨o,rs,rfl,rfl,rfl,rfl,arrived,run⟩ := h
    let a := chatActivationAt l ds H
    obtain ⟨_,stdio,input,sent,spent⟩ := ChatPersistent.afterAlloc cut here arrived
    obtain ⟨heap,slot⟩ := ChatPersistent.afterAlloc_mainHeap cut here arrived
    have visit : ChatVisitHeap l (atPrefix l ds) _ J :=
      ⟨heap, fun _ _ _ eq nz => (nz (eq.symm.trans slot)).elim⟩
    have reserve := encodeReserve.atFirstGuide cut rfl arrived
    obtain ⟨sp,cli,sam,ctrl⟩ := allocationRegs_p (a := a) arrived
    have mem : Alloc.bufferSaved a.caller o = x.machine.external := (ScratchDepth.Interior.running_relation mark.agrees run).store
    have task : CallsTaskEntry (Alloc.bufferSaved a.caller o) l.tid := by
      rw [mem]
      exact ⟨run.current,mark.phys.only⟩
    have zero : Loop.pipeSpent l (atPrefix l ds).external = 0 := cut.extra.locals.pristine.output
    refine ⟨?_,run,mark⟩
    refine ⟨(by decide : 0 < 512),bound,fun _ => rfl,by simp,(by decide : ([] : List UInt8).length < 512),?_,sp,?_,arrived.df,sam,ctrl,
      fun _ => cli.trans (chatCaller_arg1_zero cut),by simp,sent,?_⟩
    · exact ⟨⟨Output.Epilogue.fromLocals arrived.caller,arrived.tokens,arrived.caller.transformer,
        arrived.caller.tokenizer,arrived.caller.steps.trans (chatCaller_arg9_512 cut),
        by simp,by simp,by simp,by simp⟩,stdio,input,task,visit,reserve⟩
    · exact fs (v := v) (w := (chatCaller (atPrefix l ds)).args) ctrl (fsAtCut cut)
    · change Loop.pipeSpent l (Alloc.bufferSaved (chatCaller (atPrefix l ds)) o) +
        Guide.Site.system.bytes.length + (Guide.Site.first.bytes.length + 11) ≤ 0 + Output.guideBytes 0 true
      rw [spent,zero]
      decide +kernel
  | again =>
    obtain ⟨epoch,user,posLt,short,state,reg,held,run⟩ := h
    have mem : m = x.machine.external := (ScratchDepth.Interior.running_relation mark.agrees run).store
    have pers := mem.symm ▸ mark.persistent
    have reserve := held.reserve
    unfold chatActivationAt ChatContext.activation at reserve
    rw [chatHeapActivation_loop_sortedSlot] at reserve
    refine ⟨?_,run,mark⟩
    refine ⟨short,bound,by simp,fun _ => ⟨posLt,reg⟩,(by decide : ([] : List UInt8).length < 512),?_,state.stack,?_,state.df,
      state.sampler,state.controls,by simp,by simp,?_,?_⟩
    · exact ⟨⟨held.saves,held.array,held.transformer,held.tokenizer,held.steps,fun _ => held.previousUser,
        fun _ => held.rendered,fun _ => held.format,by simp⟩,held.stdio,held.input,held.task,held.facts,reserve⟩
    · exact fs (v := v) (w := (chatCaller (atPrefix l ds)).args) state.controls (fsAtCut cut)
    · change memLoad m (Alloc.sp _ + 656 + 511) 8 = 0
      rw [show ∀ a : BitVec 64, a + 656 + 511 = a + 1167 by intro a; bv_omega]
      exact pers.userSentinel
    · change Loop.pipeSpent l m + Guide.Site.again.bytes.length + 11 ≤ prefixLimit pos + Output.guideBytes pos true
      rw [show Guide.Site.again.bytes.length = 6 by decide +kernel]
      have h : Loop.pipeSpent l m ≤ prefixLimit pos := state.spent
      simp only [Output.guideBytes,Nat.ne_of_gt posLt,↓reduceIte] 
      rw [show userGuide.length = 6 by decide +kernel, show assistantGuide.length = 11 by decide +kernel]
      omega

end ProvableZdr.Llama2c.Parts.ChatLoop.GuideEntries

namespace ProvableZdr.Llama2c.Parts.ChatLoop.GuideEntries
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem offsets :
    (0 :: Linux.Decode.tableVals Img.Fn.chat.fn.code.offsets).all (fun off =>
      MallocReach.ordinaryPC (Img.place_chat.base + BitVec.ofNat 64 off)) = true := by decide +kernel

private theorem chatPC {u base s} (h : ThreadAt Img.instrs base u s) (fn : u.fn = "chat") :
    MallocReach.ordinaryPC s.RIP = true := by
  obtain ⟨e,found,rip⟩ := h.rip
  rw [fn] at found
  cases Option.some.inj ((show Img.image.entry "chat" = some ⟨Img.Fn.chat.fn,Img.place_chat⟩ from rfl).symm.trans found)
  rw [rip]
  exact List.all_eq_true.mp offsets _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _))

private theorem inBlock {u : Thread KernelData} {n} (l : Launch)
    (fn : u.fn = "chat") (stack : u.stack = mainCaller)
    (within : u.index + n ≤ (Img.Fn.chat.counts u.label).length)
    (keeps : BodyKeeps u.cursor.body) (apart : Basic.Space.FilesApart u.cursor.store) :
    PurePath l u n := by
  intro i a b lt path go
  induction path generalizing n with
  | zero =>
    have files : Files _ _ := And.intro apart ⟨rfl,fun _ _ _ _ => rfl⟩
    exact ⟨fn ▸ Or.inl (by decide),fn ▸ True.intro,⟨[],stack,by simp [ChatFrames]⟩,
      fn ▸ (by decide : "chat" ≠ "main"),fun h => chatPC h fn,(keeps.next files go).2⟩
  | @succ i u v a move path ih =>
    have found : Img.image.func u.fn = some (Img.Fn.chat.ir Img.place_chat) := fn ▸ ForwardSite.lookup
    have inside : u.index+1 < (Img.Fn.chat.counts u.label).length := by omega
    rw [Thread.step_inside found inside] at move
    split at move
    · rename_i c moved
      cases move
      have files : Files u.cursor.store u.cursor.store := ⟨apart,rfl,fun _ _ _ _ => rfl⟩
      have kept := keeps.advance moved files
      apply ih (n := n-1) fn stack _ kept.1 kept.2.1 (by omega) go
      change u.index + 1 + (n-1) ≤ (Img.Fn.chat.counts u.label).length
      omega
    · cases move

open Img.Fn.chat in
private theorem b5keeps : BodyKeeps (b5 Img.place_chat) := by check_file_body b5

private theorem afterTime {l entry t m k ph} (pers : ChatPersistent l entry m)
    (mem : MemoryAt l entry t m ph) (time : TimersExpired m k) : MemoryAt l entry t k ph := by
  induction time with
  | refl => exact mem
  | @expire m _ file desc st dl tm found target armed _ ih =>
    have one := TimersExpired.expire tm found target armed (.refl _)
    have visit := mem.visit.afterLocal (m' := expiredKernel m file st dl tm) (W := []) pers rfl rfl
      (by simp) (fun _ _ _ => rfl)
    apply ih (pers.afterTimers one)
    exact ⟨⟨⟨mem.saves.bank,mem.saves.ret⟩,mem.tokens,mem.transformer,mem.tokenizer,mem.steps,
      mem.previous,mem.repeatDst,mem.repeatFmt,mem.system⟩,Loop.stdioAfterTimers mem.stdio one,
      Guide.windowAfterTimers one mem.input,mem.task.of_tasks rfl rfl,visit.1,mem.reserve.transport rfl rfl⟩

private theorem stringTimes {m k addr bs} (time : TimersExpired m k) (text : CString m addr bs) :
    CString k addr bs := by
  induction time with
  | refl => exact text
  | expire _ _ _ _ _ ih => exact ih text

private theorem loadTimes {m k addr bits} (time : TimersExpired m k) :
    memLoad k addr bits = memLoad m addr bits := by
  induction time with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem spentTimes {m k} (time : TimersExpired m k) (l : Launch) :
    Loop.pipeSpent l k = Loop.pipeSpent l m := by
  induction time with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem nextUser {l ds} (pure : PureTransport l ds) : NextUser l ds := by
  intro t p x site trimmed
  obtain ⟨w,m,ph,bs,prep,mem,fit,str,sp,df,_,cli,sam,_,_,ctrl,bx,_,_,spent,mark,run⟩ := trimmed
  rw [site] at run str
  have store : m = x.machine.external := (ScratchDepth.Interior.running_relation mark.agrees run).store
  have pers := store.symm ▸ mark.persistent
  obtain ⟨z,⟨n,bound,path⟩,keep,flag⟩ := Guide.nextUser w m mainCaller (cli.trans (prep.cli site))
  cases n with
  | zero => cases path
  | succ n =>
    have leg := pure mark.cursor run path (inBlock l rfl rfl
      (by change 0 + (n+1) ≤ 2; omega) b5keeps (store.symm ▸ mark.phys.kernel.filesApart))
    obtain ⟨live,start,step⟩ := leg
    refine ⟨live,start,fun liveAt => ⟨(step liveAt).1,fun stop go eff => ?_⟩⟩
    rcases (step liveAt).2 stop go eff with more | ⟨cur,active,time⟩
    · exact .inl more
    · rename_i q y
      let k := y.machine.external
      have elapsed : TimersExpired m k := time
      have mem' := afterTime pers mem elapsed
      have pers' := pers.afterTimers elapsed
      let u : Turn := ⟨.first,t.tokens,t.pos,t.J,t.visits,bs,z,k,ph⟩
      have slot := mark.sorted
      rw [←store] at slot
      have paid := cur.mark pers' mem'.visit.mainHeap.inv (by rw [loadTimes elapsed]; exact slot)
      refine .inr ⟨u,rfl,rfl,rfl,rfl,rfl,?_,active,paid⟩
      refine ⟨prep.pos,prep.visits,fun _ => prep.first (by simp [site]),by simp [u],fit,?_,?_,?_,?_,?_,?_,
        by simp [u],?_,?_,?_⟩
      · exact ⟨⟨mem'.saves,mem'.tokens,mem'.transformer,mem'.tokenizer,mem'.steps,by simp [u],by simp [u],
          by simp [u],fun _ => stringTimes elapsed str⟩,mem'.stdio,mem'.input,mem'.task,mem'.visit,mem'.reserve⟩
      · exact (congrArg (Value.get 64) keep.2.1).trans sp
      · exact (congrArg Prod.fst (keep.2.2.2.2.2.2.2.trans ctrl)).trans prep.fs
      · change z[22].get 1 = 0
        rw [flag,df]; exact prep.df
      · exact (congrArg (Value.get 64) keep.2.2.2.2.1).trans (sam.trans prep.sampler)
      · exact keep.2.2.2.2.2.2.2.trans (ctrl.trans prep.controls)
      · exact fun _ => (congrArg (Value.get 64) keep.1).trans (bx site)
      · change memLoad k (Alloc.sp (chatCaller (atPrefix l ds)) + 656 + 511) 8 = 0
        rw [show ∀ a : BitVec 64, a + 656 + 511 = a + 1167 by intro a; bv_omega]
        exact pers'.userSentinel
      · change Loop.pipeSpent l k + Guide.Site.first.bytes.length + 11 ≤ turnBudget t
        rw [spentTimes elapsed]
        simpa only [stillDue,site,ite_true,Nat.add_assoc] using spent

end ProvableZdr.Llama2c.Parts.ChatLoop.GuideEntries

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt

/-- Admit the first and repeated guides and route a stripped system line to the first user guide. -/
theorem guideEntries {l ds H}
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pure : PureTransport l ds) :
    Admission l ds H ∧ NextUser l ds :=
  ⟨GuideEntries.admission cut here, GuideEntries.nextUser pure⟩

end ProvableZdr.Llama2c.Parts.ChatLoop
