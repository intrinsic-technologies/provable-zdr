import ProvableZdr.Llama2c.BuildTokenizer.BuildReads
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.CallLegs.InvocationReceipts
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Inline
import ProvableZdr.Llama2c.Musl.Stdio.FcloseTimer

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng Musl.Stdio Img

def fileFreeInvocation (entry : List Decision) (start : State image) (outer : List (Frame KernelData)) :
    HeapInvocation := ⟨⟨entry,none,Fclose.Hook.file.pc⟩,start,Fclose.frame 22 Fclose.Hook.file.pc :: outer⟩

/-- A free(FILE) receipt belongs to the first native RET to fclose block 22.
    The count of fixed mallocs and the encode counter both carry through it. -/
theorem fileFreeThen {l : Launch} {dest stop ds entry I suffix start outer ns k}
    {a : Fclose.Context} {inner : Call}
    (pc : inner.ret = Fclose.Hook.file.pc) (env : a.E = heapEnv l)
    (sp : inner.rsp = reg (atPrefix l entry) .rsp) (mem : inner.mem = (atPrefix l entry).external)
    (old : Concrete.HeapAt l entry a.H) (prior : Receipts l entry a.H ns k)
    (tracked : ∀ p z u out, I p z → Running z l.tid u →
      ReturnThread image (Fclose.frame 22 Fclose.Hook.file.pc :: outer) out u →
      (fileFreeInvocation entry start outer).Live l (ds++p) z)
    (next : ∀ p i y (out : Fclose.Out) rs J, I (p++[.run i]) y →
      Agrees instrs.lifting y → OnlyTask y.machine l.tid → Running y l.tid (Fclose.block 22 Fn.fclose.b22 out.values out.store outer) →
      (freeSpec (FileHeap.rule l.tid)).post (a.heap inner) out rs → NativeReplies l entry (ds++p) rs →
      HeapPost (a.heap inner) out J freeScratch none → let finish := (ds++p)++[.run i]
      (Ladder.trace P l.initial finish).ending = .exhausted → atPrefix l finish = y.machine → ReturnedCall l entry finish none →
      Concrete.HeapAt l finish J → Receipts l finish J ns k →
      IndexedToCut l dest stop finish y.machine suffix) :
    IndexedResume l instrs dest stop ds entry I (freeSpec (FileHeap.rule l.tid)) (a.heap inner)
      (Fclose.frame 22 Fclose.Hook.file.pc :: outer) suffix := by
  intro p z u out rs inv _ _ _ run _ ret post history
  obtain ⟨J,hp,_,_⟩ := post.2
  have pop : Thread.ret image (Fclose.frame 22 Fclose.Hook.file.pc :: outer) out =
      .next (Fclose.block 22 Fn.fclose.b22 out.values out.store outer) := by
    have tag : out.tag = some ⟨64,Fclose.Hook.file.pc⟩ := hp.returns.1.trans (congrArg (fun p => some (⟨64,p⟩ : Value)) pc)
    rw [Thread.ret_call_of_accepts (guard:=some ⟨64,Fclose.Hook.file.pc⟩) (by rw [tag]; decide),
      Thread.enter_of_func Fclose.lookup]; rfl
  refine ⟨_,pop,?_⟩
  intro i y before go kept ag running alone ex atY store
  let finish := (ds++p)++[Decision.run i]
  have active := tracked p z u out inv run ret
  have opened := active.opened.stepOfStackBound (Decision.run i) (active.bound active.inside) active.room
  have later : entry.length < finish.length := by
    have le := active.opened.span.length_le
    change entry.length ≤ (ds++p).length at le
    simpa only [finish,List.length_append,List.length_singleton] using Nat.lt_succ_of_le le
  have rel := Llama2c.Main.BuildTokenizerSampler.AtThread.relation ⟨ag,running⟩
  rw [←atY] at rel
  obtain ⟨fn_,found,rip⟩ := rel.boundary.rip
  change image.entry "fclose" = some fn_ at found
  have linked : image.entry "fclose" = some ⟨Fn.fclose.fn,place_fclose⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  have back : AtPC l (atPrefix l finish) Fclose.Hook.file.pc :=
    ⟨⟨finish,ex,rfl⟩,atY.symm ▸ running.current,atY.symm ▸ running.user,rip⟩
  have rsp : word out.values 4 = reg (atPrefix l finish) .rsp :=
    congrArg (Value.get 64) (rel.boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Fn.fclose.live 22); decide +kernel)).2
  have saved : memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp) 64 = Fclose.Hook.file.pc := by
    rw [←mem,←sp]; exact pc
  have receipt := opened.close later ex back ⟨rsp.symm.trans (hp.returns.2.1.trans (congrArg (·+8) sp)),back.rip.trans saved.symm⟩
  have heapInv : HeapInv (heapEnv l) (atPrefix l finish).external J := by
    rw [←env,←store]; exact hp.inv
  have heap := heapAtReturn old receipt heapInv hp.dataBase hp.charge
  exact next p i y out rs J kept ag alone running post history hp ex atY receipt heap (prior.free receipt old.inv heapInv hp.charge)

/-- Resume at build_tokenizer's epilogue with the exact fclose post and
    the empty heap FILE list required at the tokenizer return cut. -/
theorem fcloseThen {l : Launch} {dest stop ds entry I suffix outer} {a : Fclose.Context}
    (pc : a.caller.ret = 0x4044db) (head : a.head = Fclose.fp a.caller) (nextFile : a.next = 0)
    (next : ∀ p i y (out : Fclose.Out) rs, I (p++[.run i]) y →
      Agrees instrs.lifting y → Running y l.tid (Build.block 21 Fn.build_tokenizer.b21 out.values out.store outer) →
      OnlyTask y.machine l.tid → Fclose.Timer.Outcome a l.tid out rs → NativeReplies l entry (ds++p) rs →
      let finish := (ds++p)++[.run i]
      (Ladder.trace P l.initial finish).ending = .exhausted → atPrefix l finish = y.machine → out.store = y.machine.external →
      memLoad y.machine.external ListAdd.head 64 = 0 →
      IndexedToCut l dest stop finish y.machine suffix) :
    IndexedResume l instrs dest stop ds entry I (Fclose.Timer.spec l.tid) a
      (Build.frames 21 0x4044db outer) suffix := by
  intro p z u out rs inv ex atZ agree run only ret post history
  have pop : Thread.ret image (Build.frames 21 0x4044db outer) out =
      .next (Build.block 21 Fn.build_tokenizer.b21 out.values out.store outer) := by
    unfold Build.frames
    rw [Thread.ret_call,post.1.1,pc,ite_eq_left (by decide),Thread.enter_of_func Build.lookup]; rfl
  refine ⟨_,pop,?_⟩
  intro i y before go inv' ag' returned alone live atY store
  have actual := store.trans (congrArg (fun s : KernelState => s.external) atY)
  exact next p i y out rs inv' ag' returned alone post history live atY actual (actual ▸ post.noFiles head nextFile)

/-- Play fclose from the linked entry, including the descriptor close and
    FILE deallocation, with the row owner's indexed continuation. -/
theorem fcloseToCut {l : Launch} {dest stop ds I suffix outer} {a : Fclose.Context}
    {F : CallerFrame l instrs stop} (heap : HeapContracts image (FileHeap.rule l.tid))
    (handoff : NativeHandoff l instrs dest stop ds F I
      (NativeEnd l instrs (Fclose.Timer.spec l.tid) a (Build.frames 21 0x4044db outer)))
    {p x t} (ready : Fclose.Timer.Ready a) (mem : a.caller.mem = x.machine.external)
    (entered : Thread.enterFn image "fclose" a.caller.args x.machine.external (Build.frames 21 0x4044db outer) = some t)
    (live : (Ladder.trace P l.initial (ds++p)).ending = .exhausted) (atX : atPrefix l (ds++p) = x.machine)
    (inv : I p x) (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (alone : OnlyTask x.machine l.tid)
    (room : F.expiryBudget ≤ suffix) (resume : IndexedResume l instrs dest stop ds (ds++p) I
      (Fclose.Timer.spec l.tid) a (Build.frames 21 0x4044db outer) suffix) :
    IndexedToCut l dest stop (ds++p) x.machine (suffix+1+callsBudget image "fclose" (Fclose.Timer.spec l.tid) 0) := by
  obtain ⟨thread,en,game⟩ := (Fclose.Timer.contract heap).budget 0 a a.caller.args x.machine.external
    (Nat.le_refl _) ⟨⟨rfl,mem.symm⟩,(congrArg KernelData.current mem).trans run.current,ready⟩ (Build.frames 21 0x4044db outer)
  cases Option.some.inj (en.symm.trans entered)
  exact allocatorToCutAndSites handoff (game _ instrs.lifting l.tid run.current alone _ ReplyHistory [])
      live atX inv ag run alone room (fun _ _ h => h.elim) resume

end ProvableZdr.Llama2c.BuildTokenizer.Machine
