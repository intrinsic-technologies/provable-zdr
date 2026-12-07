import ProvableZdr.Llama2c.Parts.Tokenizer.BackLocals.Heap
import ProvableZdr.Llama2c.Parts.Tokenizer.BackLocals.Contents

namespace ProvableZdr.Llama2c.Parts.Tokenizer

open LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Musl.Stdio

open Llama2c.BuildTokenizer.Machine.BackFacts

open X86 X86Proofs LinuxUser LinuxUserProofs Llama2c.BuildTokenizer Llama2c.Main.Cleanup BackLocals

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

/-- Rebuild main’s locals at the physical return. -/
theorem backLocals {l entry H₀ ds J fp}
    (cut : CutState l .tokenizer entry H₀)
    (head : LoopHead (FileState l) (TokFrame l entry H₀) l entry ds 32000 J fp)
    (extra : LoopExtra l entry H₀ ds J (atPrefix l ds) fp 32000)
    (consumed : Fflush.consumed (atPrefix l ds).external fp)
    (closed : heapCallsClosed l ds) :
    Locals l entry ds J := by
  intro p k w y finish z K out now last th land post pos ag run _only pc reads
  have src : EpilogueSource l entry z out.values := ⟨post.kernel,post.physical.safe,reads⟩
  obtain ⟨_,_,_,_,_,times,store,_,_,sp,bx,_,r12,r13,r14,_,fs,df,_⟩ := pos.atBack src ag run pc
  have elapsed : TimersExpired z.machine.external last.machine.external := store ▸ times
  let B := reg (atPrefix l entry) .rsp + 8
  let root := B+968
  let s := atPrefix l ds
  let dst := last.machine
  let c : Call := ⟨w,y.machine.external⟩
  have slot : TokenizerSlot l H₀ (atPrefix l entry) := cut.extra.1
  have mem := memoryAfterClose head.frame land post elapsed
  have bank := mainBytes head.frame mem
  have fromEntry (off : Nat) (fit : off+8 ≤ 368) :
      memLoad dst.external (B+BitVec.ofNat 64 off) 64 =
      memLoad (atPrefix l entry).external (B+BitVec.ofNat 64 off) 64 :=
    (FileHeap.fieldKept bank List.mem_cons_self (by omega)).trans
      (FileHeap.fieldKept head.frame.kept
        (show (B,368) ∈ frameKeep (atPrefix l entry) from List.mem_cons_self) fit)
  let q := memLoad (atPrefix l entry).external (B+8) 64
  have pointer : memLoad dst.external (B+8) 64 = q := fromEntry 8 (by decide)
  have win := head.frame.heap.window
  have addr : Build.slot (regs l ds) = root-1056 := by
    have r : word (regs l ds) 4 = reg s .rsp := argsOf_get64 _ 4 (by decide)
    have depth : reg s .rsp = reg (atPrefix l entry) .rsp - 72 := head.frame.rsp
    unfold Build.slot
    rw [r,depth]; dsimp [root,B]; bv_omega
  have caller : c.rsp = root-1056 := land.args.stack.trans addr
  have baseEq : c.rsp+88 = B := by rw [caller]; dsimp [root]; bv_omega
  have push : KeptBytes k c.mem [(root-1056,8)] := by
    change KeptBytes k y.machine.external _
    rw [land.store,←addr]
    exact KeptBytes.store ..
  have argvEq : memLoad c.mem ((c.rsp+88)+8) 64 = q := by
    let a := root-960
    have cell : B+8 = a := by dsimp [a,root]; bv_omega
    have prior : memLoad s.external (B+8) 64 = q :=
      FileHeap.fieldKept (p:=B) (n:=368) head.frame.kept List.mem_cons_self (by decide : 8+64/8 ≤ 368)
    have saved : memLoad c.mem a 64 = memLoad k a 64 := by
      apply push.load (a:=a) (n:=64) (win.readAt (k:=960) (n:=8) (by decide) (by decide)).1
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact Apart.of_space' (timersSpaceEq land.timers) (win.apartAt (k:=960) (k':=1056)
        (n:=8) (n':=8) (by decide) (by decide) (by decide) (by decide) (.inr (by decide)))
    rw [baseEq,cell]
    rw [cell] at prior
    exact saved.trans ((timersMemLoadEq land.timers a 64).trans prior)
  have argv := post.argvAfter
  change (∀ g ∈ K.regions, NumDisjoint (memLoad c.mem ((c.rsp+88)+8) 64,5) g.range) ∧
    Readable z.machine.external (memLoad c.mem ((c.rsp+88)+8) 64) 5 at argv
  rw [argvEq] at argv
  have later := Close.expirySame elapsed
  have early := Close.expirySame post.timesAfterFree
  have inv := later.heapInv (early.heapInv post.freePost.inv)
  rw [post.freeEnv] at inv
  have errno := later.errnoOk (early.errnoOk post.freePost.errno)
  rw [post.freeEnv,post.freeTp] at errno
  have retimeSys {a b : KernelData} (exp : TimersExpired a b) (h : HeapSys a) : HeapSys b := by
    induction exp with
    | refl => exact h
    | expire tm found target armed _ ih => exact ih (h.expiredKernel tm found target armed)
  have sys := retimeSys elapsed (retimeSys post.timesAfterFree post.freePost.sys)
  have inj := timersInjective elapsed (timersInjective post.timesAfterFree post.freePost.inj)
  have warm : K.ctx.initDone ≠ 0 := by
    obtain ⟨n,h⟩ := (slot.built.owns 9 (by decide)).resolve_left slot.built.classifier
    have file : Fclose.fp c = fp := land.args.file.trans ((argsOf_get64 _ 12 (by decide)).trans head.registers.2.2.1)
    apply Llama2c.Calls.initOfAlloc inv (p:=_) (n:=n)
    rw [post.allocs,List.mem_filter]
    refine ⟨extra.entryAllocs _ h,bne_iff_ne.mpr ?_⟩
    change _ ≠ Fclose.fp c
    rw [file]
    exact fun eq => extra.fpNotEntry n (eq ▸ h)
  have heap := returnHeap slot head.frame mem inv sys errno inj warm (by
    intro a ha
    have member : a ∈ post.freeCall.keep := by
      rw [post.freeKeep]
      exact List.mem_append_left _ (List.mem_append_left _ ha)
    obtain ⟨off,rd⟩ := post.freePost.keepAfterAtLeastOne _ member
    exact ⟨off,later.readable (early.readable rd)⟩) pointer (by
      dsimp only
      change (∀ g ∈ K.regions, NumDisjoint (memLoad dst.external (B+8) 64,5) g.range) ∧
        Readable dst.external (memLoad dst.external (B+8) 64) 5
      rw [pointer]
      exact ⟨argv.1,later.readable argv.2⟩)
  obtain ⟨mode,sentinels⟩ := returnContents slot head.frame mem heap pointer
  have queues (id) (hi : id ∈ [l.ports.source,l.ports.sink]) :
      Llama2c.pipeBytes dst id = Llama2c.pipeBytes s id := by
    have eq := post.queues id hi
    change z.machine.external.pipe? id = y.machine.external.pipe? id at eq
    have pushPipes : y.machine.external.pipes = k.pipes := by
      obtain ⟨b,h⟩ := push.eq
      change c.mem.pipes = _
      rw [h]
    have pushedQueue : y.machine.external.pipe? id = k.pipe? id := by
      simp only [KernelData.pipe?,pushPipes]
    have before := timersPipesEq land.timers
    have after := timersPipesEq elapsed
    change dst.external.pipes = z.machine.external.pipes at after
    unfold Llama2c.pipeBytes
    rw [show dst.external.pipe? id = z.machine.external.pipe? id by simp only [KernelData.pipe?,after],eq,pushedQueue]
    simp only [KernelData.pipe?,before,s]
  obtain ⟨before,pristine⟩ := returnStdio head.frame mem head.file.pristine queues
  change MainLocals l K dst (reg dst .rsp)
  change reg dst .rsp = B at sp
  rw [sp]
  refine ⟨⟨mode,?_,(fromEntry 24 (by decide)).trans slot.user,
    (fromEntry 32 (by decide)).trans slot.system,?_,?_,slot.abi,slot.top,heap,head.frame.layout,
    (later.load _ _).trans post.headZero,sentinels,before,pristine⟩,
    r12.trans slot.steps,r13.trans slot.seed,r14.trans slot.options,bx.trans slot.transformer⟩
  · rw [pointer]; exact slot.argvHigh
  · exact fs.trans ((congrArg Prod.fst post.returns.2.2.2.2.2.2.2.2).trans
      ((congrArg (X86Proofs.Lift.Value.get 64) (land.args.kept.get 53 (by decide) (by decide))).trans head.frame.fs))
  · rw [df]; exact post.df

end ProvableZdr.Llama2c.Parts.Tokenizer
