import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Runner
import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.FaultEnd
import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Short
import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Decode
import ProvableZdr.Llama2c.Parts.TokenizerLoop
import ProvableZdr.Llama2c.BuildTokenizer.Machine.NullCall

/-! The NULL-destination loop `fread` from its entry to the cut.

The empty-stack contract runs under the builder's frames. Every reached state
keeps the physical and kernel facts; the walk ends at the outer RET, whose
caller continuation is the short-read exit, or at the certified store fault. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine

set_option maxRecDepth 16000

private theorem timersJoin' {a b c : KernelData} (first : TimersExpired a b) (last : TimersExpired b c) :
    TimersExpired a c := by
  induction first with
  | refl => exact last
  | expire tm found target armed _ ih => exact .expire tm found target armed (ih last)

private theorem retUnder {t : Thread KernelData} {o} (ret : ReturnThread image [] o t) (outer) :
    ReturnThread image outer o (under t outer) := by
  obtain ⟨F, found, last, frames, done_⟩ := ret
  exact ⟨F, found, last, by simp [under, frames], done_⟩

/-- The null read's RET lands at the builder's guard block. -/
theorem nullPopRead {c : Call} {f : Build.Field} {o rs}
    (post : NullRead.spec.post c o rs) (returnPC : c.ret = f.pc) (outer : Build.Frames) :
    Thread.ret image (Build.frames (f.label+1) f.pc outer) o =
      .next (Build.block (f.label+1) f.afterBody o.values o.store outer) := by
  have tag := (NullRead.returned post).1.1
  unfold Build.frames
  rw [Thread.ret_call, tag, returnPC, ite_eq_left (by cases f <;> decide), Thread.enter_of_func Build.lookup]
  cases f <;> rfl

/-- The returning post is closed under further expiries. -/
theorem postShift {c : Call} {o rs k} (post : NullRead.spec.post c o rs) (times : TimersExpired o.store k) :
    NullRead.spec.post c { o with store := k } rs := by
  obtain ⟨fl, nominal, abi, df, zero, short, fin, same⟩ := post
  refine ⟨fl, nominal, abi, df, zero, short, timersJoin' fin times, ?_⟩
  rw [same]

private theorem argsOk_v5_of_read' {a : Syscalls.RawArguments}
    (h : Spec.Llama2c.ttyArgsOk 0 a = true) : Spec.Llama2c.argsOk 0 a = true := by
  simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_read,
    Spec.Llama2c.fdIn, Spec.Llama2c.fdIn] using h

private theorem argsOk_v5_of_readv' {a : Syscalls.RawArguments}
    (h : Spec.Llama2c.ttyArgsOk 19 a = true) : Spec.Llama2c.argsOk 19 a = true := by
  simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.argsOk, Spec.Llama2c.SYS_readv, Spec.Llama2c.SYS_readv,
    Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_write,
    Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_close,
    Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mmap,
    Spec.Llama2c.SYS_mprotect, Spec.Llama2c.SYS_mprotect, Spec.Llama2c.SYS_munmap, Spec.Llama2c.SYS_munmap,
    Spec.Llama2c.SYS_brk, Spec.Llama2c.SYS_brk, Spec.Llama2c.SYS_ioctl, Spec.Llama2c.SYS_ioctl,
    Spec.Llama2c.fdIn, Spec.Llama2c.fdIn] using h

/-- The callback's one `read`/`readv` reply is observed. -/
theorem nullReplyObserved {l : Launch} {x : State image} {a : NullCallback.Activation} {answers}
    (cur : x.machine.external.current = some l.tid) (made : NullMade a x.machine) :
    Observed l x.machine (.reply answers) := by
  refine ⟨?_, by simp [Composition.decodeAt]⟩
  intro q hq
  change q ∈ ((Ladder.completedSyscall Spec.P x.machine answers).map (x.machine, ·)).toList at hq
  obtain ⟨call, record, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
  have hrule : Llama2c.replyRule (x.machine, .reply answers) := by
    by_cases one : Llama2c.word a.caller.args 2 = 1
    · have hmade := made
      unfold NullMade at hmade
      rw [ite_eq_left one] at hmade
      apply Llama2c.BuildTokenizer.Build.syscallReply hmade _ (by decide)
      intro args h
      rw [show (0 : BitVec 64).toNat = 0 by decide]
      simpa only [ite_eq_left one] using h.2.2.2
    · have hmade := made
      unfold NullMade at hmade
      rw [ite_eq_right one] at hmade
      apply Llama2c.BuildTokenizer.Build.syscallReply hmade _ (by decide)
      intro args h
      rw [show (19 : BitVec 64).toNat = 19 by decide]
      simpa only [ite_eq_right one] using h.2.2.2
  have hok := hrule (x.machine, call) (by
    change (x.machine, call) ∈ ((Ladder.completedSyscall Spec.P x.machine answers).map (x.machine, ·)).toList
    rw [record]; simp)
  obtain ⟨sel, _, hargs, hne⟩ := hok
  have htidEq : call.tid = l.tid := Option.some.inj (sel.symm.trans cur)
  refine ⟨htidEq, ?_, fun hopen => by
    simpa [Spec.Llama2c.OpenPathOk, Spec.Llama2c.OpenPathOk, Spec.Llama2c.cPath, Spec.Llama2c.cPath] using hne hopen⟩
  obtain ⟨tid', ref, _, num, _⟩ := made
  obtain rfl := Option.some.inj (ref.selected.symm.trans cur)
  have rtask : x.machine.external.task? l.tid = some ref.task := TaskAt.lookup ref.toTaskAt
  have phaseFn {tp : Task.Phase} (h : tp.syscallEntry?.isSome = true) :
      tp = .syscall (tp.syscallEntry?.get h) := by cases tp <;> first | rfl | contradiction
  have rphase : ref.task.phase = .syscall ref.entry := phaseFn ref.pending
  unfold Ladder.completedSyscall at record
  simp only [Option.bind_eq_bind, ref.selected, rtask, rphase, Option.bind_some, Option.pure_def] at record
  split at record <;> try contradiction
  split at record <;> try contradiction
  split at record <;> try contradiction
  split at record <;> try contradiction
  all_goals
    cases record
    have nrEq : (ref.entry.context.get .rax &&& 0xffffffff).toNat =
        (if Llama2c.word a.caller.args 2 = 1 then (0 : BitVec 64) else 19).toNat :=
      congrArg BitVec.toNat ((syscallNumber_eq _).symm.trans num)
    change Spec.Llama2c.argsOk (ref.entry.context.get .rax &&& 0xffffffff).toNat _ = true
    change Spec.Llama2c.ttyArgsOk (ref.entry.context.get .rax &&& 0xffffffff).toNat _ = true at hargs
    rw [nrEq] at hargs ⊢
    by_cases one : Llama2c.word a.caller.args 2 = 1
    · rw [ite_eq_left one] at hargs ⊢; exact argsOk_v5_of_read' hargs
    · rw [ite_eq_right one] at hargs ⊢; exact argsOk_v5_of_readv' hargs

/-- Every accepted decision of a walk state is observed. -/
theorem nullStepObserved {l : Launch} {c outer sp t₀ n acc x d y}
    (st : NState l.tid c outer sp t₀ n acc x)
    (noStuck : ∀ u, Running x l.tid u → u.step image ≠ .stuck)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    Observed l x.machine d := by
  cases d with
  | run input => exact nullObserved st noStuck go
  | reply answers =>
    cases st with
    | user _ run =>
      obtain ⟨task, found, user⟩ := run.user
      rw [vm_reject (engine_reply_user answers run.current found user)] at go; contradiction
    | pending facts keeps call every tail held callers pc =>
      obtain ⟨z, machine, short⟩ := shortCall call
      rcases (every _ _ _ short).every answers with reject | ⟨back, tb, accepted, runs, only', _, _⟩
      · have bad := step_reject.mp reject
        rw [machine] at bad
        rw [vm_reject bad] at go; contradiction
      have more := tail _ _ _ _ _ _ short accepted runs
      have factsZ : CallFacts z.machine.external := machine ▸ facts
      obtain ⟨a, _, _, made, _⟩ := nullReply_kernel short.agrees short.pending factsZ accepted runs only' more
      have cur : z.machine.external.current = some l.tid := short.pending.current
      rw [← machine]
      exact nullReplyObserved cur made
  | _ => exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt]⟩

/-- The state invariant of the walk. -/
def NInv (l : Launch) (dsY : List Decision) (s₀ : KernelState) (q : List Decision) (x : State image) : Prop :=
  Calls.AllocatorReplies.PhysicalFacts l x.machine ∧ KernelFacts l x.machine ∧ dsY <+: q ∧
    OrdinaryTravel.NoEntry l dsY q ∧ Memory.space x.machine.external = Memory.space s₀.external

/-- `loopNullRead` from the entry thread, with its premises. -/
theorem nullMain {l entry H₀} (cut : CutState l .tokenizer entry H₀)
    {f : Build.Field} {dsY : List Decision} {J : HeapState} {y : State image}
    {v w : Regs} {k : KernelData} {fp : Ptr} {pos : Nat}
    (hf : f = .score ∨ f = .piece)
    (positive : 0 < (f.size v).toNat) (small : (f.size v).toNat ≤ 27)
    (dst0 : f.dst v k = 0)
    (holeY : (Memory.space y.machine.external).mappingAt? 0 = none)
    (fileArg : f.file v = fp)
    (slotEq : Build.slot v = reg (atPrefix l entry) .rsp - 80)
    (v5 : Llama2c.word v 5 = reg (atPrefix l entry) .rsp + 8 + 368)
    (v53 : Llama2c.word v 53 = 0x418078)
    (v22 : v[22].get 1 = 0)
    (retWord : memLoad y.machine.external (reg (atPrefix l entry) .rsp - 80) 64 = f.pc)
    (frame80 : TokFrame l entry H₀ dsY J y.machine 80)
    (heapY : HeapAt l dsY J)
    (physY : Calls.AllocatorReplies.PhysicalFacts l y.machine)
    (fileY : FileStateAt l J y.machine fp pos)
    (args : Build.ReadArgs f v w k)
    (stored : y.machine.external = Build.pushed v (f.store v k) f.pc)
    (ex : (Ladder.trace P l.initial dsY).ending = .exhausted)
    (eqn : atPrefix l dsY = y.machine)
    (ag : Agrees instrs.lifting y)
    (run : Running y l.tid (freadTarget f w (Build.pushed v (f.store v k) f.pc)))
    (only : OnlyTask y.machine l.tid) :
    TokCont l entry dsY y.machine (Parts.TokenizerLoop.loopNullBudget l) := by
  let d : Call := Build.readCtx f v w k
  have memEq : d.mem = y.machine.external := stored.symm
  have dstEq : Fread.dst d = f.dst v k := args.dst
  have sizeEq : Fread.size d = f.size v := args.size
  have fpArg : Fread.fp d = fp := args.file.trans fileArg
  have spArg : d.rsp = reg (atPrefix l entry) .rsp - 80 := args.stack.trans slotEq
  have fsArg : Llama2c.word d.args 53 = 0x418078 := by
    have c := congrArg Prod.fst args.controls
    simp only [savedControls] at c
    exact c.trans v53
  have dfArg : d.args[22].get 1 = 0 := (congrArg (Value.get 1) args.df).trans v22
  have bpArg : Llama2c.word d.args 5 = reg (atPrefix l entry) .rsp + 8 + 368 :=
    (congrArg (Value.get 64) args.bp).trans v5
  have retD : d.ret = f.pc := by
    change memLoad d.mem d.rsp 64 = f.pc
    rw [spArg, memEq]; exact retWord
  have retWord' : memLoad d.mem d.rsp 64 = 0x404459 ∨ memLoad d.mem d.rsp 64 = 0x4044af := by
    have e : memLoad d.mem d.rsp 64 = f.pc := retD
    rcases hf with rfl | rfl
    · exact .inl e
    · exact .inr e
  have one : Llama2c.word d.args 2 = 1 := args.one
  have positive' : 0 < (Fread.size d).toNat := by rw [sizeEq]; exact positive
  have small' : (Fread.size d).toNat ≤ 28 := by rw [sizeEq]; omega
  have null : Fread.dst d = 0 := dstEq.trans dst0
  obtain ⟨pages, unread, setup⟩ := buildNullSetup cut memEq fpArg spArg fsArg retWord' frame80 physY fileY
  have kern : KernelFacts l y.machine := frame80.kernel
  have cur : d.mem.current = some l.tid := by rw [memEq]; exact run.current
  have hole : (Memory.space d.mem).mappingAt? 0 = none := by rw [memEq]; exact holeY
  have readyAll := nullReady setup one positive' small' null hole cur
    (by rw [memEq]; exact kernelFacts_faultProcess kern run.current)
    (by rw [memEq]; exact kernelFacts_lowPages kern)
  have readyB : Fread.first d ≠ Fread.last d → FreadNull.BufferedReady d := fun ne => by
    have h := readyAll
    rw [ite_eq_right ne] at h
    exact h
  have pre : NullRead.spec.pre d d.args d.mem := ⟨⟨rfl, rfl⟩, readyAll⟩
  have preY : NullRead.spec.pre d d.args y.machine.external := ⟨⟨rfl, stored⟩, readyAll⟩
  have init : J.ctx.initDone ≠ 0 := Llama2c.Calls.initOfAlloc frame80.heap.inv setup.own
  -- The physical entry.
  let outer : List (Frame KernelData) := Build.frames (f.label+1) f.pc entryStack
  have fn : image.func "fread" = some (Img.Fn.fread.ir Img.place_fread) := rfl
  have enter : Thread.enterFn image "fread" w y.machine.external outer =
      some (freadTarget f w (Build.pushed v (f.store v k) f.pc)) := by
    rw [stored, Thread.enterFn_of_func fn, Thread.enter_of_func fn]; rfl
  obtain ⟨t₀, ent0, seg⟩ := NullRead.budget 0 d d.args y.machine.external (Nat.zero_le _) preY []
  have t0stack : t₀.stack = [] := by
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some ent0
    rfl
  have entD : Thread.enterFn image "fread" d.args d.mem [] = some t₀ := by rw [memEq]; exact ent0
  have enterU : Thread.enterFn image "fread" d.args y.machine.external outer = some (under t₀ outer) := by
    rw [Thread.enterFn_stack (stack := []) outer, ent0]
    simp only [Option.map_some, under, t0stack, List.nil_append]
  have underEq : under t₀ outer = freadTarget f w (Build.pushed v (f.store v k) f.pc) :=
    Option.some.inj (enterU.symm.trans enter)
  have run0 : Running y l.tid (under t₀ outer) := underEq ▸ run
  obtain ⟨_, prog, _, start_⟩ := seg instrs.knows instrs.lifting l.tid run.current only _ ReplyHistory []
  have tail0 : NTail l.tid d 147 [] t₀ := prog.callSteps _ [] t₀ start_
  have rel0 := (running_relation ag run0).boundary
  have member : FL.member "fread" := (freadClosure.names.names_mem "fread").mp fread_mem_freadClosure
  have rspY : reg y.machine .rsp = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 80 := frame80.rsp
  have winY := frame80.heap.window
  have floor : 0x401000 + freadClosure.names.maxDepth + 8 ≤ (reg y.machine .rsp).toNat := by
    have e : reg (atPrefix l entry) .rsp - BitVec.ofNat 64 80 =
        (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056 := by bv_omega
    rw [rspY, e, winY.at_ (k := 1056) (by decide)]
    change 0x401000 + Certificates.FileReader.Closure.fileMaxDepth + 8 ≤ _
    unfold Certificates.FileReader.Closure.fileMaxDepth
    have := winY.low
    have stackBase : 0x419000 ≤ (reg (atPrefix l entry) .rsp + 8 + 968).toNat - 32712 :=
      frame80.layout.stackBase
    omega
  have active0 : Active FL (rsp y.machine) outer (under t₀ outer) y.machine :=
    Active.enterFn (layout := FL) enterU ((freadPermits rel0).fn enterU member) member floor .root
      (AtDepth.start y.machine)
  have callers0 : Callers FL.member outer (under t₀ outer).stack := by
    show Callers _ outer (t₀.stack ++ outer)
    rw [t0stack]
    exact .root
  have z0 : NoExternalZombie y.machine.external := by
    obtain ⟨_, _, one', _, _⟩ := kern.staged
    exact one'.zombies
  have st0 : NState l.tid d outer (rsp y.machine) t₀ (147 + 1) [] y :=
    .user ag run0 only ⟨kern.quiet.current, kern.noKvm, kern.socketAbsent, z0⟩ (Shifted.start t₀) tail0
      active0 callers0 (fun _ => ⟨0, .zero _⟩)
  -- The values the builder sees after the RET.
  have noSig : Frame.innermostSignal outer = none := by
    first
    | rfl
    | simp [outer, Build.frames, entryStack, Llama2c.Main.LegPlans.Site.frames, Frame.innermostSignal_call]
  have runner : NRun l .tokenizerBack (TokStop l entry)
      ((shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external)) d outer (rsp y.machine) t₀
      (NInv l dsY y.machine) := {
    safe := fun _ inv => inv.1.safe
    sites := fun st _ at_ => nullSites st rfl at_
    observed := fun st _ noStuck go => nullStepObserved st noStuck go
    keep := by
      intro q n acc x d' y' k' st inv notEnd at_ go _
      obtain ⟨phys, kernX, pre', noE, space⟩ := inv
      obtain ⟨physY', kernY', spaceY⟩ := st.keepFacts notEnd phys kernX go
      exact ⟨physY', kernY', pre'.trans ⟨[d'], rfl⟩, noEntry_snoc noE (nullNotEntry st at_),
        spaceY.trans space⟩
    finish := by
      intro q acc x fin inv ex' at_
      obtain ⟨src, t, agX, runX, onlyX, _, shift, stop, active, _, path⟩ := fin
      obtain ⟨phys, kernX, preQ, noE, space⟩ := inv
      rcases stop with (⟨F, o, rs, found, last, stack, done_, post, _⟩ | ⟨_, _, exit, _⟩) |
          ⟨ev, rs, fault, log⟩
      · have retT : ReturnThread image outer o (under src outer) :=
          retUnder ⟨F, found, last, stack, done_⟩ outer
        have Rnext := retT.step.trans (nullPopRead post retD entryStack)
        have locFull := cursor_local_for (running_relation agX runX).boundary active.member active.reach
        have locR : ExpiryLocal code (under src outer).cursor.body := by
          obtain ⟨_, _, rfl⟩ := shift; exact locFull
        obtain ⟨abi, zero⟩ := NullRead.returned post
        obtain ⟨_, k5, _, _, _, _, kc⟩ := abi.2.2
        have rspV : Llama2c.word o.values 4 = reg (atPrefix l entry) .rsp - 72 := by
          rw [abi.2.1, spArg]; bv_omega
        have rbpV : Llama2c.word o.values 5 = reg (atPrefix l entry) .rsp + 8 + 368 := k5.trans bpArg
        have fsV : Llama2c.word o.values 53 = 0x418078 := by
          have c := congrArg Prod.fst kc
          simp only [savedControls] at c
          exact c.trans fsArg
        have dfV : o.values[22].get 1 = 0 := by
          obtain ⟨_, nominal, _, df, _, _, _, same⟩ := post
          have vals : o.values = nominal.values := by rw [same]
          rw [vals, df]; exact dfArg
        have facts : ∀ k', TimersExpired o.store k' → ShortMem l entry J y fp k' := by
          intro k' times
          obtain ⟨tm, sd, cons, pr, _, _⟩ := nullReadPost cut setup memEq spArg one positive' small' null holeY
            frame80 fileY pre (postShift post times)
          exact ⟨tm, sd, cons, pr⟩
        exact retToCut Rnext locR (nullRetCont hf cut init frame80 heapY fileY rspV rbpV fsV dfV zero facts)
          ⟨agX, runX, onlyX, phys, kernX, ProvableZdr.Mallocng.ScratchDepth.Interior.Shifted.under shift outer,
            active.member, active.reach, preQ, noE, ex', at_⟩
      · exact exit.elim
      · have holeX : (Memory.space x.machine.external).mappingAt? 0 = none := by rw [space]; exact holeY
        have ts := faultState agX runX onlyX shift active path ev fault log entD cur readyB noSig phys kernX holeX
        exact indexedToCutWeaken (finishTokStoreIndexed at_ ts) (by simp only [shortReadBudget]; omega) }
  have noE0 : OrdinaryTravel.NoEntry l dsY dsY := fun ds h1 _ lt =>
    absurd lt (Nat.not_lt.mpr h1.length_le)
  have result := runner.toCut st0 ⟨physY, kern, List.prefix_refl _, noE0, rfl⟩ ex eqn
  have armed : armedCount y.machine.external ≤ armedCount l.initial.external := frame80.kernel.armedBound
  exact indexedToCutWeaken result (by
    simp only [Parts.TokenizerLoop.loopNullBudget, shortReadBudget]
    omega)

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
