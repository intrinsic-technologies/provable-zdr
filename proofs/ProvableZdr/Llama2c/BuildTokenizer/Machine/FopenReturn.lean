import ProvableZdr.Llama2c.BuildTokenizer.Machine.PathKeep
import ProvableZdr.Llama2c.BuildTokenizer.BuildBeforeOpen
import ProvableZdr.Llama2c.BuildTokenizer.BuildEdges
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerPublic

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Musl.Stdio Img Mallocng

private theorem openedAfterTimers {k m p old kind} (opened : Fdopen.Opened k p old kind)
    (space : m.currentSpace? = k.currentSpace?) (backing : m.backing = k.backing) : Fdopen.Opened m p old kind := by
  have fields (ptr : Ptr) (off n : Nat) : field m ptr off n = field k ptr off n :=
    Musl.memLoad_of_memory space backing _ _
  obtain ⟨rep,flags,mode,rpos,rend,wbase,wpos,wend,lbf,head,prev,next,back⟩ := opened
  exact ⟨rep.ofFields (congrArg (·.getD {}) space) (fun off n _ => fields _ off n),
    (fields ..).trans flags,(fields ..).trans mode,(fields ..).trans rpos,(fields ..).trans rend,
    (fields ..).trans wbase,(fields ..).trans wpos,(fields ..).trans wend,(fields ..).trans lbf,
    (Musl.memLoad_of_memory space backing _ _).trans head,(fields ..).trans prev,(fields ..).trans next,
    fun nz => (fields ..).trans (back nz)⟩

/-- Facts about the one FILE and the allocator's own heap at a nonnull
    physical fopen return, including the after-expiry descriptor and list links. -/
structure OpenedFile (a : Fopen.Context) (out : Fopen.Out) (J : HeapState) : Prop where
  file : Fdopen.Opened out.store (word out.values 0) a.old a.kind
  descriptor : DescriptorIs out.store a.kind.fd (.file a.inode)
  allocs : J.allocs = (word out.values 0,allocationBytes) :: a.H.allocs
  charge : Budget.CallCharge (some allocationBytes) (word out.values 0) a.H J
  base : J.dataBase = a.H.dataBase

theorem fopenOpened {a : Fopen.Context} {tid out rs} (res : Fopen.TimerResult a tid out rs)
    (nonnull : word out.values 0 ≠ 0) : ∃ J, OpenedFile a out J := by
  cases res with
  | denied _ _ _ _ zero _ _ _ => exact (nonnull zero).elim
  | failed _ _ _ _ _ _ zero _ => exact (nonnull zero).elim
  | @opened ev m v inner mid log reply saved child childPost nz value expiry =>
    obtain ⟨nominal,actual,fdTimers,same⟩ := childPost
    have valueEq := congrArg (fun z : Fopen.Out => word z.values 0) same
    change word mid.values 0 = word nominal.values 0 at valueEq
    have ptr := value.trans valueEq
    have space := expiry.memory.1.trans fdTimers.memory.1
    have backing := expiry.memory.2.1.trans fdTimers.memory.2.1
    obtain ⟨tbl,entry,opened,selected,fd,found,target⟩ := actual.2.2.1
    have descriptor : DescriptorIs out.store a.kind.fd (.file a.inode) :=
      ⟨tbl,entry,opened,(expiredSelection expiry).1.trans ((expiredSelection fdTimers).1.trans selected),
        fd,expiredRegular expiry (expiredRegular fdTimers found target) target,target⟩
    obtain ⟨J,z,alloc,A,returned,failed|done_⟩ := actual.allocation
    · exact (nonnull (ptr.trans failed.1)).elim
    · have size : (word z 7).toNat = allocationBytes := by rw [A.live.di]; rfl
      have charge := A.heap.charge
      change Budget.CallCharge (some (word z 7).toNat) (word alloc.values 0) a.H J at charge
      rw [size,returned,←ptr] at charge
      exact ⟨J,ptr.symm ▸ openedAfterTimers done_.file space backing,descriptor,ptr.symm ▸ done_.allocs,charge,A.heap.dataBase⟩

/-- RBX protects the first argument across the tokenizer's fopen call. -/
theorem fopenSavedPath {v w} (args : Build.BytePieces.OpenArgs v w) : word w 3 = word w 7 :=
  (congrArg (Value.get 64) (args.saved.get 3 (by decide) (by decide))).trans args.path.symm

/-- The native FILE-success arm reaches the header-read block. Both NULL
    arms reach the open diagnostic with a readable, unchanged /t string. -/
def OpenGuard (a : Fopen.Context) (out : Fopen.Out) (path : Ptr) (outer : Build.Frames) : Prop :=
  (word out.values 0 ≠ 0 ∧ (∃ J, OpenedFile a out J) ∧ ∃ w,
    (Build.block 7 Fn.build_tokenizer.b7 out.values out.store outer).blockStep image =
      .next (Build.block 8 Fn.build_tokenizer.b8 w out.store outer) ∧ RegistersKeptBut [19] out.values w) ∨
  (word out.values 0 = 0 ∧ ∃ w,
    (Build.block 7 Fn.build_tokenizer.b7 out.values out.store outer).blockStep image =
      .next (Build.block 24 Fn.build_tokenizer.b24 w out.store outer) ∧ RegistersKeptBut [19] out.values w ∧
    word w 3 = path ∧ CString out.store (word w 3) (Formats.ascii "/t"))

theorem fopenThen {l : Launch} {dest stop ds entry I suffix outer p above} {a : Fopen.Context}
    (pc : a.caller.ret = 0x404402) (caller : Llama2c.Calls.FopenCaller a 1120 above)
    (layout : Llama2c.ReadCheckpoint.StdioLayout a.E a.tp a.caller.rsp 1120 above)
    (member : (p,8) ∈ a.keep) (high : a.caller.rsp.toNat + above ≤ p.toNat)
    (savedPath : word a.caller.args 3 = p) (path : CString a.caller.mem p (Formats.ascii "/t"))
    (next : ∀ q i y (out : Fopen.Out) rs, I (q++[.run i]) y →
      Agrees instrs.lifting y → Running y l.tid (Build.block 7 Fn.build_tokenizer.b7 out.values out.store outer) →
      OnlyTask y.machine l.tid → (Fopen.timerSpec l.tid).post a out rs → NativeReplies l entry (ds++q) rs →
      let finish := (ds++q)++[.run i]
      (Ladder.trace P l.initial finish).ending = .exhausted → atPrefix l finish = y.machine → out.store = y.machine.external → OpenGuard a out p outer →
      IndexedToCut l dest stop finish y.machine suffix) :
    IndexedResume l instrs dest stop ds entry I (Fopen.timerSpec l.tid) a (Build.frames 7 0x404402 outer) suffix := by
  intro q z u out rs inv ex atZ agree run only ret post history
  have pop : Thread.ret image (Build.frames 7 0x404402 outer) out =
      .next (Build.block 7 Fn.build_tokenizer.b7 out.values out.store outer) := by
    unfold Build.frames
    rw [Thread.ret_call,post.1.1,pc,ite_eq_left (by decide),Thread.enter_of_func Build.lookup]; rfl
  refine ⟨_,pop,?_⟩
  intro i y before go inv' ag' returned alone live atY store
  apply next q i y out rs inv' ag' returned alone post history live atY (store.trans (congrArg (fun s : KernelState => s.external) atY))
  by_cases zero : word out.values 0 = 0
  · obtain ⟨w,step,unchanged⟩ := Build.openFailed _ _ outer zero
    have rbx : word out.values 3 = word a.caller.args 3 := post.1.2.2.1
    have actual : word w 3 = p :=
      (congrArg (Value.get 64) (unchanged.get 3 (by decide) (by decide))).trans (rbx.trans savedPath)
    exact .inr ⟨zero,w,step,unchanged,actual,actual.symm ▸ failedOpenCString post.2.2 zero caller layout member high path⟩
  · exact .inl ⟨zero,fopenOpened post.2.2 zero,Build.opened _ _ _ zero⟩

theorem fopenToCut {l : Launch} {dest stop ds I suffix outer} {a : Fopen.Context}
    {F : CallerFrame l instrs stop} (malloc : SatisfiesCalls image "malloc" (Fdopen.allocator l.tid))
    (handoff : NativeHandoff l instrs dest stop ds F I
      (NativeEnd l instrs (Fopen.timerSpec l.tid) a (Build.frames 7 0x404402 outer)))
    {q x t} (ready : Fopen.TimerReady a) (mem : a.caller.mem = x.machine.external)
    (entered : Thread.enterFn image "fopen" a.caller.args x.machine.external (Build.frames 7 0x404402 outer) = some t)
    (live : (Ladder.trace P l.initial (ds++q)).ending = .exhausted) (atX : atPrefix l (ds++q) = x.machine)
    (inv : I q x) (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (alone : OnlyTask x.machine l.tid)
    (room : F.expiryBudget ≤ suffix) (resume : IndexedResume l instrs dest stop ds (ds++q) I
      (Fopen.timerSpec l.tid) a (Build.frames 7 0x404402 outer) suffix) :
    IndexedToCut l dest stop (ds++q) x.machine (suffix+1+callsBudget image "fopen" (Fopen.timerSpec l.tid) 0) := by
  obtain ⟨thread,en,game⟩ := (Fopen.timerContract malloc).budget 0 a a.caller.args x.machine.external
    (Nat.le_refl _) ⟨⟨rfl,mem.symm⟩,(congrArg KernelData.current mem).trans run.current,ready⟩ _
  cases Option.some.inj (en.symm.trans entered)
  exact allocatorToCutAndSites handoff (game _ instrs.lifting l.tid run.current alone _ ReplyHistory [])
    live atX inv ag run alone room (fun _ _ h => h.elim) resume

end ProvableZdr.Llama2c.BuildTokenizer.Machine
