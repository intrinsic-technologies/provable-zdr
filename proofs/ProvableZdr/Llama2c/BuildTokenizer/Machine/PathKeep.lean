import ProvableZdr.Llama2c.Calls.FdopenReady
import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerSpec
import ProvableZdr.Llama2c.Musl.Stdio.FopenInvMemory
import ProvableZdr.Llama2c.Musl.Stdio.FdopenRetained
import ProvableZdr.Llama2c.Musl.Stdio.Formats

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Mallocng StackWords

/-- Retain the tokenizer pathname through the allocator call inside fopen. -/
def keepPath (a : Fopen.Context) (p : Ptr) : Fopen.Context := {a with keep := (p,8) :: a.keep}

theorem callerKeepPath {a : Fopen.Context} {above p}
    (caller : FopenCaller a 1120 above)
    (layout : Llama2c.ReadCheckpoint.StdioLayout a.E a.tp a.caller.rsp 1120 above)
    (read : Readable a.caller.mem p 8) (high : a.caller.rsp.toNat + above ≤ p.toNat)
    (apart : ∀ r ∈ (ctxAddr,ctxSize) :: a.H.regions.map Region.range, NumDisjoint (p,8) r) :
    FopenCaller (keepPath a p) 1120 above := by
  have heap := caller.heap
  have errnoLow : (errnoAddr a.tp).toNat + 4 ≤ 0x419000 := by rw [layout.tpEq]; decide
  have floor := layout.stackBase
  have bottom := caller.window.at_ (k:=1120) (by decide)
  refine { caller with heap := { heap with keepOff := ?_, keepMapped := ?_ },
                       keepOuter := ?_, keepInner := ?_, keepScratch := ?_ }
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact ⟨fun r hr => apart _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr,rfl⟩)),
        apart _ List.mem_cons_self, Or.inr (by change (errnoAddr a.tp).toNat + 4 ≤ p.toNat; omega)⟩
    · exact heap.keepOff x rest
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact read
    · exact heap.keepMapped x rest
  · exact fun i hi => List.mem_cons_of_mem _ (caller.keepOuter i hi)
  · exact fun i hi => List.mem_cons_of_mem _ (caller.keepInner i hi)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · right; change (a.caller.rsp - BitVec.ofNat 64 1120).toNat + 1024 ≤ p.toNat
      have := caller.window.low; omega
    · exact caller.keepScratch x rest

private theorem replyMemory {a tid e raw m} (r : Fopen.TimerReply a tid e raw m) :
    Fopen.ReplyMemory a.caller m := by
  obtain ⟨prior, expired, before⟩ := r.before
  obtain ⟨k, result, after_⟩ := r.result
  have view := Fopen.memory result
  have start := before.memory (before.current.symm.trans r.current)
  have finish := after_.memory (view.1.trans r.current)
  exact ⟨finish.1.trans (view.2.2.2.2.2.trans (start.1.trans expired.memory.1)),
    finish.2.trans (view.2.2.2.1.trans (start.2.trans expired.memory.2.1))⟩

private theorem replyAgree {a : Fopen.Context} {above tid e raw m}
    (win : Window a.caller.mem a.caller.rsp 1120 above) (top : 8 ≤ above)
    (r : Fopen.TimerReply a tid e raw m) : Agree a.caller.mem m a.caller.rsp 1120 above := by
  have g := Agree.of_kept win (save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem)
    (slotsIn a.caller rfl (by decide) top _)
  have same := replyMemory r
  exact g.trans ⟨congrArg (·.getD {}) same.space, fun b n _ => Musl.memLoad_of_memory same.space same.backing b n⟩

private theorem closeCurrent {tid token e m k} (close : Fopen.TimerClosed tid token e m k) :
    e.1.external.current = some tid := by
  obtain ⟨ans, call, _, record, ok, _⟩ := close.completed
  rw [←ok.1]
  cases cur : e.1.external.current with
  | none => simp [Ladder.completedSyscall,cur] at record
  | some t =>
    simp only [Ladder.completedSyscall,cur,Option.bind_eq_bind,Option.bind_some] at record
    obtain ⟨task,_,record⟩ := Option.bind_eq_some_iff.mp record
    repeat' (split at record <;> try contradiction)
    all_goals exact congrArg (fun c : Ladder.Syscall => some c.tid) (Option.some.inj record)

private theorem closeMemory {tid token e m final_} (close : Fopen.TimerClosed tid token e m final_)
    (ready : Musl.CallsReady m) :
    final_.currentSpace? = m.currentSpace? ∧ final_.backing = m.backing := by
  obtain ⟨start,expired,before⟩ := close.before
  obtain ⟨args,k,_,effect,after_⟩ := close.effect
  have current := closeCurrent close
  have startReady := Musl.CallsReady.expiryKeeps.along expired ready
  have kept := effect.kept (before.noKvm startReady.kvm)
  have view : k.currentSpace? = e.1.external.currentSpace? := by
    unfold KernelData.currentSpace? KernelData.currentTask? KernelData.task? KernelData.space?
    rw [kept.1,kept.2.1,kept.2.2.1]
  have startMem := before.memory (before.current.symm.trans current)
  have endMem := after_.memory (kept.1.trans current)
  exact ⟨endMem.1.trans (view.trans (startMem.1.trans expired.memory.1)),
    endMem.2.trans (kept.2.2.2.trans (startMem.2.trans expired.memory.2.1))⟩

/-- A null fopen preserves all eight bytes of a retained pathname, on both a
    raw open denial and a null FILE allocation followed by close. -/
theorem failedOpenPath {a : Fopen.Context} {p tid o rs above}
    (res : Fopen.TimerResult a tid o rs) (null : word o.values 0 = 0)
    (caller : FopenCaller a 1120 above)
    (layout : Llama2c.ReadCheckpoint.StdioLayout a.E a.tp a.caller.rsp 1120 above)
    (member : (p,8) ∈ a.keep) (high : a.caller.rsp.toNat + above ≤ p.toNat) :
    Readable o.store p 8 ∧ ∀ i < 8,
      memLoad o.store (p + BitVec.ofNat 64 i) 8 = memLoad a.caller.mem (p + BitVec.ofNat 64 i) 8 := by
  have win := caller.window
  have top := caller.top
  have rd : Readable a.caller.mem p 8 := caller.heap.keepMapped _ member
  have outside (i : Nat) (hi : i < 8) :
      Outside a.caller.rsp 1120 above (p + BitVec.ofNat 64 i) 1 := by
    have base := rd.1
    exact ⟨by rw [toNat_add_ofNat base hi]; omega, .inr (by rw [toNat_add_ofNat base hi]; omega)⟩
  cases res with
  | @denied e v m raw nominal reply err rawValue saved zero frame errno expired =>
    have g := replyAgree win top reply
    have spv : word v 4 = a.caller.rsp - BitVec.ofNat 64 40 := saved.sp
    have fs : word v 53 = a.tp := (congrArg Prod.fst saved.ctrl).trans caller.tpEq
    have slot6 : word v 4 - 8 = a.caller.rsp - BitVec.ofNat 64 48 := by rw [spv]; bv_omega
    have spill := KeptBytes.store m (word v 4 - 8) Fopen.normPC
    have gs := g.trans (Agree.of_kept (g.window win) spill (by rw [slot6]; exact storeIn (by decide) top))
    have en : Musl.errnoSlot (Fopen.spilled v m) (word v 53) = errnoAddr a.tp := by
      rw [fs]
      unfold Musl.errnoSlot errnoAddr
      rw [gs.load _ _ caller.heap.tpOut,caller.heap.errno.2.1]
    have errnoLow : (errnoAddr a.tp).toNat + 4 ≤ 0x419000 := by rw [layout.tpEq]; decide
    have floor := layout.stackBase
    have finish := expired.memory
    refine ⟨⟨rd.1,Accessible.of_space' ((congrArg (·.getD {}) finish.1).trans (frame.space.trans g.space)) rd.2⟩,?_⟩
    intro i hi
    let b := p + BitVec.ofNat 64 i
    have out : Outside a.caller.rsp 1120 above b 1 := outside i hi
    rw [Musl.memLoad_of_memory finish.1 finish.2.1]
    apply Eq.trans _ (g.load b 8 out)
    apply frame.load out.1
    intro x hx
    have w := g.window win
    simp only [Fopen.normRanges,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact w.outApart out ⟨48,by decide,by dsimp only; omega,slot6⟩
    · exact w.outApart out ⟨64,by decide,by dsimp only; omega,by dsimp only; rw [spv]; bv_omega⟩
    · exact w.outApart out ⟨80,by decide,by dsimp only; omega,by dsimp only; rw [spv]; bv_omega⟩
    · dsimp only; rw [en]
      have address : b.toNat = p.toNat + i := toNat_add_ofNat rd.1 hi
      exact w.injective.apart out.1 (by have := win.high; omega) (.inr (by change (errnoAddr a.tp).toNat + 4 ≤ b.toNat; omega))
  | opened _ _ _ _ nz value _ => exact (nz (value.symm.trans null)).elim
  | @failed e m v inner mid ans event nominalClose reply saved child returned zero closed _ finalTimers =>
    have g := replyAgree win top reply
    have sp : inner.rsp = a.caller.rsp - BitVec.ofNat 64 48 := child.sp
    have spv : word v 4 = a.caller.rsp - BitVec.ofNat 64 40 := saved.sp
    have inChild : ∀ x ∈ Fopen.childWrites a.caller v, InWindow a.caller.rsp 1120 above x := by
      intro x hx
      simp only [Fopen.childWrites,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨48,by decide,by dsimp only; omega,by dsimp only; rw [spv]; bv_omega⟩
      · exact ⟨48,by decide,by dsimp only; omega,rfl⟩
    have entered := g.trans (Agree.of_kept (g.window win) child.frame inChild)
    have innerWindow := (entered.window win).lower (d:=48) (by decide)
    have atMalloc := Agree.of_kept innerWindow (Fdopen.prefixFrame inner)
      (slotsIn inner sp (by decide) (by omega) _)
    obtain ⟨nominal, outcome, fdTimers, same⟩ := returned
    have nullFile : word nominal.values 0 = 0 :=
      (congrArg (fun a : Fopen.Out => word a.values 0) same).symm.trans zero
    obtain ⟨H,z,allocated,A,_,failure|success⟩ := outcome.allocation
    · obtain ⟨_,_,atReturn⟩ := failure
      have toMid := fdTimers.memory
      have ready := Musl.CallsReady.expiryKeeps.along fdTimers (atReturn ▸ A.heap.sys.ready)
      have shut := closeMemory closed ready
      have space := (finalTimers.memory.1.trans (shut.1.trans toMid.1)).trans
        (congrArg KernelData.currentSpace? atReturn)
      have backing := (finalTimers.memory.2.1.trans (shut.2.trans toMid.2.1)).trans
        (congrArg KernelData.backing atReturn)
      have mapped := (A.heap.keepAfter _ member).2
      refine ⟨⟨mapped.1,Accessible.of_space' (congrArg (·.getD {}) space) mapped.2⟩,?_⟩
      intro i hi
      rw [Musl.memLoad_of_memory space backing]
      exact (FileHeap.fieldKept (off:=i) (bits:=8) A.heap.keep member (by omega)).trans
        ((atMalloc.load _ 8 ((outside i hi).lower (d:=48) (by decide) win.low)).trans
          (entered.load _ 8 (outside i hi)))
    · exact (success.file.rep.nonnull nullFile).elim

/-- The failed-open diagnostic can read the original NUL-terminated /t argument. -/
theorem failedOpenCString {a : Fopen.Context} {p tid o rs above}
    (res : Fopen.TimerResult a tid o rs) (null : word o.values 0 = 0)
    (caller : FopenCaller a 1120 above)
    (layout : Llama2c.ReadCheckpoint.StdioLayout a.E a.tp a.caller.rsp 1120 above)
    (member : (p,8) ∈ a.keep) (high : a.caller.rsp.toNat + above ≤ p.toNat)
    (path : CString a.caller.mem p (Formats.ascii "/t")) : CString o.store p (Formats.ascii "/t") := by
  obtain ⟨read,bytes⟩ := failedOpenPath res null caller layout member high
  have len : (Formats.ascii "/t").length = 2 := by decide +kernel
  refine ⟨path.1, read.sub (Nat.le_refl _) (by rw [len]; omega), ?_⟩
  intro i hi
  rw [bytes i (by simp only [List.length_append, len, List.length_singleton] at hi; omega)]
  exact path.2.2 i hi

end ProvableZdr.Llama2c.BuildTokenizer.Machine
