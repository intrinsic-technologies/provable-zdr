import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderExitFrame
import ProvableZdr.Llama2c.ReadCheckpoint.HeapExitMemory
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileMalloc
import ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapTimers

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Musl.Stdio Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.Main.BuildTokenizerSampler

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- In addition to the shutdown globals, the next reader call needs the
    spilled transformer pointer sixteen bytes above the return slot. -/
structure OpenWords (sp : Ptr) (m k : KernelData) : Prop where
  exit : ExitMemoryFrame m k
  spill : memLoad k (sp+16) 64 = memLoad m (sp+16) 64
  pipes : k.pipes = m.pipes

theorem OpenWords.trans {sp m k z} (a : OpenWords sp m k) (b : OpenWords sp k z) : OpenWords sp m z :=
  ⟨a.exit.trans b.exit,b.spill.trans a.spill,b.pipes.trans a.pipes⟩

private theorem exitSame {m k : KernelData} (space : k.currentSpace? = m.currentSpace?)
    (back : k.backing = m.backing) : ExitMemoryFrame m k :=
  ExitMemoryFrame.same (congrArg (·.getD {}) space) (Musl.memLoad_of_memory space back)

private theorem pipesTimers {m k : KernelData} (time : TimersExpired m k) : k.pipes = m.pipes := by
  induction time with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem OpenWords.timers (sp : Ptr) {m k : KernelData} (h : TimersExpired m k) : OpenWords sp m k :=
  ⟨exitSame h.memory.1 h.memory.2.1,Musl.memLoad_of_memory h.memory.1 h.memory.2.1 _ _,pipesTimers h⟩

private theorem stackWords {sp m k ws} (win : Window m sp 1120 488)
    (floor : 0x419000 ≤ sp.toNat - 1120) (fr : KeptBytes m k ws)
    (positions : ∀ r ∈ ws, ∃ j : Nat, j ≤ 1120 ∧ r = (sp - BitVec.ofNat 64 j,8)) :
    OpenWords sp m k := by
  have atSlot {r} (h : r ∈ ws) : 0x4180ac ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ sp.toNat+8 := by
    obtain ⟨j,small,rfl⟩ := positions r h
    simp only [win.at_ small]
    omega
  have high := win.high
  have at16 : (sp + 16).toNat = sp.toNat + 16 := toNat_add_ofNat high (by decide : 16 < 488)
  refine ⟨ExitMemoryFrame.stack win.injective fr (fun r hr => ⟨(atSlot hr).1,by have := (atSlot hr).2; omega⟩),
    fr.load_disj win.injective (by rw [at16]; omega) ?_,?_⟩
  · intro r hr
    have h := (atSlot hr).2
    refine ⟨by omega,.inr ?_⟩
    change r.1.toNat + r.2 ≤ (sp + 16).toNat
    rw [at16]; omega
  · obtain ⟨_,eqn⟩ := fr.eq
    rw [eqn]

private theorem replyMem {a tid e raw m} (r : Fopen.TimerReply a tid e raw m) : Fopen.ReplyMemory a.caller m := by
  obtain ⟨prior,expired,before⟩ := r.before
  obtain ⟨k,result,after_⟩ := r.result
  have view := Fopen.memory result
  have start := before.memory (before.current.symm.trans r.current)
  have finish := after_.memory (view.1.trans r.current)
  exact ⟨finish.1.trans (view.2.2.2.2.2.trans (start.1.trans expired.memory.1)),
    finish.2.trans (view.2.2.2.1.trans (start.2.trans expired.memory.2.1))⟩

private theorem replyWords {a tid e raw m} (r : Fopen.TimerReply a tid e raw m)
    (win : Window a.caller.mem a.caller.rsp 1120 488) (floor : 0x419000 ≤ a.caller.rsp.toNat-1120) :
    OpenWords a.caller.rsp a.caller.mem m ∧ Memory.space m = Memory.space a.caller.mem := by
  have spills := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
  have pref := stackWords win floor spills (by
    intro x hx; obtain ⟨⟨i,z⟩,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨8*i.val,by have := i.isLt; omega,rfl⟩)
  have mem := replyMem r
  have pipes : m.pipes = (Fopen.input a.caller).pipes := by
    obtain ⟨prior,h,before⟩ := r.before
    obtain ⟨k,out,back⟩ := r.result
    have first := congrArg KernelData.pipes before.eq_tasks
    have last := congrArg KernelData.pipes back.eq_tasks
    have same : k.pipes = e.1.external.pipes := by
      rcases out with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
    exact last.trans (same.trans (first.trans (pipesTimers h)))
  exact ⟨pref.trans ⟨exitSame mem.space mem.backing,Musl.memLoad_of_memory mem.space mem.backing _ _,pipes⟩,
    (congrArg (·.getD {}) mem.space).trans spills.space⟩

private theorem mallocEntryWords {a tid e raw m v inner} (r : Fopen.TimerReply a tid e raw m)
    (saved : Fopen.Saved a.caller v) (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token)
    (win : Window a.caller.mem a.caller.rsp 1120 488) (floor : 0x419000 ≤ a.caller.rsp.toNat-1120) :
    OpenWords a.caller.rsp a.caller.mem (OpenEntry.callMem inner true) := by
  obtain ⟨prev,view⟩ := replyWords r win floor
  have linked := stackWords (win.of_space view) floor child.frame (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|tail
    · refine ⟨48,by decide,Prod.ext ?_ rfl⟩
      change word v 4 - 8 = a.caller.rsp - 48
      rw [saved.sp]; change a.caller.rsp - 40 - 8 = a.caller.rsp - 48; bv_omega
    · obtain rfl := List.mem_singleton.mp tail
      exact ⟨48,by decide,rfl⟩)
  apply (prev.trans linked).trans
  apply stackWords (win.of_space (child.frame.space.trans view)) floor (Fdopen.prefixFrame inner)
  intro x hx
  obtain ⟨⟨i,z⟩,_,rfl⟩ := List.mem_map.mp hx
  refine ⟨48+8*i.val,by have := i.isLt; omega,Prod.ext ?_ rfl⟩
  change StackWords.slot inner i = _
  rw [Window.slot_eq inner (show inner.rsp = a.caller.rsp-BitVec.ofNat 64 48 from child.sp) i,
    BitVec.sub_sub,BitVec.ofNat_add]

private theorem heapExit {a : Fopen.Context} {inner args o H depth}
    (caller : FopenCaller a 1120 488) (geo : StdioLayout a.E a.tp a.caller.rsp 1120 488)
    (sp : inner.rsp = a.caller.rsp - 48) (live : OpenEntry.Live inner true args)
    (hp : HeapPost ((a.wrap inner).heap args) o H depth) (hd : depth ≤ 1024) :
    ExitMemoryFrame (OpenEntry.callMem inner true) o.store := by
  apply ExitMemoryFrame.heap (c:=(a.wrap inner).heap args) caller.heap.inv hp geo
  have eqn : scratchBase ((a.wrap inner).heap args) depth = a.caller.rsp - BitVec.ofNat 64 (96+depth) := by
    change word args 4 - BitVec.ofNat 64 depth = _
    rw [live.stack,Window.slot_eq inner sp,BitVec.ofNat_add]
    change a.caller.rsp - 48 - 48 - BitVec.ofNat 64 depth = a.caller.rsp - (96 + BitVec.ofNat 64 depth)
    rw [BitVec.sub_sub,BitVec.sub_sub,←BitVec.add_assoc]; rfl
  rw [eqn,caller.window.at_ (by omega)]
  have := geo.stackBase
  omega

private theorem afterInitWords {l} {p : FileMalloc l} {pages n o rs} (origin : FileOrigin p pages)
    (result : p.openResult n o rs) (nz : word o.values 0 ≠ 0) : OpenWords p.a.caller.rsp p.mid.store n.store := by
  let sp := p.a.caller.rsp
  have done_ := result.finished nz
  obtain ⟨ws,fr,ranges⟩ := fdopenFinishRanges p.child.sp origin.empty p.allocation done_
  have win := origin.window.window
  have floor := origin.layout.stackBase
  have high := win.high
  have ptr : (sp+16).toNat = sp.toNat + 16 := toNat_add_ofNat high (by decide : 16 < 488)
  have bound : (sp+16).toNat+8 ≤ Memory.userLimit := by rw [ptr]; dsimp only [sp]; omega
  have inWin : Within (sp+16,8) (windowRange sp 2208 488) := by
    change (sp-BitVec.ofNat 64 2208).toNat ≤ _ ∧ _ ≤ (sp-BitVec.ofNat 64 2208).toNat+_
    rw [ptr,win.base]; dsimp only [sp]; have := win.low; omega
  have load {addr : Ptr} {bits : Nat} (low : addr.toNat + bits/8 ≤ Memory.userLimit)
      (side : (addr,bits) ∈ exitWords ∨ (addr = sp+16 ∧ bits = 64)) :
      memLoad n.store addr bits = memLoad p.mid.store addr bits := by
    apply fr.load_disj p.heap.inj low
    intro r hr
    rcases ranges r hr with part|rfl|⟨j,jlo,jhi,rfl⟩
    · refine ⟨Nat.le_trans part.2 (FileHeap.allocationAccess p.heap.inv done_.owned).1.1,?_⟩
      rcases side with static | ⟨rfl,rfl⟩
      · have bounds := exitWordBounds _ static
        have foreign : FileHeap.Foreign p.a.E addr (bits/8) := ⟨_,origin.layout.dataSeg,bounds.1,
          Nat.le_trans bounds.2 (by decide)⟩
        exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ part
          (alloc_foreign p.heap.inv done_.owned foreign).symm
      · exact NumDisjoint.within inWin part (alloc_foreign p.heap.inv done_.owned origin.layout.stackForeign).symm
    · refine ⟨by decide,?_⟩
      rcases side with static|⟨rfl,rfl⟩
      · exact (by unfold exitWords NumDisjoint; decide +kernel : ∀ r ∈ exitWords, NumDisjoint (r.1,r.2/8) (ListAdd.head,8)) _ static
      · exact .inr (by change 0x4177c0+8 ≤ (sp+16).toNat; rw [ptr]; dsimp only [sp] at *; omega)
    · have bj := win.at_ (k:=j) (by omega)
      refine ⟨(win.readAt (n:=8) (by omega : j≤2208) (by omega)).1,?_⟩
      rcases side with static|⟨rfl,rfl⟩
      · exact .inl (by have hi : addr.toNat + bits/8 ≤ 0x4180ac := (exitWordBounds _ static).2
                       change addr.toNat + bits/8 ≤ (p.a.caller.rsp-BitVec.ofNat 64 j).toNat
                       rw [bj]; omega)
      · apply Or.inr
        change (p.a.caller.rsp-BitVec.ofNat 64 j).toNat + 8 ≤ (sp+16).toNat
        rw [bj,ptr]; dsimp [sp]; omega
  exact ⟨⟨fun _ _ _ => fr.readable,fr.writable,fr.readable,fr.writable,
      fun _ _ h rd => load rd.1 (.inl h)⟩,load bound (.inr ⟨rfl,rfl⟩),
    by obtain ⟨_,eqn⟩ := fr.eq; rw [eqn]⟩

theorem successWords {l} {p : FileMalloc l} {pages n o rs} (origin : FileOrigin p pages)
    (caller : FopenCaller p.a 1120 488) (geo : StdioLayout p.a.E p.a.tp p.a.caller.rsp 1120 488)
    (keep : (p.a.caller.rsp,488) ∈ p.a.keep)
    (result : p.openResult n o rs) (nz : word o.values 0 ≠ 0) : OpenWords p.a.caller.rsp p.a.caller.mem o.store := by
  have before := mallocEntryWords p.opened p.saved p.child caller.window geo.stackBase
  let hp := p.allocation.heap
  have heap : OpenWords p.a.caller.rsp p.entry p.mid.store :=
    ⟨heapExit caller geo p.child.sp p.live hp (by decide),
     coveredLoad hp (show FileHeap.Covered p.a.keep (p.a.caller.rsp+16) 8 from ⟨_,_,16,keep,rfl,by decide⟩)
       (Nat.le_refl _),p.heap.frame.kernel.pipes⟩
  exact ((before.trans heap).trans (afterInitWords origin result nz)).trans (.timers _ (result.times nz))

private theorem replyAgree {a : Fopen.Context} {above tid e raw m}
    (win : Window a.caller.mem a.caller.rsp 1120 above) (top : 8 ≤ above)
    (r : Fopen.TimerReply a tid e raw m) : Agree a.caller.mem m a.caller.rsp 1120 above := by
  have g := Agree.of_kept win (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem)
    (slotsIn a.caller rfl (by decide) top _)
  have same := replyMem r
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

theorem failedWords {a tid o rs} (res : Fopen.TimerResult a tid o rs) (zero : word o.values 0 = 0)
    (caller : FopenCaller a 1120 488) (geo : StdioLayout a.E a.tp a.caller.rsp 1120 488) :
    ExitMemoryFrame a.caller.mem o.store := by
  have win := caller.window
  cases res with
  | @denied e v m raw nominal reply err ax saved null frame errno elapsed =>
    obtain ⟨before,space⟩ := replyWords reply win geo.stackBase
    have g := replyAgree win caller.top reply
    have spv : word v 4 = a.caller.rsp - BitVec.ofNat 64 40 := saved.sp
    have fs : word v 53 = a.tp := (congrArg Prod.fst saved.ctrl).trans caller.tpEq
    have slot6 : word v 4 - 8 = a.caller.rsp - BitVec.ofNat 64 48 := by rw [spv]; bv_omega
    have spill := KeptBytes.store m (word v 4 - 8) Fopen.normPC
    have gs := g.trans (Agree.of_kept (g.window win) spill (by rw [slot6]; exact storeIn (by decide) caller.top))
    have en : Musl.errnoSlot (Fopen.spilled v m) (word v 53) = errnoAddr a.tp := by
      rw [fs]; unfold Musl.errnoSlot errnoAddr; rw [gs.load _ _ caller.heap.tpOut,caller.heap.errno.2.1]
    apply before.exit.trans
    apply ExitMemoryFrame.trans _ (exitSame elapsed.memory.1 elapsed.memory.2.1)
    apply ExitMemoryFrame.stack (win.of_space space).injective frame
    have bound (j : Nat) (small : j ≤ 1120) :
        0x4180ac ≤ (a.caller.rsp - BitVec.ofNat 64 j).toNat ∧
          (a.caller.rsp - BitVec.ofNat 64 j).toNat+8 ≤ Memory.userLimit := by
      rw [win.at_ small]; have := geo.stackBase; have := win.high; omega
    intro x hx
    simp only [Fopen.normRanges,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · simpa only [Prod.fst,Prod.snd,slot6] using bound 48 (by decide)
    · have addr : word v 4-8-16 = a.caller.rsp-BitVec.ofNat 64 64 := by rw [spv]; bv_omega
      simpa only [Prod.fst,Prod.snd,addr] using bound 64 (by decide)
    · have addr : word v 4-8-32 = a.caller.rsp-BitVec.ofNat 64 80 := by rw [spv]; bv_omega
      simpa only [Prod.fst,Prod.snd,addr] using bound 80 (by decide)
    · dsimp only; rw [en,geo.tpEq]; decide
  | opened _ _ _ _ nz same _ => exact (nz (same.symm.trans zero)).elim
  | @failed e m v inner mid rs event nominalClose reply saved child returned null closed _ elapsed =>
    have pref := mallocEntryWords reply saved child win geo.stackBase
    obtain ⟨nominal,result,timers,same⟩ := returned
    have zeroN : word nominal.values 0 = 0 := (congrArg (fun a : Fopen.Out => word a.values 0) same).symm.trans null
    obtain ⟨H,args,alloc,A,_,fail|success⟩ := result.allocation
    · obtain ⟨_,_,store⟩ := fail
      have ready := Musl.CallsReady.expiryKeeps.along timers (store ▸ A.heap.sys.ready)
      obtain ⟨space,back⟩ := closeMemory closed ready
      have middle := heapExit caller geo child.sp A.live A.heap (by decide)
      exact (((pref.exit.trans middle).trans (store ▸ exitSame timers.memory.1 timers.memory.2.1)).trans
        (exitSame space back)).trans (exitSame elapsed.memory.1 elapsed.memory.2.1)
    · exact (success.file.rep.nonnull zeroN).elim

end ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites
