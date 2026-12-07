import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenExtra
import ProvableZdr.Llama2c.ReadCheckpoint.HeapInodes

namespace ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenExtra
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Img Musl.Stdio Llama2c.Calls Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader
open Llama2c.ReadCheckpoint.CheckpointReadObligations
open LinuxUser.Syscalls Mallocng StackWords

private theorem timerMem {m k} (h : TimersExpired m k) : SameMem m k :=
  ⟨h.memory.1, h.memory.2.1, (expiredFileFrame h).1⟩

private theorem replyMem {a tid e raw m} (reply : Fopen.TimerReply a tid e raw m) :
    SameMem (Fopen.input a.caller) m := by
  obtain ⟨_, elapsed, first⟩ := reply.before
  obtain ⟨_, result, last⟩ := reply.result
  exact (((timerMem elapsed).trans (phaseSame first (first.current.symm.trans reply.current)).1).trans
    (returnedSame result).1).trans (phaseSame last ((Fopen.memory result).1.trans reply.current)).1

private theorem keptInodes {m k ws} (fr : KeptBytes m k ws) (old : InodesUnmapped m) :
    InodesUnmapped k := by
  obtain ⟨_, eq⟩ := fr.eq
  exact old.of_view fr.space (by rw [eq])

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

private theorem closeMem {tid token e m final_} (close : Fopen.TimerClosed tid token e m final_)
    (ready : Musl.CallsReady m) : SameMem m final_ := by
  obtain ⟨start, expired, before⟩ := close.before
  obtain ⟨args, k, _, effect, after_⟩ := close.effect
  have cur := closeCurrent close
  have nk := before.noKvm (Musl.CallsReady.expiryKeeps.along expired ready).kvm
  have kept := effect.kept nk
  have closed : SameMem e.1.external k := by
    refine ⟨?_, kept.2.2.2, (close_outcome_resources nk effect).2.1⟩
    unfold KernelData.currentSpace? KernelData.currentTask? KernelData.task? KernelData.space?
    rw [kept.1, kept.2.1, kept.2.2.1]
  exact (((timerMem expired).trans (phaseSame before (before.current.symm.trans cur)).1).trans closed).trans
    (phaseSame after_ (kept.1.trans cur)).1

private structure PathAt (src : KernelData) (p : Ptr) (k : KernelData) : Prop where
  read : Readable k p 8
  load : memLoad k p 64 = memLoad src p 64
  inodes : InodesUnmapped k

private theorem PathAt.view {src p m k} (h : PathAt src p m) (same : SameMem m k) : PathAt src p k :=
  ⟨same.readable h.read, (same.load _ _).trans h.load, h.inodes.of_view same.mspace same.files⟩

private theorem fdopenPath {a : Fopen.Context} {tid e m v inner mid rs p}
    (win : Window a.caller.mem a.caller.rsp 1120 8)
    (above : a.caller.rsp.toNat + 8 ≤ p.toNat) (floor : 0x419000 ≤ p.toNat)
    (rd : Readable a.caller.mem p 8) (old : InodesUnmapped a.caller.mem)
    (member : (p, 8) ∈ a.keep) (empty : a.old = 0) (regions : a.H.regions = [])
    (reply : Fopen.TimerReply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token)
    (post : (Fdopen.timerSpec tid).post (a.wrap inner) mid rs) :
    PathAt a.caller.mem p mid.store ∧ (word mid.values 0 = 0 → Musl.CallsReady mid.store) := by
  have spills := save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
  have same := replyMem reply
  have g := (Agree.of_kept win spills (slotsIn a.caller rfl (by decide) (by decide) _)).trans
    ⟨same.mspace, fun b n _ => same.load b n⟩
  have sp : inner.rsp = a.caller.rsp - BitVec.ofNat 64 48 := child.sp
  have sv : word v 4 = a.caller.rsp - 40 := saved.sp
  have entered := g.trans (Agree.of_kept (g.window win) child.frame (by
    intro x hx
    simp only [Fopen.childWrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨48, by decide, by change 8 ≤ 48+8; decide, by dsimp only; rw [sv]; bv_omega⟩
    · exact ⟨48, by decide, by change 8 ≤ 48+8; decide, rfl⟩))
  have atMalloc := Agree.of_kept ((entered.window win).lower (d := 48) (by decide))
    (Fdopen.prefixFrame inner) (slotsIn inner sp (by decide) (by decide) _)
  have out : Outside a.caller.rsp 1120 8 p 8 := ⟨rd.1, .inr above⟩
  have unm := keptInodes (Fdopen.prefixFrame inner) (keptInodes child.frame
    ((keptInodes spills old).of_view same.mspace same.files))
  obtain ⟨nominal, result, times, eq⟩ := post
  obtain ⟨H, z, allocated, A, _, finish⟩ := result.allocation
  let hp := A.heap
  have u := InodesUnmapped.afterHeap (c := (a.wrap inner).heap z) unm hp (by
    rintro x ⟨r, hr, _⟩
    change r ∈ a.H.regions at hr
    simp [regions] at hr)
  have kept := hp.keepAfter (p,8) member
  have wordEq := FileHeap.fieldKept (off := 0) (bits := 64) hp.keep member (by decide)
  have wordLoad : memLoad allocated.store p 64 = memLoad (OpenEntry.callMem inner true) p 64 := by
    simpa [field] using wordEq
  have allocPath : PathAt a.caller.mem p allocated.store :=
    ⟨kept.2, wordLoad.trans
      ((atMalloc.load p 64 (out.lower (d := 48) (by decide) win.low)).trans (entered.load p 64 out)), u⟩
  rcases finish with ⟨_, _, eqStore⟩ | done_
  · have atNom : PathAt a.caller.mem p nominal.store := eqStore ▸ allocPath
    exact ⟨atNom.view (timerMem times), fun _ => Musl.CallsReady.expiryKeeps.along times (eqStore ▸ hp.sys.ready)⟩
  · obtain ⟨ws, fr, cases_⟩ := fdopenFinishRanges sp empty A done_
    have writes : memLoad nominal.store p 64 = memLoad allocated.store p 64 := by
      apply fr.load_disj hp.inj rd.1
      intro x hx
      rcases cases_ x hx with part | rfl | ⟨n, _, hi, rfl⟩
      · obtain ⟨r, hr, _, lo, hi⟩ := hp.inv.1.allocsGroup _ done_.owned
        have sep := NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
          (show Within (word nominal.values 0, allocationBytes) r.range from ⟨lo,hi⟩) (kept.1 r hr)
        exact ⟨Nat.le_trans part.2 (FileHeap.allocationAccess hp.inv done_.owned).1.1,
          NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ part sep⟩
      · exact ⟨by decide, .inr (Nat.le_trans (by decide : ListAdd.head.toNat + 8 ≤ 0x419000) floor)⟩
      · have bound : (a.caller.rsp - BitVec.ofNat 64 n).toNat + 8 ≤ p.toNat := by
          rw [win.at_ (by omega : n ≤ 1120)]; omega
        exact ⟨Nat.le_trans bound (by have := rd.1; omega), .inr bound⟩
    have finished : PathAt a.caller.mem p nominal.store :=
      ⟨fr.readable kept.2, writes.trans allocPath.load, keptInodes fr u⟩
    exact ⟨finished.view (timerMem times), fun zero =>
      (done_.file.rep.nonnull ((congrArg (fun o : Fopen.Out => word o.values 0) eq).symm.trans zero)).elim⟩

private theorem fopenPath {a : Fopen.Context} {tid p o rs}
    (win : Window a.caller.mem a.caller.rsp 1120 8)
    (above : a.caller.rsp.toNat + 8 ≤ p.toNat) (floor : 0x419000 ≤ a.caller.rsp.toNat - 1120)
    (rd : Readable a.caller.mem p 8) (old : InodesUnmapped a.caller.mem)
    (member : (p,8) ∈ a.keep) (empty : a.old = 0) (regions : a.H.regions = [])
    (fs : word a.caller.args 53 = 0x418078) (tls : memLoad a.caller.mem 0x418078 64 = 0x418078)
    (result : Fopen.TimerResult a tid o rs) : PathAt a.caller.mem p o.store := by
  have floorP : 0x419000 ≤ p.toNat := by omega
  cases result with
  | opened reply saved child post _ _ time =>
    exact ((fdopenPath win above floorP rd old member empty regions reply saved child post).1).view (timerMem time)
  | failed reply saved child post zero close _ time =>
    obtain ⟨path,ready⟩ := fdopenPath win above floorP rd old member empty regions reply saved child post
    exact (path.view (closeMem close (ready zero))).view (timerMem time)
  | @denied e v m raw nominal reply _ _ saved _ frame _ elapsed =>
    have spills := save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
    have same := replyMem reply
    have g := (Agree.of_kept win spills (slotsIn a.caller rfl (by decide) (by decide) _)).trans
      ⟨same.mspace, fun b n _ => same.load b n⟩
    have sv : word v 4 = a.caller.rsp - 40 := saved.sp
    have link : word v 4 - 8 = a.caller.rsp - BitVec.ofNat 64 48 := by rw [sv]; bv_omega
    have spill := KeptBytes.store m (word v 4 - 8) Fopen.normPC
    have gs := g.trans (Agree.of_kept (g.window win) spill (by rw [link]; exact storeIn (by decide) (by decide)))
    have tlsOut : Outside a.caller.rsp 1120 8 0x418078 8 :=
      ⟨by decide, .inl (Nat.le_trans (by decide : (0x418078 : Ptr).toNat + 8 ≤ 0x419000) floor)⟩
    have en : Musl.errnoSlot (Fopen.spilled v m) (word v 53) = 0x4180ac := by
      rw [show word v 53 = 0x418078 from (congrArg Prod.fst saved.ctrl).trans fs]
      unfold Musl.errnoSlot
      rw [gs.load _ 64 tlsOut, tls]
      rfl
    have bound (n : Nat) (hn : n ≤ 1120) : (a.caller.rsp - BitVec.ofNat 64 n).toNat + 8 ≤ p.toNat := by
      rw [win.at_ hn]; omega
    have out : Outside a.caller.rsp 1120 8 p 8 := ⟨rd.1, .inr above⟩
    have low : ∀ r ∈ Fopen.normRanges v m, r.1.toNat + r.2 ≤ p.toNat := by
      intro r hr
      simp only [Fopen.normRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · dsimp only; rw [link]; exact bound 48 (by decide)
      · dsimp only; rw [link, BitVec.sub_sub]; exact bound 64 (by decide)
      · dsimp only; rw [link, BitVec.sub_sub]; exact bound 80 (by decide)
      · dsimp only; rw [en]; exact Nat.le_trans (by decide : (0x4180ac : Ptr).toNat + 4 ≤ 0x419000) floorP
    have load := frame.load_disj (n := 64) (g.window win).injective rd.1 (fun r hr =>
      ⟨by have := low r hr; have := rd.1; omega, .inr (low r hr)⟩)
    have atNom : PathAt a.caller.mem p nominal :=
      ⟨frame.readable (Musl.Stdio.Exit.readableOfSpace g.space rd), load.trans (g.load p 64 out),
       keptInodes frame ((keptInodes spills old).of_view same.mspace same.files)⟩
    exact atNom.view (timerMem elapsed)

theorem fopenExtra {l ds0 H ds s a v o rs} (frame : ReaderFrame l ds0 H .start ds s)
    (extra : ReaderExtra l ds0 s.external) (pre : (Fopen.timerSpec l.tid).pre a v s.external)
    (context : ReaderFopenContext l ds0 H a) (regs : ReaderCallEntry l ds0 v)
    (post : (Fopen.timerSpec l.tid).post a o rs) : ReaderExtra l ds0 o.store := by
  let p := reg (atPrefix l ds0) .rdi
  have slot : CheckpointSlot l ds0 H (atPrefix l ds0) := frame.cut0.extra
  have mem : s.external = a.caller.mem := pre.1.2
  have args : v = a.caller.args := pre.1.1
  have sp : a.caller.rsp = readerSp l ds0 - 96 := by change word a.caller.args 4 = _; rw [← args]; exact regs.rsp
  have fs : word a.caller.args 53 = 0x418078 := args ▸ regs.fs
  obtain ⟨above, w, top8⟩ := frame.statics.window
  have win : Window a.caller.mem a.caller.rsp 1120 8 := by rw [←mem, sp]; exact w.shrink (by decide) top8
  have ge := frame.statics.floor
  have spNat : a.caller.rsp.toNat = (readerSp l ds0).toNat - 96 := by
    rw [sp]; exact rsp_sub_toNat (k := 96) (by omega)
  let top := readerSp l ds0 + 24 + 968
  have eq : readerSp l ds0 = top - 992 := by dsimp only [top]; bv_omega
  have sp0 : (readerSp l ds0).toNat = top.toNat - 992 := by
    rw [eq]; exact slot.locals.heap.window.at_ (by decide : 992 ≤ 32712)
  have high : top.toNat ≤ p.toNat := slot.modelPath.2.2.2.2.1
  have hctx : (p,8) ∈ a.keep ∧ a.old = 0 ∧ a.H.regions = [] := by
    obtain ⟨k,_,rfl⟩ := context
    have first : H = firstHeap l := frame.cut0.budget
    exact ⟨List.mem_cons_self, rfl, first ▸ rfl⟩
  have h := fopenPath win (p := p) (by omega) (by omega) (mem ▸ extra.pathRead)
    (mem ▸ extra.unmapped) hctx.1 hctx.2.1 hctx.2.2 fs (mem ▸ frame.statics.tls.2) post.2.2
  have oldLoad : memLoad a.caller.mem p 64 = memLoad (atPrefix l ds0).external p 64 := mem ▸ extra.pathLoad
  have load := h.load.trans oldLoad
  exact ⟨h.read, load, pathBytesOfLoad (checkpointPathWord slot frame.cut0.kernel.toKernelStore) load h.read, h.inodes⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenExtra
