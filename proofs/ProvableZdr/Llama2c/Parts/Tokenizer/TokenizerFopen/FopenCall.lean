import ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenShell
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableMalloc
import ProvableZdr.Llama2c.MapWeights.InteriorSites
import ProvableZdr.Llama2c.Main.Cleanup.ClosePipes
import ProvableZdr.Llama2c.Main.Cleanup.CloseTimers
import ProvableZdr.Llama2c.Main.Cleanup.TransformerClose
import ProvableZdr.Llama2c.Main.Cleanup.SamplerAdmission
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptGap
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapTimers
import ProvableZdr.Llama2c.Main.StartupLegs.Launch
import ProvableZdr.Mallocng.AllocMeta.Frame

/-! Unconditional scoped handoff (`tokFopenToCut`) and launch-uniform budget
    (`fopenCallBudget`) for `build_tokenizer`'s `fopen("/t", "rb")` call
    (`Fopen.timerSpec l.tid`).

    Executes `fopen` end-to-end across three stages:
    1. **Shell + `SYS_open`:** `shellWalk_fopenRequest` → `inlineSyscallToCut`
       (`Fopen.openSite`) → either `shellWalk_denied` + `shellReturnToCut`
       (returning NULL on error) or `shellWalk_toChild` + `shellWalk_fdopenToMalloc`
       to `malloc(1264)` entry.
    2. **Nested `malloc(1264)`:** `tableMallocAt (FileHeap.rule l.tid)` with
       `tableMallocInteriorSitesFor (FileHeap.rule l.tid)`, commuting any
       intervening `TimersExpired` across `HeapPre`/`HeapPost`, lifting
       `AllocatorInterior` from `OpenEntry.calledFrame true :: Fopen.childFrame :: outer`
       to `outer`, and transporting `KernelFacts` via `kernelAfterHeap`.
    3. **Post-malloc shell + optional `SYS_close`:** `Fdopen.afterMallocTimer` →
       `shellWalk_fdopenAfterMalloc` → either `shellWalk_fileReturn` +
       `shellReturnToCut` (non-NULL FILE*) or `shellWalk_closeRequest` →
       `inlineSyscallToCut` (`Fopen.closeSite`) → `shellWalk_closeReturn` +
       `shellReturnToCut` (NULL after closing fd 4).

    Delivers `AllocatorInterior`, `NativeReplies`, `Running`, `ReturnThread`,
    `(Fopen.timerSpec l.tid).post`, and post-RET `go`/`ag1`/`run1`/`only1`/`ex1`/
    `at1`/`store1`/`phys1`/`kern1` directly to the caller's continuation so
    `OpenPostProof.openPost` plugs in 1-to-1 with zero receipt hypotheses. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserPrelude
open LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng ScratchDepth.Interior Musl.Stdio Img
open ProvableZdr.Llama2c.MapWeights

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000


/-! ### 0. Polymorphic `tableMallocInteriorSitesFor` (from `TableSites`) -/

private theorem fopenWrapperSite {l entry turns H pages n}
    (heap : HeapAt l entry H) (initial : PageAllowance l entry pages)
    (gap : NoReturn l entry turns) (wrap : WrapperEntry l entry (entry ++ turns))
    (pc : (atPrefix l (entry ++ turns)).RIP = 0x40639d)
    (size : (reg (atPrefix l (entry ++ turns)) .rdi).toNat = n)
    (imageBound : (firstHeap l).dataBase ≤ 3)
    (fits : 3 + pages + needPages n ≤ 5368709120/4096)
    (limit : CurrentDataLimit (atPrefix l entry).external) : SiteFacts l (entry ++ turns) := by
  have after {k k' : KernelData} (times : TimersExpired k k')
      (inv : HeapInv (heapEnv l) k H) (lim : CurrentDataLimit k) :
      HeapInv (heapEnv l) k' H ∧ CurrentDataLimit k' := by
    induction times with
    | refl => exact ⟨inv,lim⟩
    | expire _ _ _ _ _ ih => exact ih inv.expired lim
  obtain ⟨inv,lim⟩ := after wrap.timers heap.inv limit
  constructor
  · intro addr loc _
    dsimp only
    intro _
    obtain rfl := loc.rip.symm.trans pc
    obtain ⟨ns,k,hist⟩ := heap.history
    refine ⟨⟨H,inv,heap.base,ns,k,hist.travel turns gap⟩,?_⟩
    intro J recorded
    refine ⟨recorded.inv.2.2.budget,?_⟩
    intro proc lims selected limits
    obtain ⟨ns,k,paid⟩ := recorded.history
    have counted := initial.travel gap J ns k paid
    have base : J.dataBase ≤ 3 := recorded.base ▸ imageBound
    have soft := lim.soft selected limits
    change 5368709120 ≤ lims.soft.toNat at soft
    change J.dataBase + J.dataPages + needPages (if (0x40639d : BitVec 64) = 0x406040 then _ else _) ≤ lims.soft.toNat / 4096
    rw [ite_eq_right (by decide : (0x40639d : BitVec 64) ≠ 0x406040),size]
    omega
  · intro atExit
    exact absurd (pc.symm.trans atExit.rip) (by decide : (0x40639d : BitVec 64) ≠ 0x401040)

/-- Site coverage for one tokenizer table or FILE allocation under any reply rule,
    including every scheduler alias of the public entry before its physical first RET. -/
private theorem tableMallocInteriorSitesFor (rule : KernelState × Decision → Prop)
    {l entry start outer now x n H pages} {c : HeapCall} {args t}
    (pre : (mallocSpec rule).pre c args start.machine.external)
    (enter : Thread.enterFn image "malloc" args start.machine.external outer = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (path : AllocatorInterior l instrs entry start outer now x)
    (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64)
    (size : (reg start.machine .rdi).toNat = n)
    (closed : heapCallsClosed l entry) (heap : HeapAt l entry H) (initial : PageAllowance l entry pages)
    (imageBound : (firstHeap l).dataBase ≤ 3) (fits : 3 + pages + needPages n ≤ 5368709120/4096)
    (limit : CurrentDataLimit (atPrefix l entry).external) : SiteFacts l now := by
  have reach : MallocReach.certificate.InteriorPC l entry start outer := MallocReach.interiorPC rule l entry start outer c args t pre enter ag run only floor sockets zombies
  have repeated : WrapperIdentity 0x40639d l entry start outer := MallocReach.wrapperIdentity rule l entry start outer c args t pre enter ag run only floor sockets zombies
  have bound : AllocatorStackBound l instrs entry start outer := malloc_stackBound rule l entry start outer c args t pre enter ag run only floor sockets zombies
  have span : entry <+: now := by
    induction path with
    | entryState => exact List.prefix_refl _
    | step _ _ _ ih => exact ih.trans (List.prefix_append _ _)
  rcases MallocReach.classify reach path with ⟨_,_,_,pc⟩ | ordinary
  · have wrap := repeated path pc
    have arg := Llama2c.ReadCheckpoint.checkpointWrapperArgument path ag run only wrap.history
    rw [←path.physical.2] at arg
    obtain ⟨turns,rfl⟩ := span
    apply fopenWrapperSite heap initial _ wrap pc ((congrArg BitVec.toNat arg).trans size) imageBound fits limit
    apply mapperInteriorGap path closed bound room
    intro p z inside pub
    rcases MallocReach.classify reach inside with ⟨_,_,_,at_⟩ | off
    · exact (repeated inside at_).rsp
    · exact (MallocReach.noPublic off pub).elim
  · exact MallocReach.ordinarySites ordinary

/-! ### 1. `TimersExpired` transport for `HeapPre`, `HeapPost`, `mallocSpec`, and `KernelRoom` -/

private theorem timersExpired_trans {a b c : KernelData}
    (h1 : TimersExpired a b) (h2 : TimersExpired b c) : TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm hf ht ha _ ih => exact .expire tm hf ht ha (ih h2)

private theorem timersExpired_setTask {a b : KernelData} {t : Tid} {task : Task}
    (h : TimersExpired a b) :
    TimersExpired (a.setTask t task) (b.setTask t task) := by
  induction h with
  | refl => exact .refl _
  | @expire k k' file opened st dl tm found targ armed _ ih =>
    exact .expire tm found targ armed ih

private theorem timersExpired_fields {a b : KernelData} (h : TimersExpired a b) :
    b.currentSpace? = a.currentSpace? ∧
    Memory.space b = Memory.space a ∧
    b.backing = a.backing ∧
    b.fileSystem = a.fileSystem ∧
    b.current = a.current ∧
    b.tasks = a.tasks ∧
    b.spaces = a.spaces ∧
    b.processes = a.processes ∧
    b.currentProcess? = a.currentProcess? := by
  have eq := timers_rest h
  have hcur : b.current = a.current := by simpa using congrArg KernelData.current eq
  have htasks : b.tasks = a.tasks := by simpa using congrArg KernelData.tasks eq
  have hspaces : b.spaces = a.spaces := by simpa using congrArg KernelData.spaces eq
  have hback : b.backing = a.backing := by simpa using congrArg KernelData.backing eq
  have hfs : b.fileSystem = a.fileSystem := by simpa using congrArg KernelData.fileSystem eq
  have hprocs : b.processes = a.processes := by simpa using congrArg KernelData.processes eq
  have hct : b.currentTask? = a.currentTask? := by
    unfold KernelData.currentTask? KernelData.task?; rw [hcur, htasks]
  have hcs : b.currentSpace? = a.currentSpace? := by
    unfold KernelData.currentSpace? KernelData.space?; rw [hct, hspaces]
  have hcp : b.currentProcess? = a.currentProcess? := by
    unfold KernelData.currentProcess? KernelData.process?; rw [hct, hprocs]
  exact ⟨hcs, congrArg (·.getD {}) hcs, hback, hfs, hcur, htasks, hspaces, hprocs, hcp⟩

private theorem heapInv_timers {E : HeapEnv} {H : HeapState} {a b : KernelData}
    (h : TimersExpired a b) (inv : HeapInv E a H) : HeapInv E b H := by
  induction h with
  | refl => exact inv
  | expire _ _ _ _ _ ih => exact ih inv.expired

private theorem memByte_timers {a b : KernelData} (h : TimersExpired a b) (p : BitVec 64) :
    memByte b p = memByte a p := by
  have ⟨hcs, _, hback, _⟩ := timersExpired_fields h
  simp only [memByte, PhysicalMemory.read, Machine.Platform.readByte, hcs, hback]

private theorem memLoad_timers {a b : KernelData} (h : TimersExpired a b) (p : BitVec 64) (bits : Nat) :
    memLoad b p bits = memLoad a p bits := by
  have ⟨hcs, _, hback, _⟩ := timersExpired_fields h
  exact Musl.memLoad_of_memory hcs hback p bits

private theorem readable_timers {a b : KernelData} (h : TimersExpired a b) {p : BitVec 64} {n : Nat}
    (hr : Readable a p n) : Readable b p n := by
  have ⟨_, hsp, _⟩ := timersExpired_fields h
  exact ⟨hr.1, Accessible.of_space' hsp hr.2⟩

private theorem writable_timers {cm : X86.UserProcess.CodeMap} {a b : KernelData} (h : TimersExpired a b)
    {p : BitVec 64} {n : Nat} (hw : Writable cm a p n) : Writable cm b p n := by
  have ⟨_, hsp, _⟩ := timersExpired_fields h
  exact ⟨hw.1, Accessible.of_space' hsp hw.2.1, fun x hx => Apart.of_space' hsp (hw.2.2 x hx)⟩

private theorem auxvAt_timers {a b : KernelData} (h : TimersExpired a b) {p : BitVec 64} {aux : List (Nat × Nat)}
    (ha : Musl.AuxvAt a p aux) : Musl.AuxvAt b p aux := by
  refine ⟨readable_timers h ha.1, fun i hi => ?_, (memLoad_timers h _ 64).trans ha.2.2⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha.2.1 i hi
  exact ⟨h1, h2, h3, (memLoad_timers h _ 64).trans h4, (memLoad_timers h _ 64).trans h5⟩

private theorem heapPre_of_timers {c : HeapCall} {args : Regs} {m k : KernelData}
    (pre : HeapPre c args m) (h : TimersExpired m k) :
    HeapPre { c with call := ⟨args, k⟩ } args k := by
  obtain ⟨rfl, rfl⟩ := pre.holds
  have ⟨hcs, hsp, hback, hfs, _, _, _, _, hcp⟩ := timersExpired_fields h
  have hretEq : (⟨c.call.args, k⟩ : Call).ret = c.call.ret := memLoad_timers h c.call.rsp 64
  refine ⟨⟨rfl, rfl⟩,
    ⟨readable_timers h pre.ret.1, hretEq ▸ pre.ret.2⟩,
    pre.inj.of_space hsp,
    heapInv_timers h pre.inv,
    ⟨readable_timers h pre.errno.1, (memLoad_timers h c.tp 64).trans pre.errno.2.1,
      readable_timers h pre.errno.2.2.1, writable_timers h pre.errno.2.2.2⟩,
    pre.fs, pre.df,
    ⟨pre.stack.1, readable_timers h pre.stack.2.1, writable_timers h pre.stack.2.2⟩,
    pre.keepApartAtLeastOne,
    fun r hr => readable_timers h (pre.keepMappedAtLeastOne r hr),
    pre.scratchApart,
    ⟨Musl.CallsReady.expiryKeeps.along h pre.sys.ready,
      by obtain ⟨sp, hsp0, hok⟩ := pre.sys.space; exact ⟨sp, hcs.trans hsp0, hok⟩,
      ⟨fun p hp => hback ▸ pre.sys.allocated.files p (hfs ▸ hp),
       fun a p o hl => hback ▸ pre.sys.allocated.mapped a p o (hsp ▸ hl)⟩,
      by simpa only [Basic.Space.FilesApart, hsp, hfs] using pre.sys.files,
      by obtain ⟨proc, hpr⟩ := pre.sys.process; exact ⟨proc, hcp.trans hpr⟩⟩,
    fun hinit => by
      obtain ⟨rd, aux, hlen, hat, hrand, hap⟩ := pre.auxv hinit
      have hl := memLoad_timers h libcAuxvAddr 64
      exact ⟨readable_timers h rd, aux, hlen, hl ▸ auxvAt_timers h hat,
        fun e he tag => readable_timers h (hrand e he tag),
        fun w hw => hl ▸ hap w hw⟩,
    pre.rspAlign, pre.tlsApart, pre.code,
    fun n hreq hle proc lim hpr hlim => pre.room n hreq hle proc lim (hcp ▸ hpr) hlim⟩

private theorem kernelKept_of_timers_left {m k m' : KernelData}
    (h : TimersExpired m k) (kept : KernelKept k m') : KernelKept m m' := by
  have ⟨_, hsp, _, _, hcur, htasks, hspaces, _, _⟩ := timersExpired_fields h
  obtain ⟨t, task, phase, k2, hcurK, htaskK, htimesK, hbackK, hotherK, horigK⟩ := kept
  have hcurM : m.current = some t := hcur.symm.trans hcurK
  have htaskM : m.task? t = some task := by unfold KernelData.task? at htaskK ⊢; rw [← htasks]; exact htaskK
  refine ⟨t, task, phase, k2, hcurM, htaskM,
    timersExpired_trans (timersExpired_setTask h) htimesK,
    hbackK,
    fun sid hne => (hotherK sid hne).trans (by unfold KernelData.space?; rw [hspaces]),
    fun x mp hm hne => by
      obtain ⟨old, hold, horig⟩ := horigK x mp hm hne
      exact ⟨old, hsp ▸ hold, horig⟩⟩

private theorem mallocPost_of_timers {rule} {c : HeapCall} {k : KernelData} {o rs}
    (h : TimersExpired c.call.mem k)
    (post : (mallocSpec rule).post { c with call := ⟨c.call.args, k⟩ } o rs) :
    (mallocSpec rule).post c o rs := by
  have ⟨_, hsp, hback, hfs, hcur, _, _, _, _⟩ := timersExpired_fields h
  obtain ⟨htrace, H', hp, hbk, hres⟩ := post
  refine ⟨hcur ▸ htrace, H', ?_, ?_, hres⟩
  · have hretEq : (⟨c.call.args, k⟩ : Call).ret = c.call.ret := memLoad_timers h c.call.rsp 64
    refine ⟨⟨hretEq ▸ hp.returns.1, hp.returns.2⟩, hp.inv, hp.inj, hp.errno,
      fun r hr i hi => (hp.keep r hr i hi).trans (memByte_timers h _),
      ⟨fun x hoff => (hp.frame.mappings x hoff).trans (congrArg (fun sp => sp.mappingAt? x) hsp),
       fun x hx hoff hout => (hp.frame.bytes x hx hoff hout).trans (memByte_timers h x),
       ⟨hp.frame.files.1.trans hfs, fun p hp' off hoff =>
          (hp.frame.files.2 p (hfs.symm ▸ hp') off hoff).trans (by rw [hback])⟩,
       kernelKept_of_timers_left h hp.frame.kernel⟩,
      hp.sys, hp.dataBase, hp.keepAfterAtLeastOne, hp.df, hp.charge, hp.cold⟩
  · intro r hr i hi
    exact (hbk r hr i hi).trans (memByte_timers h _)

private theorem expiredRoom {a b : KernelData} {ptr : Ptr} {token : Bool}
    (h : TimersExpired a b) (room : OpenEntry.KernelRoom a ptr token) :
    Nonempty (OpenEntry.KernelRoom b ptr token) := by
  induction h with
  | refl => exact ⟨room⟩
  | expire _ _ _ _ _ ih =>
    exact ih { room with noKvm := noKvm_expiredKernel room.noKvm _ _ _ _ }

/-! ### 2. `heapCallsClosed`, `NoReturn`, `HeapAt`, and `PageAllowance` across `NoEntry` -/

private theorem noReturn_of_noEntry {l : Launch} {ds turns : List Decision}
    (closed : heapCallsClosed l ds) (noE : OrdinaryTravel.NoEntry l ds (ds ++ turns)) :
    NoReturn l ds turns := by
  apply noReturnOfMain closed
  intro entry stop dsLe entryLe stopLe lt pub
  exact (noE entry dsLe (entryLe.trans stopLe) (Nat.lt_of_lt_of_le lt stopLe.length_le) pub).elim

private theorem heapCallsClosed_of_noEntry {l : Launch} {ds q : List Decision}
    (pref : ds <+: q) (closed : heapCallsClosed l ds) (noE : OrdinaryTravel.NoEntry l ds q) :
    heapCallsClosed l q := by
  intro entry entryLe lt pub
  by_cases hlt : entry.length < ds.length
  · obtain ⟨seen, hs1, hs2, hpop⟩ := closed entry (List.prefix_of_prefix_length_le entryLe pref (Nat.le_of_lt hlt)) hlt pub
    exact ⟨seen, hs1, hs2.trans pref, hpop⟩
  · exact (noE entry (List.prefix_of_prefix_length_le pref entryLe (by omega)) entryLe lt pub).elim

private theorem heapAt_of_noEntry {l : Launch} {ds q : List Decision} {H : HeapState}
    (pref : ds <+: q) (closed : heapCallsClosed l ds) (noE : OrdinaryTravel.NoEntry l ds q)
    (heap0 : HeapAt l ds H) (invQ : HeapInv (heapEnv l) (atPrefix l q).external H) :
    HeapAt l q H := by
  obtain ⟨turns, rfl⟩ := pref
  obtain ⟨ns, k, hist⟩ := heap0.history
  exact ⟨invQ, heap0.base, ns, k, hist.travel turns (noReturn_of_noEntry closed noE)⟩

private theorem pageAllowance_of_noEntry {l : Launch} {ds q : List Decision} {pages : Nat}
    (pref : ds <+: q) (closed : heapCallsClosed l ds) (noE : OrdinaryTravel.NoEntry l ds q)
    (pages0 : PageAllowance l ds pages) :
    PageAllowance l q pages := by
  obtain ⟨turns, rfl⟩ := pref
  exact pages0.travel (noReturn_of_noEntry closed noE)

/-! ### 3. Lifting nested `malloc` `AllocatorInterior` to `outer` -/

private theorem interior_prefix {l ds x outer q z}
    (h : AllocatorInterior l instrs ds x outer q z) : ds <+: q := by
  induction h with
  | entryState => exact List.prefix_refl _
  | step _ _ _ ih => exact ih.trans (List.prefix_append _ _)

private theorem callers_length_le {P : Sym → Prop} {outer stack : List (Frame KernelData)}
    (h : Callers P outer stack) : outer.length ≤ stack.length := by
  induction h with
  | root => exact Nat.le_refl _
  | call _ _ ih => simp only [List.length_cons]; omega

private theorem notRetOfStackGt {l : Launch} {outer : List (Frame KernelData)} {x : State image}
    {t : Thread KernelData} {d : Decision}
    (run : Running x l.tid t) (hgt : outer.length < t.stack.length) :
    ¬ AllocatorRetDecision l outer x d := by
  rintro ⟨_, t', o, rfl, run', ret'⟩
  obtain rfl := run.thread_eq run'
  obtain ⟨_, _, _, hst, _⟩ := ret'
  rw [hst] at hgt
  exact Nat.lt_irrefl _ hgt

private theorem liftMallocInterior {l : Launch} {ds mStart q : List Decision}
    {x yStart z : State image} {outer : List (Frame KernelData)} {fr1 fr2 : Frame KernelData}
    (reach : MallocReach.certificate.InteriorPC l mStart yStart (fr1 :: fr2 :: outer))
    (inside0 : AllocatorInterior l instrs ds x outer mStart yStart)
    (insideM : AllocatorInterior l instrs mStart yStart (fr1 :: fr2 :: outer) q z) :
    AllocatorInterior l instrs ds x outer q z := by
  induction insideM with
  | entryState => exact inside0
  | @step q' z' y' d prev before go ih =>
    apply ih.step _ go
    have loc := (reach prev).1
    cases loc with
    | user runU inFn =>
      have hle := callers_length_le inFn.callers
      simp only [List.length_cons] at hle
      exact notRetOfStackGt runU (by omega)
    | pending pos _ _ _ =>
      rintro ⟨_, t', _, rfl, run', _⟩
      have h := pos.symm.trans run'.position
      cases h

/-! ### 4. `Observed`, `PhysicalFacts`, and `KernelFacts` across `open` and `close` replies -/

private theorem argsOk_v5_of_open {a : Syscalls.RawArguments}
    (h : Spec.Llama2c.ttyArgsOk 2 a = true) : Spec.Llama2c.argsOk 2 a = true := by
  simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_read,
    Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_open,
    Spec.Llama2c.openFlagsRO, Spec.Llama2c.openFlagsRO] using h

private theorem argsOk_v5_of_close {a : Syscalls.RawArguments}
    (h : Spec.Llama2c.ttyArgsOk 3 a = true) : Spec.Llama2c.argsOk 3 a = true := by
  simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_read,
    Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_open,
    Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_close, Spec.Llama2c.fdIn, Spec.Llama2c.fdIn] using h

private theorem observed_of_recorded_open {l : Launch} {s : KernelState} {answers : List Answer}
    (rec_ : Fopen.Recorded l.tid 2 (s, .reply answers)) :
    Observed l s (.reply answers) := by
  refine ⟨?_, by simp [Composition.decodeAt]⟩
  intro q hq
  change q ∈ ((Ladder.completedSyscall Spec.P s answers).map (s, ·)).toList at hq
  obtain ⟨call, hcomp, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
  obtain ⟨⟨htid, hargs, hopen⟩, hnum⟩ := rec_ answers rfl call hcomp
  refine ⟨htid, ?_, fun ho => by
    simpa [Spec.Llama2c.OpenPathOk, Spec.Llama2c.OpenPathOk, Spec.Llama2c.cPath, Spec.Llama2c.cPath] using hopen ho⟩
  rw [hnum] at hargs ⊢
  exact argsOk_v5_of_open hargs

private theorem observed_of_recorded_close {l : Launch} {s : KernelState} {answers : List Answer}
    (rec_ : Fopen.Recorded l.tid 3 (s, .reply answers)) :
    Observed l s (.reply answers) := by
  refine ⟨?_, by simp [Composition.decodeAt]⟩
  intro q hq
  change q ∈ ((Ladder.completedSyscall Spec.P s answers).map (s, ·)).toList at hq
  obtain ⟨call, hcomp, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
  obtain ⟨⟨htid, hargs, _⟩, hnum⟩ := rec_ answers rfl call hcomp
  refine ⟨htid, ?_, fun ho => by rw [hnum] at ho; cases ho⟩
  rw [hnum] at hargs ⊢
  exact argsOk_v5_of_close hargs

private theorem ftCompare (a b : FileTableId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFileTableId.ord]

local instance : Std.TransCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_swap := by intros; simp only [ftCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [ftCompare] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

local instance : Std.LawfulEqCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_of_compare := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg FileTableId.mk ((Std.compare_eq_iff_eq).mp ((ftCompare _ _).symm.trans h))

private theorem pipeFrameInstall4 {l : Launch} {s : KernelState} {k : KernelData}
    {task : Task} {id : FileId}
    (cur : k.current = some l.tid) (ht : k.currentTask? = some task)
    (before : PipeFrame l { s with external := k }) :
    PipeFrame l { s with external := k.installOpenFile task.fileTable 4 (OpenLookup.releaseFile id) false } := by
  let dst := k.installOpenFile task.fileTable 4 (OpenLookup.releaseFile id) false
  have taskFound : k.task? l.tid = some task := by simpa [KernelData.currentTask?, cur] using ht
  have tabLookup (fd : Nat) (ne : fd ≠ 4) :
      descriptionId? { s with external := dst } l.tid fd = descriptionId? { s with external := k } l.tid fd := by
    unfold descriptionId? KernelData.fileTable?
    have htask : dst.task? l.tid = some task := taskFound
    simp only [htask, taskFound, Bind.bind, Option.bind, Std.TreeMap.get?_eq_getElem?]
    change ((k.fileTables.modify task.fileTable (fun tbl => tbl.insert 4 ⟨k.freshOpenFile, false⟩))[task.fileTable]?).bind _ =
      (k.fileTables[task.fileTable]?).bind _
    rw [Std.TreeMap.getElem?_modify_self]
    cases htbl : k.fileTables[task.fileTable]? with
    | none => rfl
    | some tbl =>
      simp only [Option.map_some, Option.bind_some, FileTable.insert, Option.pure_def]
      change ((tbl.descriptors.insert 4 ⟨k.freshOpenFile, false⟩)[fd]?).bind _ = _
      rw [Std.TreeMap.getElem?_insert]
      split
      · rename_i heq; exact absurd (by simpa using heq) (Ne.symm ne)
      · rfl
  have descFile (fd : Nat) (ne : fd ≠ 4) {f : OpenFile}
      (old : descriptorFile? { s with external := k } l.tid fd = some f) :
      descriptorFile? { s with external := dst } l.tid fd = some f := by
    have idEq := tabLookup fd ne
    have unfoldK : descriptorFile? { s with external := k } l.tid fd =
        (descriptionId? { s with external := k } l.tid fd).bind (fun fid => k.openFiles.openFiles[fid]?) := by
      unfold descriptorFile? descriptionId?
      simp only [Bind.bind, Option.bind, Option.pure_def, KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?]
      cases k.task? l.tid <;> simp
      rename_i t; cases k.fileTables[t.fileTable]? <;> simp
      rename_i tbl; cases tbl.descriptors[fd]? <;> simp
    have unfoldD : descriptorFile? { s with external := dst } l.tid fd =
        (descriptionId? { s with external := dst } l.tid fd).bind (fun fid => dst.openFiles.openFiles[fid]?) := by
      unfold descriptorFile? descriptionId?
      simp only [Bind.bind, Option.bind, Option.pure_def, KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?]
      cases dst.task? l.tid <;> simp
      rename_i t; cases dst.fileTables[t.fileTable]? <;> simp
      rename_i tbl; cases tbl.descriptors[fd]? <;> simp
    rw [unfoldK] at old
    obtain ⟨fid, hfid, hfile⟩ := Option.bind_eq_some_iff.mp old
    rw [unfoldD, idEq, hfid, Option.bind_some]
    change (k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile id))[fid]? = some f
    have freshNe : k.freshOpenFile ≠ fid := by
      rintro rfl
      have hnone := OpenLookup.freshDescription (k := k)
      rw [Std.TreeMap.get?_eq_getElem?] at hnone
      rw [hnone] at hfile; contradiction
    rw [Std.TreeMap.getElem?_insert]
    simp [freshNe, hfile]
  have pipePred (p : PipeId) (access : OpenFile → Bool) :
      dst.openFiles.openFiles.toList.any (fun (_, f) =>
        match f.target.testPipe with | .is pipe => pipe == p && access f | .isNot | .unknown => false) =
      k.openFiles.openFiles.toList.any (fun (_, f) =>
        match f.target.testPipe with | .is pipe => pipe == p && access f | .isNot | .unknown => false) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨⟨key, g⟩, mem, yes⟩
      have hit : (k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile id))[key]? = some g :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
      rw [Std.TreeMap.getElem?_insert] at hit
      split at hit
      · cases hit; simp [OpenTarget.testPipe] at yes
      · exact ⟨(key, g), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit, yes⟩
    · rintro ⟨⟨key, f⟩, mem, yes⟩
      have hit : k.openFiles.openFiles[key]? = some f := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
      have ne : k.freshOpenFile ≠ key := by
        rintro rfl
        have hnone := OpenLookup.freshDescription (k := k)
        rw [Std.TreeMap.get?_eq_getElem?] at hnone
        rw [hnone] at hit; contradiction
      have hit' : (k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile id))[key]? = some f := by
        rw [Std.TreeMap.getElem?_insert]; simp [ne, hit]
      exact ⟨(key, f), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit', yes⟩
  refine ⟨descFile 0 (by decide) before.stdin, descFile 1 (by decide) before.stdout,
    descFile 2 (by decide) before.stderr, ?_, before.source, ?_, before.sink, ?_⟩
  · intro fd hfd
    have ne : fd ≠ 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl | rfl <;> decide
    exact (tabLookup fd ne).trans (before.identities fd hfd)
  · exact (pipePred l.ports.source (fun f => decide f.Writable)).trans before.closed
  · exact (congrArg (· || _) (pipePred l.ports.sink (fun f => decide f.Readable))).trans before.reader

private theorem physicalAndKernel_of_openReply {l : Launch} {x z : State image}
    {ckpt : FileId} {raw : BitVec 64} {k : KernelData} {u : Thread KernelData}
    (cur : x.machine.external.current = some l.tid)
    (ret : OpenEntry.Returned x.machine.external true ckpt l.ports.tokenizer raw k)
    (ph : PhaseChanged k z.machine.external l.tid)
    (runZ : Running z l.tid u)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (kern : KernelFacts l x.machine) :
    Calls.AllocatorReplies.PhysicalFacts l z.machine ∧ KernelFacts l z.machine := by
  have armK : armedCount k = armedCount x.machine.external := Fopen.openArmedCount ret
  have activeZ : UserOrSyscall z.machine l.tid := by
    obtain ⟨t', ft', usr'⟩ := runZ.user
    exact ⟨t', ft', .inl usr'⟩
  rcases ret with ⟨_, _, rfl⟩ | ⟨_, _, _, task, ht, rfl⟩
  · exact ⟨phys.phase cur ph activeZ, shellKernelPhase kern cur ph⟩
  · let dst := x.machine.external.installOpenFile task.fileTable 4 (OpenLookup.releaseFile l.ports.tokenizer) false
    let sDst : KernelState := { x.machine with external := dst }
    have taskFound : x.machine.external.task? l.tid = some task := by
      simpa [KernelData.currentTask?, cur] using ht
    have safeDst : Safe l.initial sDst l.tid l.ports := by
      refine ⟨phys.safe.completions, phys.safe.files, ?_, phys.safe.mapped, phys.safe.ttys, phys.safe.bounded⟩
      intro fd f hd
      unfold descriptorFile? at hd
      simp only [sDst, dst, KernelData.fileTable?, Bind.bind, Option.bind] at hd
      have htf : dst.task? l.tid = some task := taskFound
      change ((dst.task? l.tid).bind _ = some f) at hd
      rw [htf, Option.bind_some] at hd
      change (((x.machine.external.fileTables.modify task.fileTable
          (fun tbl => tbl.insert 4 ⟨x.machine.external.freshOpenFile, false⟩)).get? task.fileTable).bind _ = some f) at hd
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify_self] at hd
      cases htbl : x.machine.external.fileTables[task.fileTable]? with
      | none => rw [htbl] at hd; cases hd
      | some tbl =>
        rw [htbl] at hd
        simp only [Option.map_some, Option.bind_some, FileTable.insert] at hd
        change (((tbl.descriptors.insert 4 ⟨x.machine.external.freshOpenFile, false⟩).get? fd).bind _ = some f) at hd
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hd
        split at hd
        · simp only [Option.bind_some] at hd
          change (x.machine.external.openFiles.openFiles.insert x.machine.external.freshOpenFile
              (OpenLookup.releaseFile l.ports.tokenizer)).get? x.machine.external.freshOpenFile = some f at hd
          rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self] at hd
          cases Option.some.inj hd
          exact .inr (.inr ⟨.inr rfl, by simp⟩)
        · cases hent : tbl.descriptors[fd]? with
          | none => rw [hent] at hd; cases hd
          | some ent =>
            rw [hent, Option.bind_some] at hd
            change (x.machine.external.openFiles.openFiles.insert x.machine.external.freshOpenFile
                (OpenLookup.releaseFile l.ports.tokenizer)).get? ent.openFileId = some f at hd
            rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hd
            split at hd
            · cases Option.some.inj hd
              exact .inr (.inr ⟨.inr rfl, by simp⟩)
            · apply phys.safe.opened fd f
              unfold descriptorFile? KernelData.fileTable?
              simp only [taskFound, Bind.bind, Option.bind, Std.TreeMap.get?_eq_getElem?, htbl, hent]
              exact hd
    have pipeDst : PipeFrame l sDst := pipeFrameInstall4 cur ht phys.pipe
    have physDst : Calls.AllocatorReplies.PhysicalFacts l sDst :=
      ⟨safeDst, pipeDst,
       ⟨phys.space.regions, phys.space.ordered,
        ⟨phys.space.allocated.files, phys.space.allocated.mapped⟩⟩,
       phys.apart⟩
    have noKvmDst : NoKvm dst := by
      refine ⟨?_, kern.noKvm.vms⟩
      intro id f hf
      change (x.machine.external.openFiles.openFiles.insert x.machine.external.freshOpenFile
          (OpenLookup.releaseFile l.ports.tokenizer)).get? id = some f at hf
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hf
      split at hf
      · cases Option.some.inj hf; intro obj h; cases h
      · exact kern.noKvm.files id f (Std.TreeMap.get?_eq_getElem?.symm ▸ hf)
    have timersDst : ReachableTimersQuiet sDst l.tid := by
      intro fd f st dl hd htarget _
      rcases safeDst.opened fd f hd with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hp | hp, _⟩ <;> rw [hp] at htarget <;> cases htarget
    have ksDst : KernelStore sDst :=
      ⟨noKvmDst, kern.noHandler, kern.space, kern.process, kern.allocatedFiles, kern.allocatedMappings, kern.filesApart⟩
    have stagedDst : LaunchState.Staged dst l.tid := by
      obtain ⟨tS, gS, oS, stS, sgS⟩ := kern.staged
      exact ⟨tS, gS, ⟨oS.found, oS.group, oS.alone, oS.robust, oS.outsideInit, oS.children,
        oS.modeled, oS.external, oS.notifying, oS.zombies⟩, stS, sgS⟩
    have kernDst : KernelFacts l sDst :=
      ⟨ksDst, armK ▸ kern.armedBound, timersDst, kern.taskProcess, kern.dataLimit, kern.nofileLimit,
       kern.fsContext, kern.fileSystem, kern.idsMapped, kern.socketAbsent,
       stagedDst, kern.low, kern.quiet⟩
    exact ⟨physDst.phase cur ph activeZ, shellKernelPhase kernDst cur ph⟩

private theorem closeKernel_fileTables_eq (k : KernelData) (task : Task) (fd : Nat) (id : OpenFileId)
    (noKvm : NoKvm k) :
    (closeKernel k task fd id).fileTables = (k.modifyFileTable task.fileTable (·.erase fd)).fileTables := by
  let closed := k.modifyFileTable task.fileTable (·.erase fd)
  have safe : NoKvm closed := ⟨noKvm.files, noKvm.vms⟩
  change (if closed.openFileHeld id then closed else releasedFileResources closed id).fileTables = closed.fileTables
  split
  · rfl
  · simp only [releasedFileResources, releaseDriver_noKvm safe id]
    repeat' split
    all_goals rfl

private theorem closeRawFields {k dst : KernelData} {args : RawArguments} {inode : FileId}
    (out : CloseOutcome k args 0 dst) (nk : NoKvm k)
    (file : Musl.Stdio.DescriptorIs k (args.arg1.setWidth 32).toNat (.file inode)) :
    dst.sockets = k.sockets ∧ dst.notifyingChild = k.notifyingChild ∧
    dst.fsContexts = k.fsContexts ∧ dst.hostFacts = k.hostFacts := by
  obtain ⟨table, slot, f, selected, descriptor, opened, target⟩ := file
  cases out with
  | @closed task tab e taskAt tabAt atFd _ _ =>
    obtain rfl := Option.some.inj (tabAt.symm.trans selected)
    obtain rfl := Option.some.inj (atFd.symm.trans descriptor)
    let mid := k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
    have safe : NoKvm mid := ⟨nk.files, nk.vms⟩
    have seen : mid.openFiles.openFiles.get? e.openFileId = some f := opened
    by_cases held : mid.openFileHeld e.openFileId = true
    · simp only [closeKernel, show k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat) = mid from rfl,
        held, ite_true]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [closeKernel, show k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat) = mid from rfl,
        held]
      change (releasedFileResources mid e.openFileId).sockets = _ ∧ _
      simp only [releasedFileResources, releaseDriver_noKvm safe e.openFileId, seen, target, OpenTarget.testPipe]
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem physicalAndKernel_of_closeReply {l : Launch} {x z : State image}
    {args : RawArguments} {dst : KernelData} {u : Thread KernelData}
    (cur : x.machine.external.current = some l.tid)
    (arg4 : args.arg1 = Fopen.fd true)
    (live : DescriptorIs x.machine.external 4 (.file l.ports.tokenizer))
    (out : CloseOutcome x.machine.external args 0 dst)
    (ph : PhaseChanged dst z.machine.external l.tid)
    (runZ : Running z l.tid u)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (kern : KernelFacts l x.machine) :
    Calls.AllocatorReplies.PhysicalFacts l z.machine ∧ KernelFacts l z.machine := by
  have nk := kern.noKvm
  have fd4 : (args.arg1.setWidth 32).toNat = 4 := by rw [arg4]; decide
  have liveArg : DescriptorIs x.machine.external (args.arg1.setWidth 32).toNat (.file l.ports.tokenizer) := fd4 ▸ live
  have view := Llama2c.Main.Cleanup.Close.descriptions nk liveArg out
  obtain ⟨curD, tasksD, spacesD, backingD⟩ := out.kept nk
  obtain ⟨procsD, filesD, ttysD⟩ := close_outcome_resources nk out
  obtain ⟨socketsD, notifyD, contextsD, hostD⟩ := closeRawFields out nk liveArg
  let sDst : KernelState := { x.machine with external := dst }
  have taskEq : dst.task? l.tid = x.machine.external.task? l.tid := by unfold KernelData.task?; rw [tasksD]
  have selectedEq : dst.currentTask? = x.machine.external.currentTask? := by
    unfold KernelData.currentTask? KernelData.task?; rw [curD, tasksD]
  have spaceEq : dst.currentSpace? = x.machine.external.currentSpace? := by
    unfold KernelData.currentSpace? KernelData.space?; rw [selectedEq, spacesD]
  have mspaceEq : Memory.space dst = Memory.space x.machine.external := congrArg (·.getD {}) spaceEq
  have unfoldK (fd : Nat) : descriptorFile? x.machine l.tid fd =
      (descriptionId? x.machine l.tid fd).bind (fun fid => x.machine.external.openFiles.openFiles[fid]?) := by
    unfold descriptorFile? descriptionId?
    simp only [Bind.bind, Option.bind, Option.pure_def, KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?]
    cases x.machine.external.task? l.tid <;> simp
    rename_i t; cases x.machine.external.fileTables[t.fileTable]? <;> simp
    rename_i tbl; cases tbl.descriptors[fd]? <;> simp
  have unfoldD (fd : Nat) : descriptorFile? sDst l.tid fd =
      (descriptionId? sDst l.tid fd).bind (fun fid => dst.openFiles.openFiles[fid]?) := by
    unfold descriptorFile? descriptionId?
    simp only [sDst, Bind.bind, Option.bind, Option.pure_def, KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?]
    cases dst.task? l.tid <;> simp
    rename_i t; cases dst.fileTables[t.fileTable]? <;> simp
    rename_i tbl; cases tbl.descriptors[fd]? <;> simp
  have idAt (fd : Nat) : descriptionId? sDst l.tid fd =
      if 4 = fd then none else descriptionId? x.machine l.tid fd := by
    cases out with
    | @closed task table entry hcur htab _ _ _ =>
      have tf : x.machine.external.task? l.tid = some task := by simpa [KernelData.currentTask?, cur] using hcur
      have tables : (closeKernel x.machine.external task (args.arg1.setWidth 32).toNat entry.openFileId).fileTables =
          (x.machine.external.modifyFileTable task.fileTable (·.erase 4)).fileTables := by
        rw [fd4]
        exact closeKernel_fileTables_eq x.machine.external task 4 entry.openFileId nk
      have orig : x.machine.external.fileTables[task.fileTable]? = some table := by
        simpa [KernelData.currentFileTable?, hcur, KernelData.fileTable?] using htab
      unfold descriptionId?
      simp only [sDst, taskEq, tf, Bind.bind, Option.bind, KernelData.fileTable?,
        Std.TreeMap.get?_eq_getElem?, tables]
      change ((x.machine.external.fileTables.modify task.fileTable (·.erase 4))[task.fileTable]?).bind _ = _
      rw [Std.TreeMap.getElem?_modify_self, orig]
      simp only [Option.map_some, Option.bind_some, FileTable.erase]
      change ((table.descriptors.erase 4)[fd]?).bind _ = _
      rw [Std.TreeMap.getElem?_erase]
      simp only [Std.compare_eq_iff_eq]
      split <;> rfl
  have descPipe (fd : Nat) (ne : 4 ≠ fd) (p : PipeId) (flags : BitVec 32)
      (old : descriptorFile? x.machine l.tid fd = some (Llama2c.pipeFile p flags)) :
      descriptorFile? sDst l.tid fd = some (Llama2c.pipeFile p flags) ∧
      dst.pipe? p = x.machine.external.pipe? p := by
    rw [unfoldK] at old
    obtain ⟨fid, hfid, hfile⟩ := Option.bind_eq_some_iff.mp old
    rw [unfoldD, idAt fd, ite_eq_right ne, hfid, Option.bind_some]
    exact ⟨view.pipe fid (Llama2c.pipeFile p flags) p (Std.TreeMap.get?_eq_getElem?.trans hfile) rfl,
      view.queue fid (Llama2c.pipeFile p flags) p (Std.TreeMap.get?_eq_getElem?.trans hfile) rfl⟩
  obtain ⟨stdinD, srcQ⟩ := descPipe 0 (by decide) l.ports.source _ phys.pipe.stdin
  obtain ⟨stdoutD, sinkQ⟩ := descPipe 1 (by decide) l.ports.sink _ phys.pipe.stdout
  have stderrD := (descPipe 2 (by decide) l.ports.sink _ phys.pipe.stderr).1
  have pipeDst : PipeFrame l sDst :=
    ⟨stdinD, stdoutD, stderrD, fun fd hfd => by
        have ne : (4 : Nat) ≠ fd := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
          rcases hfd with rfl | rfl | rfl <;> decide
        rw [idAt fd, ite_eq_right ne]; exact phys.pipe.identities fd hfd,
     srcQ ▸ phys.pipe.source, (view.writer _).trans phys.pipe.closed,
     sinkQ ▸ phys.pipe.sink, (view.reader _).trans phys.pipe.reader⟩
  have safeDst : Safe l.initial sDst l.tid l.ports := by
    refine ⟨fun t u pres => phys.safe.completions t u (by unfold KernelData.task? at pres ⊢; rwa [tasksD] at pres),
      ⟨filesD.trans phys.safe.files.1, fun p hp off ho => by
        change dst.backing.read p off = _; rw [backingD]; exact phys.safe.files.2 p hp off ho⟩,
      ?_, ?_, ?_, ?_⟩
    · intro fd opened hit
      rw [unfoldD, idAt fd] at hit
      split at hit
      · contradiction
      · obtain ⟨id, chosen, found⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨old, orig, stable⟩ := view.before id opened (Std.TreeMap.get?_eq_getElem?.trans found)
        have before : descriptorFile? x.machine l.tid fd = some old := by
          rw [unfoldK, chosen, Option.bind_some]
          exact Std.TreeMap.get?_eq_getElem?.symm.trans orig
        have allowed := phys.safe.opened fd old before
        have same : opened = old := stable (by
          rcases allowed with ⟨_, t⟩ | ⟨_, t⟩ | ⟨t | t, _⟩
          · exact .inl ⟨_, t⟩
          · exact .inl ⟨_, t⟩
          · exact .inr ⟨_, t⟩
          · exact .inr ⟨_, t⟩)
        exact same ▸ allowed
    · intro u q hu hq
      exact phys.safe.mapped u q (by unfold KernelData.task? at hu ⊢; rwa [tasksD] at hu)
        (by unfold KernelData.space? at hq ⊢; rwa [spacesD] at hq)
    · intro t; simpa only [sDst, ttyWritten, KernelData.tty?, ttysD] using phys.safe.ttys t
    · simpa only [sDst, pipeBytes, sinkQ] using phys.safe.bounded
  have physDst : Calls.AllocatorReplies.PhysicalFacts l sDst :=
    ⟨safeDst, pipeDst,
     ⟨by simpa only [sDst, mspaceEq] using phys.space.regions,
      by simpa only [sDst, mspaceEq] using phys.space.ordered,
      ⟨fun p hp => by change dst.backing.nextPage > p; rw [backingD]; exact phys.space.allocated.files p (filesD ▸ hp),
       fun a p o hl => by change dst.backing.nextPage > p; rw [backingD]; exact phys.space.allocated.mapped a p o (mspaceEq ▸ hl)⟩⟩,
     by simpa only [sDst, Basic.Space.FilesApart, mspaceEq, filesD] using phys.apart⟩
  have memSame : Llama2c.Calls.SameMem x.machine.external dst := ⟨spaceEq, backingD, filesD⟩
  obtain ⟨readyD, procD, _⟩ := Llama2c.Main.Cleanup.Close.afterClose out (heapSysAtCut kern).ready
  have sysD := memSame.heapSys (heapSysAtCut kern) readyD procD
  have quietD : Quiet dst := kern.quiet.of_tasks tasksD
  have fsD : dst.currentFsContext? = x.machine.external.currentFsContext? := by
    unfold KernelData.currentFsContext? KernelData.fsContext?; rw [selectedEq, contextsD]
  have kernDst : KernelFacts l sDst := by
    refine ⟨⟨sysD.ready.kvm, sysD.ready.noHandler, sysD.space, sysD.process, sysD.allocated.1, sysD.allocated.2, sysD.files⟩,
      Nat.le_trans (CloseOutcome.armedCount nk out) kern.armedBound,
      Llama2c.Main.Cleanup.Close.rawQuiet cur out nk liveArg kern.timers,
      ?_, kern.dataLimit.of_currentProcess procD, ?_, ?_, filesD.trans kern.fileSystem, ?_, ?_, ?_, ?_, quietD⟩
    · intro task hit; apply kern.taskProcess task; unfold KernelData.task? at hit ⊢; rwa [tasksD] at hit
    · change ∃ group lim, dst.currentProcess? = some group ∧ _; rw [procD]; exact kern.nofileLimit
    · change ∃ ctx, dst.currentFsContext? = some ctx; rw [fsD]; exact kern.fsContext
    · change dst.hostFacts.fileIdentitiesMapped = _; rw [hostD]; exact kern.idsMapped
    · intro id; unfold KernelData.socket?; rw [socketsD]; exact kern.socketAbsent id
    · obtain ⟨task, group, one, status, signal⟩ := kern.staged
      refine ⟨task, group, ⟨?_, ?_, ?_, one.robust, one.outsideInit, ?_, one.modeled, one.external,
        notifyD.trans one.notifying, one.zombies.of_processes procsD⟩, status, signal⟩
      · change dst.tasks.get? l.tid = _; rw [tasksD]; exact one.found
      · change dst.processes.get? task.process = _; rw [procsD]; exact one.group
      · change dst.tasks.toList = _; rw [tasksD]; exact one.alone
      · unfold KernelData.childrenOf; rw [procsD]; exact one.children
    · change LaunchState.LowPages (Memory.space dst); rw [mspaceEq]; exact kern.low
  have activeZ : UserOrSyscall z.machine l.tid := by
    obtain ⟨t', ft', usr'⟩ := runZ.user
    exact ⟨t', ft', .inl usr'⟩
  have curDst : dst.current = some l.tid := curD.trans cur
  exact ⟨physDst.phase curDst ph activeZ, shellKernelPhase kernDst curDst ph⟩

/-! ### 5. Entry-register helpers for `fopen` and `malloc` -/

private theorem fopenEntryRspLive : (4, 4) ∈ entryMap (Fn.fopen.live 0) := by
  decide +kernel

private theorem mallocEntryRdiLive : (7, 7) ∈ entryMap (Fn.malloc.live 0) := by
  decide +kernel

private theorem mallocEntryRspLive : (4, 4) ∈ entryMap (Fn.malloc.live 0) := by
  decide +kernel

private theorem fopenEntryRsp {l : Launch} {x outer args t}
    (entered : Thread.enterFn image "fopen" args x.machine.external outer = some t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) :
    word args 4 = reg x.machine .rsp := by
  rw [Thread.enterFn_of_func Fopen.lookup, Thread.enter_of_func Fopen.lookup] at entered
  cases entered
  have rel := running_relation ag run
  obtain ⟨e, found, _⟩ := rel.boundary.rip
  have link : image.entry "fopen" = some ⟨Fn.fopen.fn, place_fopen⟩ :=
    Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.fopen.fn, place_fopen⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == "fopen")) rfl
  change image.entry "fopen" = some e at found
  cases Option.some.inj (found.symm.trans link)
  exact congrArg (Value.get 64)
    (rel.boundary.at_knows 4 4 fopenEntryRspLive).2

private theorem mallocEntryRegisters {rule} {l : Launch} {c w stack x t}
    (pre : (mallocSpec rule).pre c w x.machine.external)
    (entered : Thread.enterFn image "malloc" w x.machine.external stack = some t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) :
    word c.call.args 7 = reg x.machine .rdi ∧ c.call.rsp = reg x.machine .rsp := by
  have fn : image.func "malloc" = some (Fn.malloc.ir place_malloc) := rfl
  rw [Thread.enterFn_of_func fn] at entered
  cases entered
  obtain ⟨rfl, _⟩ := pre.1.holds
  have rel := running_relation ag run
  obtain ⟨e, found, _⟩ := rel.boundary.rip
  have link : image.entry "malloc" = some ⟨Fn.malloc.fn, place_malloc⟩ := rfl
  change image.entry "malloc" = some e at found
  cases Option.some.inj (found.symm.trans link)
  exact ⟨congrArg (Value.get 64)
      (rel.boundary.at_knows 7 7 mallocEntryRdiLive).2,
    congrArg (Value.get 64)
      (rel.boundary.at_knows 4 4 mallocEntryRspLive).2⟩

/-! ### 6. Launch-uniform budget and unconditional handoff `tokFopenToCut` -/

/-- Launch-uniform decision budget for `build_tokenizer`'s `fopen("/t", "rb")` call,
    covering all three stages (`fopen` shell + `SYS_open`, nested `malloc(1264)`,
    `__fdopen` post-malloc + optional `SYS_close` cleanup) and live timer expiries. -/
noncomputable def fopenCallBudget (l : Launch) : Nat :=
  callsBudget image "malloc" (mallocSpec (FileHeap.rule l.tid)) 0 + 683 +
    10 * armedCount l.initial.external

/-- Play `build_tokenizer`'s `fopen("/t", "rb")` call (`Fopen.timerSpec l.tid`)
    unconditionally to its matching RET over `fopenShellNames` + nested `malloc(1264)`,
    delivering `AllocatorInterior`, `NativeReplies`, `Running`, `ReturnThread`,
    `(Fopen.timerSpec l.tid).post`, and post-RET `PhysicalFacts` + `KernelFacts`
    to the caller's continuation (1-to-1 compatible with `OpenPostProof.openPost`). -/
theorem tokFopenToCut {l ds x outer a args t stop b pages}
    (pre : (Fopen.timerSpec l.tid).pre a args x.machine.external)
    (enter : Thread.enterFn image "fopen" args x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (eqn : atPrefix l ds = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (floor : 0x401100 + 96 ≤ (reg x.machine .rsp).toNat)
    (closed0 : heapCallsClosed l ds)
    (heap0 : HeapAt l ds a.H)
    (envEq : a.E = heapEnv l)
    (tokEq : a.token = true)
    (tokFile : a.tokenizer = l.ports.tokenizer)
    (pages0 : PageAllowance l ds pages)
    (fits : 3 + pages + needPages allocationBytes ≤ 5368709120 / 4096)
    (phys0 : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (kern0 : KernelFacts l x.machine)
    (resume : ∀ {p z acc u out},
      let q := ds ++ p
      AllocatorInterior l instrs ds x outer q z →
      NativeReplies l ds q acc →
      Agrees instrs.lifting z →
      Running z l.tid u →
      ReturnThread image outer out u →
      (Fopen.timerSpec l.tid).post a out acc →
      ∃ v, Thread.ret image outer out = .next v ∧
        ∀ i y,
          (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
          Agrees instrs.lifting y →
          Running y l.tid v →
          OnlyTask y.machine l.tid →
          (Ladder.trace P l.initial (q ++ [.run i])).ending = .exhausted →
          atPrefix l (q ++ [.run i]) = y.machine →
          out.store = y.machine.external →
          Calls.AllocatorReplies.PhysicalFacts l y.machine →
          KernelFacts l y.machine →
          IndexedToCut l .tokenizerBack stop (q ++ [.run i]) y.machine b) :
    IndexedToCut l .tokenizerBack stop ds x.machine (b + fopenCallBudget l) := by
  let armInit := armedCount l.initial.external
  let mBud := callsBudget image "malloc" (mallocSpec (FileHeap.rule l.tid)) 0
  have hCallerRsp : a.caller.rsp = reg x.machine .rsp := by
    have h1 := fopenEntryRsp enter ag run
    have h2 : a.caller.args = args := pre.1.1.symm
    change word a.caller.args 4 = _; rw [h2]; exact h1
  obtain ⟨⟨hArgsEq, hMemEq⟩, hCur, h⟩ := pre
  have hCallerEq : a.caller = ⟨args, x.machine.external⟩ := by
    cases hca : a.caller; simp only [hca] at hArgsEq hMemEq; subst hArgsEq; subst hMemEq; rfl
  obtain ⟨t0, w, raw, n1, hn1, ent0, hw1, hsysAll, req, df⟩ := shellWalk_fopenRequest h.layout outer
  have ent0' : Thread.enterFn image "fopen" args x.machine.external outer = some t0 := by
    simpa only [hArgsEq, hMemEq] using ent0
  cases Option.some.inj (ent0'.symm.trans enter)
  -- Stage 1a: walk `fopen` b0 → b4 (`openSite`), budget `≤ 310 + armInit` + remainder.
  have stage1a := hw1.toCut (stop := stop) (b := b + (mBud + 373 + 9 * armInit))
    (.entryState ex eqn) .start ag run only phys0 kern0
  refine indexedToCutWeaken (stage1a ?_) (by
    have hb := kern0.armedBound
    dsimp only [fopenCallBudget, mBud, armInit]; omega)
  intro q1 y1 k1 exp1 pref1 inside1 log1 noE1 ag1 run1 only1 phys1 kern1
  have hk1 : k1 = y1.machine.external := (running_relation ag1 run1).store
  subst hk1
  have hmemFopen : "fopen" ∈ fopenShellNames := by decide
  -- Execute inline `SYS_open` at `fopen` b4 (`openSite`), budget `2 + armInit` + remainder.
  have openRun := inlineSyscallToCut (stop := stop) (b := b + (mBud + 371 + 8 * armInit))
    (t0 := Fopen.block 4 Fn.fopen.b4 w (OpenEntry.requestMem a.caller) outer)
    hmemFopen Fopen.openSite rfl hsysAll rfl inside1 log1 ag1 run1 only1 phys1 kern1 exp1
    (by rw [req.number]; decide)
    (rawCalls := by
      intro y2 regs2 kPre2 pend2 numEq2 liveEq2 exp2 ph2
      have hBefore2 : kPre2.current = some l.tid := ph2.current.symm.trans pend2.current
      obtain ⟨env⟩ := h.resources
      obtain ⟨readyRoom⟩ := expiredRoom exp2 env
      obtain ⟨room2⟩ := Fopen.kernelPhase readyRoom ph2 hBefore2
      obtain ⟨live2, _⟩ := Fopen.capture req numEq2 liveEq2
      have path : Spec.Llama2c.OpenPathOk y2.machine (callArguments regs2).arg1 :=
        live2.path ▸ OpenEntry.pathOk room2.selected room2.path
      have ok := live2.argsOk
      have num : (callNumber regs2).toNat = 2 := by rw [live2.number]; rfl
      rw [num] at ok ⊢
      exact ⟨argsOk_v5_of_open ok, fun _ => path⟩)
  refine indexedToCutWeaken (openRun ?_) (by
    have hb := kern1.armedBound
    dsimp only [mBud, armInit]; omega)
  intro q2 y2 regs2 kPre2 pref2 inside2 log2 noE2 ag2 pend2 only2 rip2 numEq2 liveEq2 exp2 ph2 phys2 kern2
  have hBefore2 : kPre2.current = some l.tid := ph2.current.symm.trans pend2.current
  obtain ⟨env⟩ := h.resources
  obtain ⟨readyRoom⟩ := expiredRoom exp2 env
  obtain ⟨room2⟩ := Fopen.kernelPhase readyRoom ph2 hBefore2
  have hHeld := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
  obtain ⟨bInit, hStored⟩ := hHeld.eq
  have hInit : Fopen.input a.caller = { a.caller.mem with backing := bInit } := hStored
  have hFs2 : y2.machine.external.fileSystem = a.caller.mem.fileSystem := by
    have same := congrArg KernelData.fileSystem ph2.eq_tasks
    rw [same, (expiredFileFrame exp2).1]
    change (Fopen.input a.caller).fileSystem = a.caller.mem.fileSystem
    rw [hInit]
  have hQuiet0 : Musl.CallsReady (Fopen.input a.caller) := by
    rw [hInit]; exact ⟨h.quiet.quiet, ⟨h.quiet.kvm.files, h.quiet.kvm.vms⟩, h.quiet.noHandler⟩
  have hKernel2 := Musl.CallsReady.phase ph2 (Musl.CallsReady.expiryKeeps.along exp2 hQuiet0)
  obtain ⟨live2, flag2⟩ := Fopen.capture req numEq2 liveEq2
  obtain ⟨readyOpen, relOpen⟩ := h.lookup _ _ hFs2 live2 room2
  have allOpen := OpenLookup.every readyOpen relOpen room2.noKvm
  have someOpen := OpenLookup.someReply readyOpen relOpen room2.noKvm profileCpu
  have convertOpen {val dst} (p : OpenLookup.Reply y2.machine.external a.inode val dst) :
      OpenEntry.Returned y2.machine.external a.token a.checkpoint a.tokenizer val dst :=
    OpenLookup.descriptors p room2.available
  have hNum2 : callNumber regs2 = Files.Open.number := live2.number
  obtain ⟨progress2, replies2⟩ := Fopen.everyOfReplies ag2 pend2 only2
    (fun answers => by
      rw [hNum2]
      rcases allOpen answers profileCpu with fail | ⟨rv, dst, postO, ranO⟩
      · exact .inl fail
      · exact .inr ⟨_, _, convertOpen postO, ranO⟩)
    (by obtain ⟨ans, rv, dst, postO, ranO⟩ := someOpen; exact ⟨ans, rv, dst, convertOpen postO, hNum2 ▸ ranO⟩)
    hKernel2.quiet (hKernel2.noHandler _ _)
  refine ⟨progress2.some, fun answers => ?_⟩
  rcases replies2 answers with rej | ⟨rawVal, kOpen, replyOpen, scopeOpen, yOpen, regsOpen, resOpen⟩
  · exact .inl rej
  · refine .inr ⟨yOpen, resOpen.step, ?_, ?_, ?_⟩
    · exact observed_of_recorded_open (Fopen.openRecord live2 pend2 room2 answers)
    · have hArmK : armedCount kOpen = armedCount y2.machine.external := Fopen.openArmedCount replyOpen
      exact Nat.le_of_eq (resOpen.store.armedCount.trans hArmK)
    · -- Prove `Completed`, `TimerReply`, `ReplyMemory`, `PhysicalFacts`, `KernelFacts` after open reply.
      let openEvent : Fopen.Event := (y2.machine, .reply answers)
      have hCompleted : CallRecord.Completed l.tid 2 (word a.caller.args 7) rawVal openEvent := by
        rcases allOpen answers profileCpu with ⟨err, bad⟩ | ⟨val, dst, outcome, ran⟩
        · rw [← hNum2] at bad
          have rej' := pend2.reply_input (K := instrs.knows) hKernel2.quiet bad
          rw [resOpen.step] at rej'; contradiction
        · have effect := convertOpen outcome
          have mem := Fopen.memory effect
          rw [← hNum2] at ran
          obtain ⟨_, _, regsOut, res'⟩ := pend2.reply_memory_ok ag2 hKernel2.quiet rfl ran
            ⟨mem.1, mem.2.1, mem.2.2.1, CodeKept.of_backing mem.2.2.2.1⟩ mem.2.2.2.2.1
            effect.noRestart Fopen.lookup (by rfl) Fopen.openAddr (hKernel2.noHandler _ _)
          cases Fopen.resumeValue res' resOpen regsOut regsOpen
          have cpu := OpenLookup.cpu readyOpen relOpen room2.noKvm answers {} profileCpu
          rw [← hNum2] at cpu
          have rec_ := Fopen.packetRecord pend2 hKernel2.quiet ran (cpu.trans ran) resOpen.step
            (by rw [live2.number]; exact Fopen.openRecord live2 pend2 room2 answers)
          rw [live2.number, live2.path] at rec_; exact rec_
      have hTimerReply : Fopen.TimerReply a l.tid openEvent rawVal yOpen.machine.external :=
        ⟨hCompleted, ⟨_, exp2, ph2⟩, pend2.current, ⟨kOpen, replyOpen, resOpen.store⟩⟩
      have hReplyMem : Fopen.ReplyMemory a.caller yOpen.machine.external := by
        have after_ := resOpen.store.memory ((Fopen.memory replyOpen).1.trans pend2.current)
        have entered := ph2.memory hBefore2
        exact ⟨after_.1.trans ((Fopen.memory replyOpen).2.2.2.2.2.trans (entered.1.trans exp2.memory.1)),
          after_.2.trans ((Fopen.memory replyOpen).2.2.2.1.trans (entered.2.trans exp2.memory.2.1))⟩
      have hSavedOpen := Fopen.savedOnReply live2 regsOpen
      have hAxOpen : word scopeOpen 0 = rawVal := congrArg (Value.get 64) regsOpen.1
      have hFlagOut := regsOpen.2 22 (by decide) (by decide) (by decide) (by decide)
      have hClearOpen : scopeOpen[22].get 1 = 0 := by rw [hFlagOut, flag2, df]; exact h.clear
      have hAgOpen : Agrees instrs.lifting yOpen := ag2.reply resOpen.step
      have hOnlyOpen : OnlyTask yOpen.machine l.tid :=
        resOpen.onlyTask (Fopen.memory replyOpen).2.1 only2
      have hRetOpen' : OpenEntry.Returned y2.machine.external true a.checkpoint l.ports.tokenizer rawVal kOpen := by
        simpa only [tokEq, tokFile] using replyOpen
      obtain ⟨physOpen, kernOpen⟩ := physicalAndKernel_of_openReply pend2.current hRetOpen' resOpen.store resOpen.running phys2 kern2
      have insideOpen : AllocatorInterior l instrs ds x outer (q2 ++ [.reply answers]) yOpen :=
        inside2.step (notRetOfPending pend2) resOpen.step
      have logOpen : NativeReplies l ds (q2 ++ [.reply answers]) [openEvent] := by
        have hstep := log2.step (.reply answers)
        simpa only [replyAfter, List.nil_append, ReplyHistory, inside2.physical.2] using hstep
      have noEOpen : OrdinaryTravel.NoEntry l ds (q2 ++ [.reply answers]) := by
        have hNotPub2 : ¬ publicAt l q2 :=
          MallocReach.noPublic (by rw [inside2.physical.2, rip2]; exact MallocReach.kernelEntryOrdinary)
        exact noEntryStep (pref1.trans pref2) (noEntryTrans pref1 pref2 noE1 noE2) hNotPub2
      have prefOpen : ds <+: q2 ++ [.reply answers] := (pref1.trans pref2).trans (List.prefix_append _ _)
      have hRunOpen : Running yOpen l.tid (Fopen.block 5 Fn.fopen.b5 scopeOpen yOpen.machine.external outer) :=
        resOpen.running
      have hMemOpen := Fopen.memory replyOpen
      -- Split on whether `SYS_open` returned an error or installed fd 4.
      rcases replyOpen with ⟨err, rawEq, eqK⟩ | ⟨rawEq, descOpen, _, _⟩
      · -- Stage 1b (denied): `b5 → b6 → b15 → b12 → RET`, returning NULL.
        have bad : Musl.ErrorResult rawVal := rawEq ▸ Musl.errorResult_result err
        obtain ⟨norm, footer, _, away⟩ := Fopen.geom h.layout h.errno hSavedOpen hReplyMem
        obtain ⟨oD, nD, uD, hnD, hwD, retD, uDMem, uDLoc, abiD, zeroD, frameD, errnoD, dfD⟩ :=
          shellWalk_denied hSavedOpen norm (hAxOpen ▸ bad) footer h.ret away outer
        have runD := hwD.toCut (stop := stop) (b := b + (1 + armInit))
          insideOpen logOpen hAgOpen hRunOpen hOnlyOpen physOpen kernOpen
        refine indexedToCutWeaken (runD ?_) (by
          have hb := kernOpen.armedBound
          dsimp only [mBud, armInit]; omega)
        intro qD yD kD expD prefD insideD logD noED agD runD' onlyD physD kernD
        have hkD : kD = yD.machine.external := (running_relation agD runD').store
        subst hkD
        obtain ⟨mD, expD', retD'⟩ := CallReturn.returnedAfterExpiries retD uDLoc expD
        have finishD := shellReturnToCut (stop := stop) (b := b) (u0 := uD.withStore yD.machine.external) uDMem uDLoc retD' insideD logD agD runD' onlyD physD kernD
        refine indexedToCutWeaken (finishD ?_) (by
          have hb := kernD.armedBound
          dsimp only [armInit]; omega)
        intro qF zF uF mF prefF expF insideF logF noEF agF runF retF
        obtain ⟨pF, rfl⟩ := interior_prefix insideF
        have hPostD : (Fopen.timerSpec l.tid).post a { oD with store := mF } [openEvent] := by
          refine ⟨abiD, dfD.trans hClearOpen,
            .denied hTimerReply bad hAxOpen hSavedOpen zeroD frameD (hAxOpen ▸ errnoD)
              (timersExpired_trans expD' expF)⟩
        obtain ⟨vF, popF, nextF⟩ := resume insideF logF agF runF retF hPostD
        exact ⟨vF, popF, fun i y1 go1 ag1' run1' only1' ex1' at1' store1' phys1' kern1' _ =>
          nextF i y1 go1 ag1' run1' only1' ex1' at1' store1' phys1' kern1'⟩
      · -- Stage 1c (opened fd 4): `toChild` → `fdopenToMalloc` → Stage 2 (`malloc(1264)`) → Stage 3 (`__fdopen` + tail).
        have hNumVal : rawVal = Fopen.fd a.token := by rw [rawEq]; cases a.token <;> rfl
        have hOpenedK : DescriptorIs kOpen a.kind.fd (.file a.inode) := by
          have idEq : a.kind.fd = (if a.token then 4 else 3) := by
            cases tag : a.token <;> simp [Fopen.Context.kind, tag, FileKind.fd]
          rw [idEq]; exact descOpen
        have hKCur : kOpen.current = some l.tid := hMemOpen.1.trans pend2.current
        have hDescOpen : DescriptorIs yOpen.machine.external a.kind.fd (.file a.inode) :=
          Fopen.phaseDescriptor resOpen.store hKCur hOpenedK
        obtain ⟨norm, _, write6, _⟩ := Fopen.geom h.layout h.errno hSavedOpen hReplyMem
        obtain ⟨inner, uChild, nC, hnC, entChild, hwChild, child, dfChild⟩ :=
          shellWalk_toChild hSavedOpen norm (hAxOpen.trans hNumVal) write6 outer
        have hClearInner : inner.args[22].get 1 = 0 := by rw [dfChild]; exact hClearOpen
        obtain ⟨readyFd, outerFd⟩ := h.allocate l.tid openEvent scopeOpen yOpen.machine.external inner
          (hNumVal ▸ hTimerReply) hSavedOpen hReplyMem hDescOpen child hClearInner
        -- Run `shellWalk_toChild` (≤ 26 + armInit).
        have runChild := hwChild.toCut (stop := stop) (b := b + (mBud + 345 + 7 * armInit))
          insideOpen logOpen hAgOpen hRunOpen hOnlyOpen physOpen kernOpen
        refine indexedToCutWeaken (runChild ?_) (by
          have hb := kernOpen.armedBound
          dsimp only [mBud, armInit]; omega)
        intro qC yC kC expC prefC insideC logC noEC agC runC onlyC physC kernC
        have hkC : kC = yC.machine.external := (running_relation agC runC).store
        subst hkC
        -- Run `shellWalk_fdopenToMalloc` (≤ 64 + armInit), commuting `expC` via `ShellWalk.expireMany`.
        obtain ⟨tFd, wM, uM, nF, hnF, entFd, entM, hwFd, liveM, dfM⟩ :=
          shellWalk_fdopenToMalloc readyFd.entry outer
        cases Option.some.inj (entChild.symm.trans entFd)
        obtain ⟨kM0, expM0, hwFdExp⟩ := hwFd.expireMany expC
        have runFd := hwFdExp.toCut (stop := stop) (b := b + (mBud + 281 + 6 * armInit))
          insideC logC agC runC onlyC physC kernC
        refine indexedToCutWeaken (runFd ?_) (by
          have hb := kernC.armedBound
          dsimp only [mBud, armInit]; omega)
        intro mStart yStart kM1 expM1 prefM insideM0 logM0 noEM0 agStart runStart onlyStart physStart kernStart
        have hkM1 : kM1 = yStart.machine.external := (running_relation agStart runStart).store
        subst hkM1
        have hUMStore : uM.cursor.store = OpenEntry.callMem inner true := by
          obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some entM; rfl
        have expM : TimersExpired (OpenEntry.callMem inner true) yStart.machine.external :=
          hUMStore ▸ timersExpired_trans expM0 expM1
        have entMStart : Thread.enterFn image "malloc" wM yStart.machine.external
            (OpenEntry.calledFrame true :: Fopen.childFrame :: outer) =
            some (uM.withStore yStart.machine.external) := by
          have fnM : image.func "malloc" = some (Fn.malloc.ir place_malloc) := rfl
          rw [Thread.enterFn_of_func fnM] at entM ⊢
          cases entM; rfl
        -- Stage 2: run `tableMallocAt (FileHeap.rule l.tid)` with `tableMallocInteriorSitesFor`.
        let hc : HeapCall := (a.wrap inner).heap wM
        let hc' : HeapCall := { hc with call := ⟨wM, yStart.machine.external⟩ }
        have hPreM : (mallocSpec (FileHeap.rule l.tid)).pre hc' wM yStart.machine.external :=
          ⟨heapPre_of_timers (readyFd.heap wM liveM dfM) expM, FileHeap.heapRule runStart.current⟩
        obtain ⟨hRdiM, hRspM⟩ := mallocEntryRegisters hPreM entMStart agStart runStart
        have hSizeM : (reg yStart.machine .rdi).toNat = allocationBytes := by
          rw [← hRdiM]; change (word wM 7).toNat = allocationBytes; rw [liveM.di]; rfl
        have hRspVal : reg yStart.machine .rsp = reg x.machine .rsp - 96 := by
          rw [← hRspM]
          change word wM 4 = _
          rw [liveM.stack]
          unfold StackWords.slot
          rw [child.sp]
          unfold StackWords.slot
          rw [hCallerRsp]
          change reg x.machine .rsp - BitVec.ofNat 64 (8 * 6) - BitVec.ofNat 64 (8 * 6) = reg x.machine .rsp - 96
          bv_omega
        have hFloorM : 0x401100 ≤ (reg yStart.machine .rsp).toNat := by
          rw [hRspVal]
          have hsub : (reg x.machine .rsp - (96 : BitVec 64)).toNat = (reg x.machine .rsp).toNat - 96 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ (reg x.machine .rsp).toNat; omega))]; rfl
          rw [hsub]; omega
        have hZombiesM : NoExternalZombie yStart.machine.external := by
          obtain ⟨_, _, one, _, _⟩ := kernStart.staged; exact one.zombies
        have hPrefAll : ds <+: mStart := (prefOpen.trans prefC).trans prefM
        have hNoEAll : OrdinaryTravel.NoEntry l ds mStart :=
          noEntryTrans (prefOpen.trans prefC) prefM
            (noEntryTrans prefOpen prefC noEOpen noEC) noEM0
        have hClosedM : heapCallsClosed l mStart := heapCallsClosed_of_noEntry hPrefAll closed0 hNoEAll
        have hInvM : HeapInv (heapEnv l) (atPrefix l mStart).external a.H := by
          rw [insideM0.physical.2, ← envEq]
          exact heapInv_timers expM readyFd.start
        have hHeapM : HeapAt l mStart a.H := heapAt_of_noEntry hPrefAll closed0 hNoEAll heap0 hInvM
        have hPagesM : PageAllowance l mStart pages := pageAllowance_of_noEntry hPrefAll closed0 hNoEAll pages0
        have hRoomM : (reg (atPrefix l mStart) .rsp).toNat + 8 < 2 ^ 64 := by
          rw [insideM0.physical.2, ← hRspM]
          have hlt := hPreM.1.ret.1.1
          change hc'.call.rsp.toNat + 8 ≤ 2 ^ 47 at hlt
          omega
        have reachM : MallocReach.certificate.InteriorPC l mStart yStart
            (OpenEntry.calledFrame true :: Fopen.childFrame :: outer) :=
          MallocReach.interiorPC (FileHeap.rule l.tid) l mStart yStart
            (OpenEntry.calledFrame true :: Fopen.childFrame :: outer) hc' wM _
            hPreM entMStart agStart runStart onlyStart hFloorM kernStart.socketAbsent hZombiesM
        have runMalloc := tableMallocAt (stop := stop) (b := b + (280 + 5 * armInit)) (FileHeap.rule l.tid)
          hPreM entMStart agStart runStart onlyStart hFloorM kernStart.socketAbsent hZombiesM
          insideM0.physical.1 insideM0.physical.2 physStart
          (fun path => tableMallocInteriorSitesFor (FileHeap.rule l.tid)
            hPreM entMStart agStart runStart onlyStart hFloorM kernStart.socketAbsent hZombiesM
            path hRoomM hSizeM hClosedM hHeapM hPagesM (firstHeap_dataBase_le l) fits
            (insideM0.physical.2.symm ▸ kernStart.dataLimit))
        refine indexedToCutWeaken (runMalloc ?_) (by
          have hb := kernStart.armedBound
          dsimp only [mBud, armInit]; omega)
        intro qM zM accM uMRet mid insideM logM agM runM retM postM'
        have postM : (mallocSpec (FileHeap.rule l.tid)).post hc mid accM :=
          mallocPost_of_timers expM postM'
        obtain ⟨oFd, execFd, outcomeFd⟩ := Fdopen.afterMallocTimer readyFd liveM postM
        obtain ⟨_, H', hpM', _, _⟩ := postM'
        obtain ⟨_, _, hpM, _⟩ := postM
        have hTagM := hpM.returns.1
        have hPcM : hc.call.ret = OpenEntry.calledPC true := Fdopen.mallocPC readyFd.entry liveM
        have popM : Thread.ret image (OpenEntry.calledFrame true :: Fopen.childFrame :: outer) mid =
            .next (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store (Fopen.childFrame :: outer)) := by
          unfold OpenEntry.calledFrame
          rw [Thread.ret_call_of_accepts (guard := some ⟨64, OpenEntry.calledPC true⟩) (by rw [hTagM, hPcM]; decide), Thread.enter_of_func (OpenEntry.lookup true)]
          rfl
        refine ⟨_, popM, fun iM yAfterM goM agAfterM runAfterM onlyAfterM physAfterM => ?_⟩
        -- Lift `AllocatorInterior` + `NativeReplies` + `KernelFacts` past `malloc`'s RET.
        have insideMOuter : AllocatorInterior l instrs ds x outer qM zM :=
          liftMallocInterior reachM insideM0 insideM
        have notRetM : ¬ AllocatorRetDecision l outer zM (.run iM) :=
          notRetOfStackGt runM (by obtain ⟨_, _, _, hst, _⟩ := retM; rw [hst]; simp; omega)
        have insideAfterM : AllocatorInterior l instrs ds x outer (qM ++ [.run iM]) yAfterM :=
          insideMOuter.step notRetM goM
        have logAfterM : NativeReplies l ds (qM ++ [.run iM]) (openEvent :: accM) := by
          have hApp := nativeReplies_append logM0 logM
          have hSt := hApp.step (.run iM)
          simpa only [replyAfter, List.cons_append, List.nil_append] using hSt
        have hMidStoreEq : yAfterM.machine.external = mid.store :=
          (running_relation agAfterM runAfterM).store.symm.trans (LinuxUserProofs.VM.ret_store popM)
        have kernAfterM : KernelFacts l yAfterM.machine :=
          kernelAfterHeap kernStart runStart.current hPreM.1.inv.1 envEq rfl hMidStoreEq hpM'
        -- Stage 3a: `__fdopen` b3 → `fopen` b11 (≤ 264 + armInit).
        have pushOpen := KeptBytes.store yOpen.machine.external (word scopeOpen 4 - 8) Fopen.normPC
        have physFd0 := Fopen.fdopenTimerFrame outerFd readyFd ⟨oFd, outcomeFd, .refl _, rfl⟩
        have popFd : Thread.ret image (Fopen.childFrame :: outer) oFd =
            .next (Fopen.block 11 Fn.fopen.b11 oFd.values oFd.store outer) :=
          child.resume physFd0.2.2.2.1 (pushOpen.writable write6) outer
        obtain ⟨n3a, hn3a, hw3a⟩ := shellWalk_fdopenAfterMalloc execFd outer popFd
        have run3a := hw3a.toCut (stop := stop) (b := b + (16 + 4 * armInit))
          insideAfterM logAfterM agAfterM runAfterM onlyAfterM physAfterM kernAfterM
        refine indexedToCutWeaken (run3a ?_) (by
          have hb := kernAfterM.armedBound
          dsimp only [armInit]; omega)
        intro q5 y5 k5 exp5 pref5 inside5 log5 noE5 ag5 run5 only5 phys5 kern5
        have hk5 : k5 = y5.machine.external := (running_relation ag5 run5).store
        subst hk5
        let mid5 : Fdopen.Out := { oFd with store := y5.machine.external }
        have postFd5 : (Fdopen.timerSpec l.tid).post (a.wrap inner) mid5 accM :=
          ⟨oFd, outcomeFd, exp5, rfl⟩
        obtain ⟨footer5, kernel5, desc5, abi5, flag5⟩ := Fopen.fdopenTimerFrame outerFd readyFd postFd5
        by_cases hZero : word mid5.values 0 = 0
        · -- Stage 3b-failed: `fopen` b11 → b17 (`closeSite`) → b18 → b12 → RET (NULL).
          obtain ⟨r5, bp5⟩ := child.regs abi5
          obtain ⟨wC, stepsC, cleanC, dfC⟩ := Fopen.closeRequest r5 bp5 hZero []
          obtain ⟨nCR, hnCR, hwCR⟩ := shellWalk_closeRequest stepsC outer
          have runCR := hwCR.toCut (stop := stop) (b := b + (11 + 3 * armInit))
            inside5 log5 ag5 run5 only5 phys5 kern5
          refine indexedToCutWeaken (runCR ?_) (by
            have hb := kern5.armedBound
            dsimp only [armInit]; omega)
          intro qCR yCR kCR expCR prefCR insideCR logCR noECR agCR runCR' onlyCR physCR kernCR
          have hkCR : kCR = yCR.machine.external := (running_relation agCR runCR').store
          subst hkCR
          -- Execute inline `SYS_close` at `fopen` b17 (`closeSite`).
          have closeRun := inlineSyscallToCut (stop := stop) (b := b + (9 + 2 * armInit))
            (t0 := Fopen.block 17 Fn.fopen.b17 wC mid5.store outer)
            hmemFopen Fopen.closeSite rfl (fun k => Fopen.closeStep wC k outer) rfl
            insideCR logCR agCR runCR' onlyCR physCR kernCR expCR
            (by rw [cleanC.number]; decide)
            (rawCalls := by
              intro _ regsCL _ _ numEqCL liveEqCL _ _
              have hCaptCL := cleanC.captured numEqCL liveEqCL
              have ok : Spec.Llama2c.ttyArgsOk (callNumber regsCL).toNat (callArguments regsCL) = true := by
                rw [hCaptCL.number]
                change Spec.Llama2c.fdIn (callArguments regsCL).arg1 [3, 4] = true
                rw [hCaptCL.arg, tokEq]; decide
              have num : (callNumber regsCL).toNat = 3 := by rw [hCaptCL.number]; rfl
              rw [num] at ok ⊢
              exact CallArgsOk.of_argsOk (argsOk_v5_of_close ok) (by decide))
          refine indexedToCutWeaken (closeRun ?_) (by
            have hb := kernCR.armedBound
            dsimp only [armInit]; omega)
          intro qCL yCL regsCL kPreCL prefCL insideCL logCL noECL agCL pendCL onlyCL ripCL numEqCL liveEqCL expCL phCL physCL kernCL
          have hCurCL : kPreCL.current = some l.tid := phCL.current.symm.trans pendCL.current
          have hPreCL := Musl.CallsReady.phase phCL (Musl.CallsReady.expiryKeeps.along expCL kernel5)
          have hCaptCL := cleanC.captured numEqCL liveEqCL
          obtain ⟨tab5, ent5, file5, sel5, slot5, found5, targ5⟩ := desc5
          have hDescPreCL : DescriptorIs kPreCL (Fopen.fd a.token).toNat (.file a.inode) :=
            a.fdEq ▸ ⟨tab5, ent5, file5, (expiredSelection expCL).1.trans sel5, slot5,
              expiredRegular expCL found5 targ5, targ5⟩
          have hDescCL : DescriptorIs yCL.machine.external (Fopen.fd a.token).toNat (.file a.inode) :=
            Fopen.phaseDescriptor phCL hCurCL hDescPreCL
          have hMemCL := phCL.memory hCurCL
          have hFrameCL := footer5.ofMemory (hMemCL.1.trans expCL.memory.1) (hMemCL.2.trans expCL.memory.2.1)
          obtain ⟨everyCL, repliesCL⟩ := Fopen.cleanupEveryCount hCaptCL agCL pendCL onlyCL hDescCL
            hPreCL.kvm hPreCL.quiet (hPreCL.noHandler _ _) hFrameCL h.ret
          refine ⟨everyCL.some, fun answers => ?_⟩
          rcases repliesCL answers with rej | ⟨dstCL, scopeCL, yAfterCL, outCL, resCL, erasedCL, armCL, retDFCL, oCL, execCL, abiCL, nullCL, storeCL⟩
          · exact .inl rej
          · refine .inr ⟨yAfterCL, resCL.step, ?_, armCL, ?_⟩
            · exact observed_of_recorded_close (Fopen.closeRecord hCaptCL pendCL answers)
            · have hAgCL : Agrees instrs.lifting yAfterCL := agCL.reply resCL.step
              have hOnlyCL : OnlyTask yAfterCL.machine l.tid :=
                resCL.onlyTask (outCL.kept hPreCL.kvm).2.1 onlyCL
              have hArg4 : (callArguments regsCL).arg1 = Fopen.fd true := tokEq ▸ hCaptCL.arg
              have hLive4 : DescriptorIs yCL.machine.external 4 (.file l.ports.tokenizer) := by
                have hInode : a.inode = l.ports.tokenizer := by simp [Fopen.Context.inode, tokEq, tokFile]
                have hFd4 : (Fopen.fd a.token).toNat = 4 := by simp [tokEq, Fopen.fd]
                simpa only [hFd4, hInode] using hDescCL
              obtain ⟨physAfterCL, kernAfterCL⟩ :=
                physicalAndKernel_of_closeReply pendCL.current hArg4 hLive4 outCL resCL.store resCL.running physCL kernCL
              have insideAfterCL : AllocatorInterior l instrs ds x outer (qCL ++ [.reply answers]) yAfterCL :=
                insideCL.step (notRetOfPending pendCL) resCL.step
              let closeEvent : Fopen.Event := (yCL.machine, .reply answers)
              have logAfterCL : NativeReplies l ds (qCL ++ [.reply answers]) (openEvent :: accM ++ [closeEvent]) := by
                have hSt := logCL.step (.reply answers)
                simpa only [replyAfter, ReplyHistory, insideCL.physical.2, List.cons_append] using hSt
              have hEntry18 : Thread.enter image "fopen" 18 scopeCL yAfterCL.machine.external [] =
                  some (Fopen.block 18 Fn.fopen.b18 scopeCL yAfterCL.machine.external []) := by
                rw [Thread.enter_of_func Fopen.lookup]; rfl
              have hClearCL : oCL.values[22].get 1 = 0 := by
                rw [Direction.within (by decide) hEntry18 execCL, retDFCL,
                  liveEqCL 22 (by decide) (by decide), dfC]
                exact flag5
              obtain ⟨nCL, hnCL, uCL, hwCL, retCL, uCLMem, uCLLoc⟩ := shellWalk_closeReturn execCL outer
              have runCL := hwCL.toCut (stop := stop) (b := b + (1 + armInit))
                insideAfterCL logAfterCL hAgCL resCL.running hOnlyCL physAfterCL kernAfterCL
              refine indexedToCutWeaken (runCL ?_) (by
                have hb := kernAfterCL.armedBound
                dsimp only [armInit]; omega)
              intro qCL2 yCL2 kCL2 expCL2 prefCL2 insideCL2 logCL2 noECL2 agCL2 runCL2 onlyCL2 physCL2 kernCL2
              have hkCL2 : kCL2 = yCL2.machine.external := (running_relation agCL2 runCL2).store
              subst hkCL2
              obtain ⟨mCL, expCL', retCL'⟩ := CallReturn.returnedAfterExpiries retCL uCLLoc expCL2
              have finishCL := shellReturnToCut (stop := stop) (b := b) (u0 := uCL.withStore yCL2.machine.external) uCLMem uCLLoc retCL' insideCL2 logCL2 agCL2 runCL2 onlyCL2 physCL2 kernCL2
              refine indexedToCutWeaken (finishCL ?_) (by
                have hb := kernCL2.armedBound
                dsimp only [armInit]; omega)
              intro qF zF uF mF prefF expF insideF logF noEF agF runF retF
              obtain ⟨pF, rfl⟩ := interior_prefix insideF
              have hClosed : Fopen.TimerClosed l.tid a.token closeEvent mid5.store yAfterCL.machine.external :=
                ⟨Fopen.closeCompleted hCaptCL pendCL hPreCL.quiet hPreCL.kvm outCL resCL,
                 ⟨kPreCL, expCL, phCL⟩,
                 ⟨callArguments regsCL, dstCL, hCaptCL.arg, outCL, resCL.store⟩,
                 erasedCL⟩
              have hPostF : (Fopen.timerSpec l.tid).post a { oCL with store := mF } (openEvent :: accM ++ [closeEvent]) :=
                ⟨abiCL, hClearCL, .failed (hNumVal ▸ hTimerReply) hSavedOpen child postFd5 hZero hClosed nullCL
                  (storeCL ▸ timersExpired_trans expCL' expF)⟩
              obtain ⟨vF, popF, nextF⟩ := resume insideF logF agF runF retF hPostF
              exact ⟨vF, popF, fun i y1 go1 ag1' run1' only1' ex1' at1' store1' phys1' kern1' _ =>
                nextF i y1 go1 ag1' run1' only1' ex1' at1' store1' phys1' kern1'⟩
        · -- Stage 3b-opened: `fopen` b11 → b12 → RET (non-NULL FILE*).
          obtain ⟨oO, execO, abiO, resO, storeO⟩ := Fopen.fileReturn (child.regs abi5).1 footer5 h.ret hZero
          have hEntry11 : Thread.enter image "fopen" 11 mid5.values mid5.store [] =
              some (Fopen.block 11 Fn.fopen.b11 mid5.values mid5.store []) := by
            rw [Thread.enter_of_func Fopen.lookup]; rfl
          have hClearO : oO.values[22].get 1 = 0 := by
            rw [Direction.within (by decide) hEntry11 execO]; exact flag5
          obtain ⟨nO, hnO, uO, hwO, retO, uOMem, uOLoc⟩ := shellWalk_fileReturn execO outer
          have runO := hwO.toCut (stop := stop) (b := b + (1 + armInit))
            inside5 log5 ag5 run5 only5 phys5 kern5
          refine indexedToCutWeaken (runO ?_) (by
            have hb := kern5.armedBound
            dsimp only [armInit]; omega)
          intro qO yO kO expO prefO insideO logO noEO agO runO' onlyO physO kernO
          have hkO : kO = yO.machine.external := (running_relation agO runO').store
          subst hkO
          obtain ⟨mO, expO', retO'⟩ := CallReturn.returnedAfterExpiries retO uOLoc expO
          have finishO := shellReturnToCut (stop := stop) (b := b) (u0 := uO.withStore yO.machine.external) uOMem uOLoc retO' insideO logO agO runO' onlyO physO kernO
          refine indexedToCutWeaken (finishO ?_) (by
            have hb := kernO.armedBound
            dsimp only [armInit]; omega)
          intro qF zF uF mF prefF expF insideF logF noEF agF runF retF
          obtain ⟨pF, rfl⟩ := interior_prefix insideF
          have hPostO : (Fopen.timerSpec l.tid).post a { oO with store := mF } (openEvent :: accM) :=
            ⟨abiO, hClearO, .opened (hNumVal ▸ hTimerReply) hSavedOpen child postFd5 hZero resO
              (storeO ▸ timersExpired_trans expO' expF)⟩
          obtain ⟨vF, popF, nextF⟩ := resume insideF logF agF runF retF hPostO
          exact ⟨vF, popF, fun i y1 go1 ag1' run1' only1' ex1' at1' store1' phys1' kern1' _ =>
            nextF i y1 go1 ag1' run1' only1' ex1' at1' store1' phys1' kern1'⟩

end ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen
