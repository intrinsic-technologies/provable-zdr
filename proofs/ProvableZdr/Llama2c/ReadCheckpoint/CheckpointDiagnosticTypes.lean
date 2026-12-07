import ProvableZdr.Llama2c.ReadCheckpoint.Blocks
import ProvableZdr.Llama2c.ReadCheckpoint.ReopenDescriptor
import ProvableZdr.Llama2c.RunState.Machine.MessageRaw
import ProvableZdr.Llama2c.RunState.Machine.MessageTerminal
import ProvableZdr.Llama2c.Main.Exit.Status
import ProvableZdr.Llama2c.Main.Exit.BlockList
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.Musl.Stdio.ExitFileWindows
import ProvableZdr.Llama2c.Free.Timers

/-! Shared consumer types, terminal-game-to-`FramedToCut` bridge, unified
    `exit(1)` `TerminalGame` handoff (empty or singleton checkpoint FILE list),
    and checked `read_checkpoint` diagnostic block sites (`b24..b30`). -/

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open Musl.Stdio Llama2c.Calls Mallocng Llama2c.Main.Exit Llama2c.Main.Exit.Trace
open ProvableZdr.Llama2c.RunState.Machine Exit.History
open LinuxUserProofs.Musl.ExitProof (exitAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-! ## 1. Consumer entry types for `read_checkpoint` diagnostic blocks -/

/-- Stack and TLS facts at entry to any of the four
    diagnostic exit blocks (`b24`, `b25`, `b27`, `b29`) of `read_checkpoint`. -/
structure DiagnosticCommon (v : Regs) (k : KernelData) : Prop where
  window : ∃ above, Llama2c.Calls.Window k (word v 4 - 8) 2208 above ∧ 8 ≤ above
  push : Writable Img.code k (word v 4 - 8) 8
  floor : 0x419000 ≤ (word v 4 - 8).toNat - 2208
  fs : word v 53 = 0x418078
  tls : Readable k 0x418078 8 ∧ memLoad k 0x418078 64 = 0x418078

/-- Extra physical facts for a message-printing diagnostic (`b25`, `b27`, `b29`)
    that writes to `stderr` (fd 2, sink pipe) before calling `exit(1)` with
    `files = []`. -/
structure DiagnosticMessage (l : Launch) (v : Regs) (s : KernelState) (msgLen : Nat) : Prop where
  table : Llama2c.Main.Exit.ExitFileTable [] s.external
  stderrPtr : Readable s.external 0x416fc0 8 ∧ memLoad s.external 0x416fc0 64 = Musl.Stdio.stderr
  errnoWrite : Writable Img.code s.external 0x4180ac 4
  df : v[22].get 1 = 0
  top : (word v 4 - 8).toNat ≤ LinuxUser.AddressSpace.userAddressLimit
  sinkBudget : (Spec.Llama2c.pipeBytes s l.ports.sink).length + msgLen ≤ Spec.Llama2c.outMax

/-- Exact per-block physical entry facts for the four diagnostic exit blocks of
    `read_checkpoint` (`b24`, `b25`, `b27`, `b29`). -/
inductive DiagnosticEntry (l : Launch) : Nat → Body KernelData → Regs → KernelState → Prop where
  | b24 {v s} (fp : BitVec 64)
      (common : DiagnosticCommon v s.external)
      (table : Llama2c.Main.Exit.ExitFileTable [⟨fp, .checkpoint⟩] s.external)
      (separate : ∀ z ∈ [(0x417328, 4), (Crt.Dtor.completed, 1),
          ((word v 4 - 8) - BitVec.ofNat 64 1024, 1032)],
        NumDisjoint z (fp, Musl.Stdio.fileBytes)) :
      DiagnosticEntry l 24 (Img.Fn.read_checkpoint.b24 Img.place_read_checkpoint) v s
  | b25 {v s}
      (common : DiagnosticCommon v s.external)
      (msg : DiagnosticMessage l v s 22)
      (align : (word v 4 - 8).toNat % 16 = 8)
      (rodata : RodataAtLaunch s.external)
      (pathAbove : (word v 4 - 8).toNat + 8 ≤ (word v 5).toNat)
      (pathRead : Readable s.external (word v 5) 8)
      (pathBytes : PathBytes (LinuxUserProofs.Memory.space s.external) s.external.backing (word v 5) false) :
      DiagnosticEntry l 25 (Img.Fn.read_checkpoint.b25 Img.place_read_checkpoint) v s
  | b27 {v s}
      (common : DiagnosticCommon v s.external)
      (msg : DiagnosticMessage l v s 13)
      (literal : Readable s.external 0x41304a 13) :
      DiagnosticEntry l 27 (Img.Fn.read_checkpoint.b27 Img.place_read_checkpoint) v s
  | b29 {v s}
      (common : DiagnosticCommon v s.external)
      (msg : DiagnosticMessage l v s 13)
      (literal : Readable s.external 0x41303c 13) :
      DiagnosticEntry l 29 (Img.Fn.read_checkpoint.b29 Img.place_read_checkpoint) v s

/-! ## 2. Kernel / `TravelReady` / `HeapSys` / `ReturnTimers` helpers -/

theorem travelReadyOfKernel {l : Launch} {s : KernelState}
    (safe : Safe l.initial s l.tid l.ports) (only : OnlyTask s l.tid) (kf : KernelFacts l s) :
    TravelReady l s :=
  ⟨safe, Llama2c.Main.Exit.kernelReady kf, only, kf.taskProcess, kf.socketAbsent, kf.filesApart⟩

theorem heapSysOfKernel {l : Launch} {s : KernelState} (kf : KernelFacts l s) :
    HeapSys s.external :=
  ⟨⟨kf.quiet.current, kf.noKvm, kf.noHandler⟩, kf.space,
   ⟨kf.allocatedFiles, kf.allocatedMappings⟩, kf.filesApart, kf.process⟩

theorem returnTimersOfKernel {l : Launch} {s : KernelState} (kf : KernelFacts l s) :
    ProvableZdr.Llama2c.Free.ReturnTimers s.external l.tid :=
  ProvableZdr.Llama2c.Free.ReturnTimers.ofState kf.timers

theorem stdoutPending_of_drained {s : KernelState} (h : ExitFile.drained s.external Musl.Stdio.stdout) :
    stdoutPending s = 0 := by
  unfold stdoutPending filePending
  change (field s.external Musl.Stdio.stdout 40 64).toNat - (field s.external Musl.Stdio.stdout 56 64).toNat = 0
  rw [h]
  exact Nat.sub_self _

/-! ## 3. Preservation of `ExitFileTable`, `ExitReads`, and `FileRep` across high stores and timers -/

theorem fileRepAfterTimers {m k : KernelData} {p : Ptr} {kind : Musl.Stdio.FileKind}
    (rep : FileRep m p kind) (hist : TimersExpired m k) : FileRep k p kind := by
  have sp : Memory.space k = Memory.space m := congrArg (·.getD {}) hist.memory.1
  have eq (off bits : Nat) (_ : off + bits / 8 ≤ Musl.Stdio.fileBytes) : field k p off bits = field m p off bits :=
    Musl.memLoad_of_memory hist.memory.1 hist.memory.2.1 _ _
  exact rep.ofFields sp eq

theorem linkedAfterTimers {m k : KernelData} {prev head : Ptr} {files : List OpenFileSlot}
    (lk : Linked m prev head files) (hist : TimersExpired m k) : Linked k prev head files := by
  induction files generalizing prev head with
  | nil => exact lk
  | cons f rest ih =>
    obtain ⟨hd, previous, tail⟩ := lk
    have fields (off : Nat) : field k f.ptr off 64 = field m f.ptr off 64 :=
      Musl.memLoad_of_memory hist.memory.1 hist.memory.2.1 _ _
    exact ⟨hd, (fields 104).trans previous, by rw [fields 112]; exact ih tail⟩

theorem exitFileTableAfterTimers {m k : KernelData} {files : List OpenFileSlot}
    (tab : ExitFileTable files m) (hist : TimersExpired m k) : ExitFileTable files k := by
  have sp : Memory.space k = Memory.space m := congrArg (·.getD {}) hist.memory.1
  have load := Musl.memLoad_of_memory hist.memory.1 hist.memory.2.1
  refine ⟨tab.list, Musl.Stdio.Exit.readableOfSpace sp tab.head,
    Musl.Stdio.Exit.writableOfSpace sp tab.headWritable,
    (load _ _).symm ▸ linkedAfterTimers tab.links hist,
    fun r hr => ⟨Musl.Stdio.Exit.readableOfSpace sp (tab.refs r hr).1, (load _ _).trans (tab.refs r hr).2⟩,
    ⟨Musl.Stdio.Exit.readableOfSpace sp tab.flag.1, (load _ _).trans tab.flag.2⟩,
    fileRepAfterTimers tab.stderr hist,
    fun p hp => let ⟨kind, rep⟩ := tab.objects p hp; ⟨kind, fileRepAfterTimers rep hist⟩,
    fun p hp => ?_⟩
  obtain ⟨acc, dr, co⟩ := tab.windows p hp
  exact ⟨WriteRequest.fileAccessOfSpace acc sp,
    (load _ _).trans (dr.trans (load _ _).symm),
    (load _ _).trans (co.trans (load _ _).symm)⟩

theorem exitReadsAfterTimers {m k : KernelData} (reads : ExitReads m) (hist : TimersExpired m k) :
    ExitReads k := by
  have sp : Memory.space k = Memory.space m := congrArg (·.getD {}) hist.memory.1
  have load := Musl.memLoad_of_memory hist.memory.1 hist.memory.2.1
  exact ⟨⟨Musl.Stdio.Exit.readableOfSpace sp reads.fini.1, (load _ _).trans reads.fini.2⟩,
    ⟨Musl.Stdio.Exit.readableOfSpace sp reads.weak.1, (load _ _).trans reads.weak.2⟩,
    ⟨Musl.Stdio.Exit.readableOfSpace sp reads.lock.1, (load _ _).trans reads.lock.2⟩,
    Musl.Stdio.Exit.readableOfSpace sp reads.tid,
    Musl.Stdio.Exit.readableOfSpace sp reads.flag⟩

theorem loadAfterHighStore {m : KernelData} {dst a : Ptr} {bits abits : Nat} {val : BitVec bits}
    (inj : AllInjective m) (alo : a.toNat + abits / 8 ≤ 0x419000)
    (dlo : 0x419000 ≤ dst.toNat) (dhi : dst.toNat + bits / 8 ≤ Memory.userLimit) :
    memLoad (memStore m dst val) a abits = memLoad m a abits := by
  apply (KeptBytes.store m dst val).load_disj inj (Nat.le_trans alo (by decide))
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨dhi, .inl (Nat.le_trans alo dlo)⟩

theorem exitReadsAfterHighStore {m : KernelData} {dst : Ptr} {bits : Nat} {val : BitVec bits}
    (reads : ExitReads m) (inj : AllInjective m)
    (dlo : 0x419000 ≤ dst.toNat) (dhi : dst.toNat + bits / 8 ≤ Memory.userLimit) :
    ExitReads (memStore m dst val) := by
  have fr := KeptBytes.store m dst val
  exact ⟨⟨fr.readable reads.fini.1, (loadAfterHighStore inj (by decide) dlo dhi).trans reads.fini.2⟩,
    ⟨fr.readable reads.weak.1, (loadAfterHighStore inj (by decide) dlo dhi).trans reads.weak.2⟩,
    ⟨fr.readable reads.lock.1, (loadAfterHighStore inj (by decide) dlo dhi).trans reads.lock.2⟩,
    fr.readable reads.tid, fr.readable reads.flag⟩

theorem linkedAfterHighStore {m : KernelData} {prev head dst : Ptr} {bits : Nat} {val : BitVec bits}
    {files : List OpenFileSlot} (lk : Linked m prev head files) (inj : AllInjective m)
    (dhi : dst.toNat + bits / 8 ≤ Memory.userLimit)
    (lows : ∀ f ∈ files, f.ptr.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit ∧
      NumDisjoint (dst, bits / 8) (f.ptr, Musl.Stdio.fileBytes)) :
    Linked (memStore m dst val) prev head files := by
  have fr := KeptBytes.store m dst val
  induction files generalizing prev head with
  | nil => exact lk
  | cons f rest ih =>
    obtain ⟨hd, previous, tail⟩ := lk
    have hf := lows f List.mem_cons_self
    have fieldEq (off : Nat) (hbound : off + 8 ≤ Musl.Stdio.fileBytes) :
        field (memStore m dst val) f.ptr off 64 = field m f.ptr off 64 := by
      have addr := toNat_add_ofNat hf.1 (show off < Musl.Stdio.fileBytes by omega)
      apply fr.load_disj inj (by change (f.ptr + BitVec.ofNat 64 off).toNat + 8 ≤ _; rw [addr]; omega)
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      refine ⟨dhi, ?_⟩
      have offFile := hf.2
      change dst.toNat + bits / 8 ≤ f.ptr.toNat ∨ f.ptr.toNat + Musl.Stdio.fileBytes ≤ dst.toNat at offFile
      rcases offFile with h1 | h2
      · right; change dst.toNat + bits / 8 ≤ (f.ptr + BitVec.ofNat 64 off).toNat; rw [addr]; omega
      · left; change (f.ptr + BitVec.ofNat 64 off).toNat + 8 ≤ dst.toNat; rw [addr]; omega
    exact ⟨hd, (fieldEq 104 (by decide)).trans previous, by
      rw [fieldEq 112 (by decide)]
      exact ih tail (fun g hg => lows g (List.mem_cons_of_mem f hg))⟩

theorem exitFileTableAfterHighStore {m : KernelData} {files : List OpenFileSlot}
    {dst : Ptr} {bits : Nat} {val : BitVec bits}
    (tab : ExitFileTable files m) (inj : AllInjective m)
    (dlo : 0x419000 ≤ dst.toNat) (dhi : dst.toNat + bits / 8 ≤ Memory.userLimit)
    (away : ∀ f ∈ files, NumDisjoint (dst, bits / 8) (f.ptr, Musl.Stdio.fileBytes)) :
    ExitFileTable files (memStore m dst val) := by
  have fr := KeptBytes.store m dst val
  have apartRep : ∀ p, Musl.Stdio.Exit.Represented files p →
      Apart m p Musl.Stdio.fileBytes dst (bits / 8) := by
    intro p hp
    rcases hp with rfl | rfl | rfl | ⟨f, hf, rfl⟩
    · exact inj.apart (by decide) dhi (.inl (Nat.le_trans (by decide) dlo))
    · exact inj.apart (by decide) dhi (.inl (Nat.le_trans (by decide) dlo))
    · exact inj.apart (by decide) dhi (.inl (Nat.le_trans (by decide) dlo))
    · obtain ⟨_, rep⟩ := tab.objects f.ptr (.inr (.inr (.inr ⟨f, hf, rfl⟩)))
      exact inj.apart rep.readable.1 dhi (away f hf).symm
  have headEq : memLoad (memStore m dst val) ListAdd.head 64 = memLoad m ListAdd.head 64 :=
    loadAfterHighStore inj (by decide) dlo dhi
  have refLo : ∀ r ∈ Musl.Stdio.Exit.refs, r.1.toNat + 8 ≤ 0x419000 := by decide +kernel
  refine ⟨tab.list, fr.readable tab.head, fr.writable tab.headWritable, ?_,
    fun r hr => ⟨fr.readable (tab.refs r hr).1, (loadAfterHighStore inj (refLo r hr) dlo dhi).trans (tab.refs r hr).2⟩,
    ⟨fr.readable tab.flag.1, (loadAfterHighStore inj (by decide) dlo dhi).trans tab.flag.2⟩,
    representedAfter tab.stderr fr (fun r hr => List.mem_singleton.mp hr ▸ apartRep _ (.inr (.inr (.inl rfl)))),
    fun p hp => let ⟨kind, rep⟩ := tab.objects p hp;
      ⟨kind, representedAfter rep fr (fun r hr => List.mem_singleton.mp hr ▸ apartRep p hp)⟩,
    fun p hp => ?_⟩
  · rw [headEq]
    exact linkedAfterHighStore tab.links inj dhi (fun f hf =>
      ⟨(tab.objects f.ptr (.inr (.inr (.inr ⟨f, hf, rfl⟩)))).choose_spec.readable.1, away f hf⟩)
  · obtain ⟨acc, dr, co⟩ := tab.windows p hp
    have fEq (off : Nat) (hbound : off + 8 ≤ Musl.Stdio.fileBytes) :
        field (memStore m dst val) p off 64 = field m p off 64 := by
      apply fr.load (acc.readAt off 8 hbound (by decide)).1
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact (acc.apartFrame (apartRep p hp).symm off 8 hbound (by decide)).symm
    exact ⟨WriteRequest.fileAccessOfSpace acc fr.space,
      (fEq 40 (by decide)).trans (dr.trans (fEq 56 (by decide)).symm),
      (fEq 8 (by decide)).trans (co.trans (fEq 16 (by decide)).symm)⟩

/-! ## 4. Bridge from `TerminalGame` to `FramedToCut` and `ExpiryContinuation` -/

theorem toCutOfFalse {l : Launch} {stop : KernelState → Prop} {s : KernelState} {b : Nat}
    (h : ToCut l (fun _ => False) s b) : ToCut l stop s b := by
  obtain ⟨seg, n, le, live⟩ := h
  exact ⟨⟨seg.cost, seg.live, seg.enter, fun h => (seg.unfold h).imp_left False.elim,
    fun h _ => seg.facts h id⟩, n, le, live⟩

private theorem terminalTurn' {l s n} (game : ToCut l (fun _ => False) s n) :
    Safe l.initial s l.tid l.ports ∧ Advance s ∧
      ∀ d, NoOutsidePipeActions d → Step l.initial l.tid l.ports (ToCut l (fun _ => False)) s n d := by
  let g := segmentOfToCut (l := l) (stop := fun _ => False) (start := (· = s)) n (fun _ eq => eq ▸ game)
  exact (g.unfold game).resolve_left id

private theorem terminalNext' {l s n t d} (game : ToCut l (fun _ => False) s n)
    (go : Engine.step P s d = .next t []) :
    Observed l s d ∧ ∃ j, ToCut l (fun _ => False) t j ∧ j + Ladder.productive [d] ≤ n := by
  have step := (terminalTurn' game).2.2 d (noOutsidePipeActions_of_ne fun _ hid => by
    subst hid; exact engine_externalPipeEnd_ne_next go)
  simp only [Step, go, Ladder.exitStatus?, List.findSome?_nil, Option.isSome_none, Bool.false_eq_true, ite_false] at step
  exact ⟨⟨step.1, step.2.1⟩, step.2.2.2⟩

private def terminalExpiryInv {l I} (frame : TerminalResources l I) (stop : KernelState → Prop) :
    ExpiryInvariant l stop where
  live s n := (∃ x, x.machine = s ∧ I x) ∧ ToCut l (fun _ => False) s n
  facts := fun ⟨_,game⟩ _ => game.facts id
  turn := by
    rintro s n ⟨⟨x, rfl, h⟩, game⟩
    obtain ⟨safe, productive, moves⟩ := terminalTurn' game
    refine .inr ⟨safe, productive, fun d _ passive => ?_⟩
    by_cases ext : RejectExternal d = true
    · simpa only [ext, ite_true] using frame.reject h ext
    rw [ite_eq_right ext]
    have move := moves d passive
    cases go : Engine.step P x.machine d with
    | reject => simp [Step, go]
    | gap | brokenInvariant => simp [Step, go] at move
    | next t es =>
      simp only [Step, go] at move ⊢
      refine ⟨move.1, move.2.1, ?_⟩
      cases ended : (Ladder.exitStatus? es).isSome with
      | true => simpa only [ended, ite_true] using move.2.2
      | false =>
        simp only [ended, Bool.false_eq_true, ite_false] at move ⊢
        obtain ⟨events, j, tail, rank⟩ := move.2.2
        obtain ⟨y, step, next⟩ := frame.advance h go ended
        have eq := (step_next step).1.symm.trans go
        exact ⟨events, j, ⟨⟨y, (by injection eq), next⟩, tail⟩, rank⟩
  count := fun ⟨⟨_, eq, h⟩, _⟩ ordinary go => eq ▸ frame.count h ordinary (eq ▸ go)
  expiry := by
    rintro s n f a t ⟨⟨x, rfl, h⟩, game⟩ go
    obtain ⟨y, step, next⟩ := frame.advance h go rfl
    have eq := (step_next step).1.symm.trans go
    obtain ⟨j, tail, bound⟩ := (terminalNext' game go).2
    exact ⟨⟨y, (by injection eq), next⟩, tail.weaken (by omega)⟩

/-- Convert any `TerminalGame l x (K + armedCount x.machine.external)` into the
    exact `FramedToCut` + `ExpiryContinuation` pair consumed by
    `CheckpointReadInputs`. -/
theorem terminalGameToFramedToCut {l : Launch} (device : PipeDevice l)
    {ds : List Decision} {x : LinuxUserProofs.VM.State image} {K base : Nat}
    (game : TerminalGame l x (K + armedCount x.machine.external))
    (atX : atPrefix l ds = x.machine)
    (armed : armedCount x.machine.external ≤ armedCount l.initial.external)
    (fit : K ≤ base) :
    let D := base + armedCount l.initial.external
    (IndexedToCut l .weights (Here Concrete.carry l .weights) ds x.machine
        (D + armedCount l.initial.external) ∧
      ∃ F : CallerFrame l instrs (Here Concrete.carry l .weights),
        F.holds x ∧ F.expiryBudget ≤ D + armedCount l.initial.external) ∧
    ExpiryContinuation l (Here Concrete.carry l .weights) x.machine
      (D + armedCount x.machine.external) := by
  intro D
  let frame := universalTerminal l
  let stop := Here Concrete.carry l .weights
  let inv := terminalExpiryInv frame stop
  let bud := D + armedCount l.initial.external
  let F : CallerFrame l instrs stop := {
    holds := fun z =>
      TerminalHeld l z ∧ ∃ k, ToCut l (fun _ => False) z.machine k ∧
        k + armedCount z.machine.external ≤ bud
    safe := fun ⟨_, _, g, _⟩ => (terminalTurn' g).1
    pipes := by
      rintro z ⟨hz, _, g, _⟩ _
      have safeZ := (terminalTurn' g).1
      refine ⟨frame.pipes hz, fun e pend => ?_⟩
      obtain ⟨quietZ, ⟨r⟩⟩ := frame.request hz pend
      exact ⟨r, device.transfer pend (frame.pipes hz) safeZ quietZ r⟩
    observeOther := fun ⟨_, _, g, _⟩ _ _ go => (terminalNext' g (step_next go).1).1
    reads := fun ⟨_, _, g, _⟩ _ => (g.facts fun h => h).reads
    calls := fun ⟨_, _, g, _⟩ _ => (g.facts fun h => h).calls
    expiryBudget := bud
    keepWithPipe := by
      rintro z y d ⟨hz, k, g, hbound⟩ _ go _
      have accepted := (step_next go).1
      obtain ⟨yy, same, hy⟩ := frame.advance hz accepted rfl
      cases same.symm.trans go
      obtain ⟨j, tail, small⟩ := (terminalNext' g accepted).2
      have hcnt : armedCount y.machine.external ≤ armedCount z.machine.external := by
        by_cases ext : ∃ f a, d = .trigger f a
        · obtain ⟨f, a, rfl⟩ := ext
          rcases (frame.agree hz).trigger_every f a with rej | ⟨_, _, _, _, _, _, _, step, spent⟩
          · rw [rej] at go; contradiction
          · cases step.symm.trans go; omega
        · exact frame.count hz (fun f a eq => ext ⟨f, a, eq⟩) accepted
      exact ⟨hy, j, tail, by omega⟩
    quiet := by
      rintro z d ⟨hz, k, g, hbound⟩ ext
      cases d with
      | reapExternal pid => exact .inl (frame.reject hz rfl)
      | network id ev => exact .inl (frame.reject hz rfl)
      | trigger f a =>
        rcases (frame.agree hz).trigger_every f a with rej | ⟨_, _, _, _, _, _, _, go, spent⟩
        · exact .inl (step_reject.mp rej)
        · exact .inr ⟨f, a, _, rfl, go, inv, k, inv.expiry ⟨⟨z, rfl, hz⟩, g⟩ (step_next go).1, by omega⟩
      | _ => contradiction
  }
  have hsites : SitesFrom l .weights ds := by
    intro tail ex
    exact .inl (SiteTrace.factAfter (atX.symm ▸ game.path.sites) ex)
  have hgame : ToCut l stop x.machine bud :=
    (toCutOfFalse game.path.game).weaken (by dsimp only [bud, D]; omega)
  have hFx : F.holds x := ⟨game.held, K + armedCount x.machine.external, game.path.game, by dsimp only [bud, D]; omega⟩
  have hexp : ExpiryContinuation l stop x.machine (D + armedCount x.machine.external) :=
    ⟨inv, K + armedCount x.machine.external, ⟨⟨x, rfl, game.held⟩, game.path.game⟩, by dsimp only [D]; omega⟩
  exact ⟨⟨⟨hgame, hsites⟩, F, hFx, Nat.le_refl _⟩, hexp⟩

/-! ## 5. Unified status-1 `TerminalGame` at `exit` entry (`files = []` or `[⟨p, .checkpoint⟩]`) -/

/-- Unified `TerminalGame` at libc `exit(1)` entry for either an empty FILE list
    (`b25`, `b27`, `b29`) or a single drained/consumed checkpoint FILE (`b24`). -/
theorem terminalExitFromCall {l : Launch} {x : LinuxUserProofs.VM.State image}
    {caller : Call} {files frames u above}
    (entered : Thread.enterFn image "exit" caller.args caller.mem frames = some u)
    (rdi : word caller.args 7 = 1)
    (table : ExitFileTable files caller.mem)
    (window : Llama2c.Calls.Window caller.mem caller.rsp 2208 above)
    (bottom : 0x419000 ≤ caller.rsp.toNat - 2208)
    (fs : word caller.args 53 = 0x418078)
    (tls : Readable caller.mem 0x418078 8 ∧ memLoad caller.mem 0x418078 64 = 0x418078)
    (separate : ∀ f ∈ files, ∀ z ∈ [(0x417328, 4), (Crt.Dtor.completed, 1), exitStack caller],
      NumDisjoint z (f.ptr, Musl.Stdio.fileBytes))
    (reads : ExitReads caller.mem)
    (tidWord : memLoad caller.mem 0x4180a8 32 = BitVec.ofNat 32 l.tid.val)
    (space : ∃ sp, caller.mem.currentSpace? = some sp)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u)
    (travel : TravelReady l x.machine) (pipes : PipeFrame l x.machine) :
    TerminalGame l x (163 + armedCount x.machine.external) := by
  have atEntry : u = exitAt 0 (Fn.exit.b0 place_exit) caller.args caller.mem frames := by
    apply Option.some.inj
    rw [← entered, Thread.enterFn_of_func Llama2c.Exit.func_exit]; rfl
  obtain ⟨task, hit, phase⟩ := run.user
  have physical := ((ag.tasks l.tid _ run.position).user hit phase).2.2.2.2.2
  rw [atEntry] at physical
  change caller.mem = x.machine.external at physical
  have cells := cellsOfWords (l := l) reads tidWord (physical ▸ run.current) window.injective
    table.headWritable (physical ▸ travel.exit)
  obtain ⟨⟨c, args, mem, entry, geometry⟩, apart⟩ :=
    Llama2c.ReadCheckpoint.physicalExitFootprint window bottom fs tls cells separate (by
      intro f h; obtain ⟨_, obj⟩ := table.objects f.ptr (.inr (.inr (.inr ⟨f, h, rfl⟩))); exact obj.readable.1)
  have sp : c.rsp = caller.rsp := congrArg (fun v : Regs => word v 4) args
  have savedSlots : Slots c :=
    ⟨by rw [mem, sp]; exact window.readAt (k := 1024) (n := 1024) (by decide) (Nat.le_add_right ..),
     by rw [mem, sp]; exact window.writeAt (k := 1024) (by decide) (by decide), geometry.stackSlots⟩
  have cur : c.mem.current = some l.tid := mem ▸ physical ▸ run.current
  have words : EntryWords c.mem := by
    intro tid selected
    cases Option.some.inj (cur.symm.trans selected)
    exact ⟨mem ▸ reads, mem ▸ tidWord, mem ▸ space⟩
  obtain ⟨_, ⟨w, m, rfl, hook⟩, front⟩ := (beforeFini words entry savedSlots).endpoint
  let done_ := fun v => ∃ z k, v = exitAt 9 (Fn.exit.b9 place_exit) z k [] ∧ HookRegisters c z k
  obtain ⟨_, _, walk⟩ := FiniRegion.walk (endAt := done_) (k := 0) geometry savedSlots hook []
    (fun z k h => .stop ⟨z, k, rfl, h⟩)
  obtain ⟨_, ⟨z, k, rfl, held⟩, mid⟩ := walk.endpoint
  obtain ⟨parent, t, en, call, pre, ret, wr, saved⟩ :=
    (mem ▸ table).call geometry savedSlots (by rw [mem, sp]; exact apart) held
  have short : files = [] ∨ ∃ f, files = [f] := table.list.imp_right fun ⟨f, eq, _⟩ => ⟨f, eq⟩
  obtain ⟨_, out, en', last, codeAt, slot⟩ := pre.walk short ret wr
  cases Option.some.inj (en.symm.trans en')
  have bx : out.values[3].get 32 = 1 := by
    have codeEq : c.code = 1 := by
      change c.args[7].get 32 = 1
      rw [args]
      exact (BitVec.setWidth_setWidth_of_le caller.args[7].bits (by decide : 32 ≤ 64)).symm.trans
        (congrArg (BitVec.setWidth 32) rdi)
    rw [codeAt, saved]; simpa using codeEq
  have all : Span 153 u (exitAt 10 (Fn.exit.b10 place_exit) out.values out.store frames) := by
    have s := (((front.trans mid).trans call).trans last).append frames
    change Span _ (exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem frames) _ at s
    rw [args, mem, ← atEntry] at s
    exact s.mono (by omega)
  exact messageSpanGame (suffix := 10) all (fun _ => True) (fun _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun ay running vr pp _ times =>
      messageRawGame bx (Musl.Stdio.Exit.writableOfSpace (congrArg (·.getD {}) times.memory.1) slot)
        ay running vr pp)
    ag run travel pipes trivial

/-! ## 6. Checked `read_checkpoint` diagnostic and exit block Main.Exit.sites (`b24..b30`) -/

private theorem readCheckpointEntry :
    image.entry "read_checkpoint" = some ⟨Fn.read_checkpoint.fn, place_read_checkpoint⟩ :=
  Image.ofList_entry (code := code) namesNodup
    (e := ⟨Fn.read_checkpoint.fn, place_read_checkpoint⟩)
    (i := entries.findIdx (fun e => e.fn.name == "read_checkpoint")) rfl

noncomputable def siteB24 : CheckedSite :=
  checkedSite (b := 24) readCheckpointEntry (body := Fn.read_checkpoint.b24 place_read_checkpoint) rfl
    (by local_instructions Fn.read_checkpoint.b24)
    (by guarded_ops Fn.read_checkpoint.b24)
    (by shutdown_decoder)

noncomputable def siteB25 : CheckedSite :=
  checkedSite (b := 25) readCheckpointEntry (body := Fn.read_checkpoint.b25 place_read_checkpoint) rfl
    (by local_instructions Fn.read_checkpoint.b25)
    (by guarded_ops Fn.read_checkpoint.b25)
    (by shutdown_decoder)

noncomputable def siteB26 : CheckedSite :=
  checkedSite (b := 26) readCheckpointEntry (body := Fn.read_checkpoint.b26 place_read_checkpoint) rfl
    (by local_instructions Fn.read_checkpoint.b26)
    (by guarded_ops Fn.read_checkpoint.b26)
    (by shutdown_decoder)

noncomputable def siteB27 : CheckedSite :=
  checkedSite (b := 27) readCheckpointEntry (body := Fn.read_checkpoint.b27 place_read_checkpoint) rfl
    (by local_instructions Fn.read_checkpoint.b27)
    (by guarded_ops Fn.read_checkpoint.b27)
    (by shutdown_decoder)

noncomputable def siteB28 : CheckedSite :=
  checkedSite (b := 28) readCheckpointEntry (body := Fn.read_checkpoint.b28 place_read_checkpoint) rfl
    (by local_instructions Fn.read_checkpoint.b28)
    (by guarded_ops Fn.read_checkpoint.b28)
    (by shutdown_decoder)

noncomputable def siteB29 : CheckedSite :=
  checkedSite (b := 29) readCheckpointEntry (body := Fn.read_checkpoint.b29 place_read_checkpoint) rfl
    (by local_instructions Fn.read_checkpoint.b29)
    (by guarded_ops Fn.read_checkpoint.b29)
    (by shutdown_decoder)

noncomputable def siteB30 : CheckedSite :=
  checkedSite (b := 30) readCheckpointEntry (body := Fn.read_checkpoint.b30 place_read_checkpoint) rfl
    (by local_instructions Fn.read_checkpoint.b30)
    (by guarded_ops Fn.read_checkpoint.b30)
    (by shutdown_decoder)

end ProvableZdr.Llama2c.ReadCheckpoint
