import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeadSpan
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontReentry
import ProvableZdr.Llama2c.BuildTokenizer.BuildClose
import ProvableZdr.Llama2c.Musl.Stdio.FcloseEntry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck

/-! The two straight-line `build_tokenizer` boundary spans of the back half:
    - Block 20 (`0x4044d3`, 2 instructions): `mov rdi, r12; call fclose`,
      entering `fclose` at `0x408433` with `Build.frames 21 0x4044db entryStack`.
    - Block 21 (`0x4044db`, 8 instructions): `add rsp, 24; pop rbx..r15; ret`,
      returning across `entryStack` into `main` block 20 (`.tokenizerBack` at `0x401220`).

    Both are timer-aware `LocalExpiry.Span`s needing no `ExpiryContinuation`
    reserve and no `mxcsr` control-word assumption. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img
open Composition.CallLegs.LocalExpiry

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

/-! ### 1. Block 20 (`0x4044d3`) → `fclose` entry (`0x408433`) -/

/-- Block 20 of `build_tokenizer` on `entryStack`. -/
noncomputable abbrev closeThread (v : Regs) (m : KernelData) : Thread KernelData :=
  Build.block 20 Fn.build_tokenizer.b20 v m entryStack

/-- Linked entry address of `fclose`. -/
def fcloseEntry : BitVec 64 := 0x408433

/-- The `fclose` entry thread entered by block 20. -/
noncomputable abbrev fcloseTarget (w : Regs) (m : KernelData) : Thread KernelData :=
  Fclose.block 0 Fn.fclose.b0 w m (Build.frames 21 0x4044db entryStack)

private theorem closeLength :
    ((Fn.build_tokenizer.ir place_build_tokenizer).counts 20).length = 2 := by decide +kernel

theorem closeBody : BodyKeeps (Fn.build_tokenizer.b20 place_build_tokenizer) := by
  simp only [Fn.build_tokenizer.b20, BodyKeeps, and_true]
  repeat' constructor
  all_goals intro args m val k ev start h
  all_goals first
    | (change some (_, m) = some (val, k) at ev; cases ev; exact h)
    | (rw [exec_rip_kernel (by intro t; first | rfl | (simp only [movR64R64Effect_components]; rfl))] at ev;
       cases ev; exact h)
    | (rw [exec_push_kernel] at ev; split at ev <;> cases ev; exact h.store (by assumption))

theorem fcloseTargetPc (w : Regs) (m : KernelData) :
    Thread.pc image (fcloseTarget w m) = some fcloseEntry := by
  rfl

/-- Block 20 runs 2 instructions to the public `fclose` entry with `Build.CloseArgs`. -/
theorem closeProgram (v : Regs) (m : KernelData) (wr : Writable image.code m (Build.slot v) 8) :
    ∃ w, Build.CloseArgs v w ∧
      Thread.enterFn image "fclose" w (Build.pushed v m 0x4044db) (Build.frames 21 0x4044db entryStack) =
        some (fcloseTarget w (Build.pushed v m 0x4044db)) ∧
      StepsN image 2 (closeThread v m) (fcloseTarget w (Build.pushed v m 0x4044db)) := by
  obtain ⟨w, step, file, sp, kept⟩ := Build.closeCall v m entryStack wr
  have entered : Thread.enterFn image "fclose" w (Build.pushed v m 0x4044db)
      (Build.frames 21 0x4044db entryStack) =
      some (fcloseTarget w (Build.pushed v m 0x4044db)) := by
    rw [Thread.enterFn_of_func Fclose.lookup, Thread.enter_of_func Fclose.lookup]; rfl
  rw [entered] at step
  have path := StepsN.of_blockStep (F := Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup step
  have len : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 20).length - 0) = 2 := by
    decide +kernel
  exact ⟨w, ⟨file, sp, kept⟩, entered, len ▸ path⟩

theorem closeInside {v m t j} (apart : Basic.Space.FilesApart m)
    (path : StepsN image j (closeThread v m) t) (lt : j < 2) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body ∧
      Thread.pc image t ≠ some fcloseEntry ∧ Files m t.cursor.store := by
  have inner := localInsideBlock path Build.lookup
    (by change 0 + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts 20).length; rw [closeLength]; omega)
    (Locality.b20 _ _)
  obtain ⟨fn, label, index, loc⟩ := inner
  have files := insideBlock path Build.lookup
    (by change 0 + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts 20).length; rw [closeLength]; omega)
    closeBody ⟨apart, rfl, fun _ _ _ _ => rfl⟩
  refine ⟨fn, loc, ?_, files.2⟩
  rw [builderPc fn, label, index, show (closeThread v m).label = 20 from rfl,
    show (closeThread v m).index = 0 from rfl]
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> decide +kernel

theorem closeEnd {v m t} (wr : Writable image.code m (Build.slot v) 8)
    (path : StepsN image 2 (closeThread v m) t) :
    ∃ w, Build.CloseArgs v w ∧ t = fcloseTarget w (Build.pushed v m 0x4044db) ∧
      Thread.enterFn image "fclose" w (Build.pushed v m 0x4044db) (Build.frames 21 0x4044db entryStack) =
        some t := by
  obtain ⟨w, args, entered, walk⟩ := closeProgram v m wr
  have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
  simp only [Nat.sub_self] at rest
  cases rest
  exact ⟨w, args, rfl, entered⟩

theorem closeNext {v m t j} (wr : Writable image.code m (Build.slot v) 8)
    (path : StepsN image j (closeThread v m) t) (lt : j < 2) :
    ∃ t', t.step image = .next t' := by
  obtain ⟨w, _, _, walk⟩ := closeProgram v m wr
  exact firstInstruction (Musl.Fmt.Scan.stepsPrefix' path walk (by omega)) (by omega)

/-- Facts at block 20 needed by the 2-instruction close span. -/
structure CloseSource (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (x : State image) (v : Regs) : Prop where
  frame : ∃ ds J, TokFrame l entry H₀ ds J x.machine 72
  safe : Llama2c.Safe l.initial x.machine l.tid l.ports
  push : Writable image.code x.machine.external (Build.slot v) 8

theorem CloseSource.retimed {l entry H₀ x v k} (src : CloseSource l entry H₀ x v)
    (times : TimersExpired x.machine.external k) :
    KernelFacts l { x.machine with external := k } ∧
      Llama2c.Safe l.initial { x.machine with external := k } l.tid l.ports ∧
      Writable image.code k (Build.slot v) 8 := by
  obtain ⟨ds, J, frame⟩ := src.frame
  have moved := frame.timers src.safe times
  have push' : Writable image.code k (Build.slot v) 8 :=
    ⟨src.push.1, Accessible.of_space' (congrArg (·.getD {}) times.memory.1) src.push.2.1,
      fun a ha => Apart.of_space' (congrArg (·.getD {}) times.memory.1) (src.push.2.2 a ha)⟩
  exact ⟨moved.1.kernel, moved.2, push'⟩

/-- A reached state of block 20 from `x` with registers `v`. -/
def ClosePos (l : Launch) (start : List Decision) (x : State image) (v : Regs)
    (now : List Decision) (y : State image) : Prop :=
  (∃ p, now = start ++ p ∧ OutsidePrefix l start p) ∧ atPrefix l now = y.machine ∧
  ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (closeThread v k) t ∧ j ≤ 2 ∧
    AtThread l.tid y t ∧ OnlyTask y.machine l.tid

private theorem storedClose {v k t j} {y : State image} {tid}
    (path : StepsN image j (closeThread v k) t) (active : AtThread tid y t) :
    y.machine.external = { k with backing := y.machine.external.backing } := by
  rw [← active.relation.store]
  exact stepsN_store path

theorem ClosePos.inside {l entry H₀ start x v now y u} (src : CloseSource l entry H₀ x v)
    (h : ClosePos l start x v now y) (run : Running y l.tid u) (away : Thread.pc image u ≠ some fcloseEntry) :
    ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (closeThread v k) t ∧ j < 2 ∧
      AtThread l.tid y t ∧ OnlyTask y.machine l.tid ∧ u = t := by
  obtain ⟨_, _, k, t, j, times, path, le, active, only⟩ := h
  have same := runningUnique run active.running
  subst same
  refine ⟨k, u, j, times, path, ?_, active, only, rfl⟩
  rcases Nat.lt_or_ge j 2 with lt | ge
  · exact lt
  · obtain rfl : j = 2 := by omega
    obtain ⟨_, _, push⟩ := src.retimed times
    obtain ⟨w, _, rfl, _⟩ := closeEnd push path
    exact (away (fcloseTargetPc w _)).elim

theorem ClosePos.physical {l entry H₀ x v k t j} {y : State image} (src : CloseSource l entry H₀ x v)
    (times : TimersExpired x.machine.external k) (path : StepsN image j (closeThread v k) t) (lt : j < 2)
    (active : AtThread l.tid y t) :
    t.fn = "build_tokenizer" ∧ Spec.Llama2c.Safe l.initial y.machine l.tid l.ports ∧
      (∀ id, y.machine.external.socket? id = none) ∧ NoExternalZombie y.machine.external := by
  obtain ⟨kernel, safe, _⟩ := src.retimed times
  have mem := storedClose path active
  obtain ⟨fn, _, _, files⟩ := closeInside kernel.filesApart path lt
  refine ⟨fn, safeBacking safe mem (by rw [← active.relation.store]; exact files.2.2), fun id => ?_, ?_⟩
  · rw [mem]; exact kernel.socketAbsent id
  · obtain ⟨_, _, staged, _, _⟩ := kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

theorem ClosePos.notBack {l entry H₀ start x v now y} (src : CloseSource l entry H₀ x v)
    (h : ClosePos l start x v now y) (s₀ : KernelState) (done_ : RowStop l .tokenizer s₀ y.machine) : False := by
  have rip : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
  obtain ⟨_, state, k, t, j, times, path, le, active, _⟩ := h
  rcases Nat.lt_or_ge j 2 with lt | ge
  · obtain ⟨kernel, _, _⟩ := src.retimed times
    have fn := (closeInside kernel.filesApart path lt).1
    exact builderNotAtBack active state.symm fn (state ▸ rip)
  · obtain rfl : j = 2 := by omega
    obtain ⟨_, _, push⟩ := src.retimed times
    obtain ⟨w, _, rfl, _⟩ := closeEnd push path
    have at_ := ripOfPc active.agrees active.running (fcloseTargetPc w _)
    rw [at_] at rip
    exact absurd rip (by decide +kernel)

/-- The block-20 span, handing over at the public `fclose` entry `0x408433`. -/
noncomputable def closeSpan {l entry H₀ x v} (src : CloseSource l entry H₀ x v) (start : List Decision) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) fcloseEntry where
  holds := ClosePos l start x v
  physical h := h.2.1
  safe h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (ClosePos.physical src times path lt active).2.1
  network h run away id event := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact engine_network_absent id event ((ClosePos.physical src times path lt active).2.2.1 id)
  zombies h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (ClosePos.physical src times path lt active).2.2.2
  sites h _ run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact builderSiteFacts active h.2.1.symm (ClosePos.physical src times path lt active).1
  boundary h done_ := (h.notBack src _ done_).elim
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    obtain ⟨_, _, push⟩ := src.retimed times
    have fn := (ClosePos.physical src times path lt active).1
    obtain ⟨t', step⟩ := closeNext push path lt
    obtain ⟨after_, alone⟩ := active.afterRun only step go
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.run i], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, t', j + 1, times, path.trans (.succ step (.zero _)), by omega, after_, alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    have fn := (ClosePos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.schedule d], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, u, j, times, path, by omega, active, only⟩
  keepTrigger := by
    intro now y z fl a u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    obtain ⟨kernel, _, _⟩ := src.retimed times
    have fn := (ClosePos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    rcases active.agrees.trigger_every fl a with no | ⟨opened, st, dl, tm, found, kind, armed, go', _⟩
    · rw [go] at no; cases no
    rw [go'] at go
    cases go
    have same : y.machine.external.openFiles = k.openFiles := by rw [storedClose path active]
    have path' := expiredPath path (fun pre short => (closeInside kernel.filesApart pre (by omega)).2.1) fl st dl tm
    have runs : Running (expiredState y fl st dl tm) l.tid (u.withStore (expiredKernel u.cursor.store fl st dl tm)) := by
      rw [active.relation.store]; exact active.running.expired ..
    exact ⟨⟨p ++ [.trigger fl a], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      _, _, j, times.appendExpiry tm (same ▸ found) kind armed, path', by omega,
      ⟨active.agrees.expired fl st dl tm, runs⟩, onlyTask_expiredKernel only fl st dl tm⟩
  decode := by
    intro now y z i u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    refine ⟨by simp [Composition.callAt], ?_⟩
    intro q member
    obtain rfl := List.mem_singleton.mp member
    exact builderDecoded active (ClosePos.physical src times path lt active).1

/-- Run block 20 (`0x4044d3`, 2 instructions) to the public `fclose` entry `0x408433`. -/
theorem closeWalk {l entry H₀ start x v} (src : CloseSource l entry H₀ x v)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted) (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (closeThread v x.machine.external))
    (only : OnlyTask x.machine l.tid) {b : Nat}
    (next : ∀ {now y th}, ClosePos l start x v now y → Agrees instrs.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc image th = some fcloseEntry →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (2 + armedCount x.machine.external)) := by
  have apart := (src.retimed (.refl _)).1.filesApart
  obtain ⟨w, _, _, walk⟩ := closeProgram v x.machine.external src.push
  have held : ClosePos l start x v start x :=
    ⟨⟨[], by simp, OutsidePrefix.start ex⟩, state, x.machine.external, _, 0, .refl _, .zero _, by omega, ⟨ag, run⟩, only⟩
  have walk' := Walk.ofSteps walk (fun pre short => (closeInside apart pre short).2.1)
  exact (closeSpan src start).indexedThen next _ ⟨_, _, held, ag, run, only, walk', fcloseTargetPc w _⟩ (Nat.le_refl _)

theorem ClosePos.atEntry {l entry H₀ start x v now y th} (src : CloseSource l entry H₀ x v)
    (h : ClosePos l start x v now y) (run : Running y l.tid th) (pc : Thread.pc image th = some fcloseEntry) :
    ∃ p k w, now = start ++ p ∧ OutsidePrefix l start p ∧ atPrefix l now = y.machine ∧
      TimersExpired x.machine.external k ∧ Build.CloseArgs v w ∧
      y.machine.external = Build.pushed v k 0x4044db ∧
      th = fcloseTarget w (Build.pushed v k 0x4044db) ∧
      Thread.enterFn image "fclose" w (Build.pushed v k 0x4044db) (Build.frames 21 0x4044db entryStack) = some th ∧
      AtThread l.tid y th ∧ OnlyTask y.machine l.tid := by
  obtain ⟨⟨p, rfl, outside⟩, state, k, t, j, times, path, le, active, only⟩ := h
  have same := runningUnique run active.running
  subst same
  obtain ⟨kernel, _, push⟩ := src.retimed times
  rcases Nat.lt_or_ge j 2 with lt | ge
  · exact ((closeInside kernel.filesApart path lt).2.2.1 pc).elim
  obtain rfl : j = 2 := by omega
  obtain ⟨w, args, rfl, entered⟩ := closeEnd push path
  exact ⟨p, k, w, rfl, outside, state, times, args, active.relation.store.symm, rfl, entered, active, only⟩

private theorem tokEntryStackOk : instrs.lifting.StackOk "build_tokenizer" entryStack := by
  have tokEntry : image.entry "build_tokenizer" = some ⟨Fn.build_tokenizer.fn, place_build_tokenizer⟩ := rfl
  have mainEntry : image.entry "main" = some ⟨Fn.main.fn, place_main⟩ := rfl
  exact ⟨_, tokEntry, .call mainEntry rfl (by decide +kernel) (.nil (by decide +kernel))⟩

/-- Re-enter the lifted VM at `build_tokenizer` block 20 (`0x4044d3`) from a
    terminal `LoopHead` at record 32,000. -/
theorem enterCloseBlock {l : Launch} {s : KernelState}
    (atPC : AtPC l s 0x4044d3) (re : Reentry s) (staged : LaunchState.Staged s.external l.tid) :
    let v := argsOf (Machine.ThreadContext.capture s)
    let x := launchThread image s l.tid (some (closeThread v s.external))
    Agrees instrs.lifting x ∧ Running x l.tid (closeThread v s.external) ∧ OnlyTask s l.tid := by
  have b20Addr : image.blockAddr "build_tokenizer" 20 = some 0x4044d3 := by
    change Option.map _ (image.entry "build_tokenizer") = some 0x4044d3
    have lookup : image.entry "build_tokenizer" = some ⟨Fn.build_tokenizer.fn, place_build_tokenizer⟩ := rfl
    rw [lookup]
    decide +kernel
  have enter : Thread.enter image "build_tokenizer" 20 (argsOf (Machine.ThreadContext.capture s))
      s.external entryStack = some (closeThread (argsOf (Machine.ThreadContext.capture s)) s.external) := by
    rw [Thread.enter_of_func Build.lookup]; rfl
  obtain ⟨task, found, user⟩ := atPC.user
  have ag := re.enterAt instrs rfl atPC.current found user
    (b20Addr.trans (congrArg some atPC.rip.symm)) tokEntryStackOk
    (fun _ hr => by cases hr <;> rename_i h <;> cases h) enter
  have only : OnlyTask s l.tid := by
    obtain ⟨t', _, one, _, _⟩ := staged
    intro tid other hfound
    have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hfound
    rw [one.alone, List.mem_singleton] at mem
    exact congrArg Prod.fst mem
  exact ⟨ag.1, ag.2, only⟩

/-! ### 2. Block 21 epilogue (`0x4044db`) → `.tokenizerBack` (`0x401220`) -/

/-- Block 21 of `build_tokenizer` on `entryStack`. -/
noncomputable abbrev epilogueThread (v : Regs) (m : KernelData) : Thread KernelData :=
  Build.block 21 Fn.build_tokenizer.b21 v m entryStack

/-- Main's continuation block 20 (`.tokenizerBack`, `0x401220`) on empty stack. -/
noncomputable abbrev backTarget (w : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"main", 20, 0, ⟨w, Fn.main.b20 place_main, m⟩, []⟩

private theorem epilogueLength :
    ((Fn.build_tokenizer.ir place_build_tokenizer).counts 21).length = 8 := by decide +kernel

open Llama2c.Main.BuildTokenizerSampler.WriteCheck in
theorem epilogueBody : BodyKeeps (Fn.build_tokenizer.b21 place_build_tokenizer) := by
  check_file_body Fn.build_tokenizer.b21

theorem backTargetPc (w : Regs) (m : KernelData) :
    Thread.pc image (backTarget w m) = some 0x401220 := by
  change Option.map (fun e => e.place.pc e.fn.code (e.fn.code.firsts.get 20 + 0)) (image.entry "main") =
    some 0x401220
  have lookup : image.entry "main" = some ⟨Fn.main.fn, place_main⟩ := rfl
  rw [lookup]
  decide +kernel

/-- Exact stack-read obligations at block 21 (`0x4044db`) — no `mxcsr` field needed. -/
structure EpilogueReads (s₀ : KernelState) (v : Regs) (m : KernelData) : Prop where
  readable : ∀ k ∈ ([24, 32, 40, 48, 56, 64, 72] : List Nat),
    Readable m (Llama2c.word v 4 + BitVec.ofNat 64 k) 8
  rsp : Llama2c.word v 4 = reg s₀ .rsp - 72
  link : memLoad m (Llama2c.word v 4 + 72) 64 = 0x401220
  bx : memLoad m (Llama2c.word v 4 + 24) 64 = reg s₀ .rbx
  bp : memLoad m (Llama2c.word v 4 + 32) 64 = reg s₀ .rbp
  r12 : memLoad m (Llama2c.word v 4 + 40) 64 = reg s₀ .r12
  r13 : memLoad m (Llama2c.word v 4 + 48) 64 = reg s₀ .r13
  r14 : memLoad m (Llama2c.word v 4 + 56) 64 = reg s₀ .r14
  r15 : memLoad m (Llama2c.word v 4 + 64) 64 = reg s₀ .r15

theorem EpilogueReads.timers {s₀ v a b} (r : EpilogueReads s₀ v a) (times : TimersExpired a b) :
    EpilogueReads s₀ v b := by
  have load := Musl.memLoad_of_memory times.memory.1 times.memory.2.1
  refine ⟨fun k hk => ⟨(r.readable k hk).1, Accessible.of_space' (congrArg (·.getD {}) times.memory.1) (r.readable k hk).2⟩,
    r.rsp, (load _ _).trans r.link, (load _ _).trans r.bx, (load _ _).trans r.bp,
    (load _ _).trans r.r12, (load _ _).trans r.r13, (load _ _).trans r.r14, (load _ _).trans r.r15⟩

/-- Block 21 runs 8 instructions directly into `main` block 20 (`.tokenizerBack`),
    preserving memory and restoring main's callee-saved registers and `RSP = reg s₀ .rsp + 8`. -/
theorem epilogueProgram {s₀ v m} (r : EpilogueReads s₀ v m) :
    ∃ w, StepsN image 8 (epilogueThread v m) (backTarget w m) ∧
      Llama2c.word w 4 = reg s₀ .rsp + 8 ∧
      Llama2c.word w 3 = reg s₀ .rbx ∧ Llama2c.word w 5 = reg s₀ .rbp ∧
      Llama2c.word w 12 = reg s₀ .r12 ∧ Llama2c.word w 13 = reg s₀ .r13 ∧
      Llama2c.word w 14 = reg s₀ .r14 ∧ Llama2c.word w 15 = reg s₀ .r15 ∧
      Llama2c.word w 53 = Llama2c.word v 53 ∧ w[22] = v[22] ∧ w[39] = v[39] := by
  have rd (k : Nat) (hk : k ∈ ([24, 32, 40, 48, 56, 64, 72] : List Nat)) :
      Readable m (Value.get 64 v[4] + BitVec.ofNat 64 k) 8 := r.readable k hk
  have low : (memLoad m (Value.get 64 v[4] + 72) 64).toNat < Memory.userLimit := by
    change (memLoad m (Llama2c.word v 4 + 72) 64).toNat < Memory.userLimit
    rw [r.link]; decide
  have step : ∃ w, (epilogueThread v m).blockStep image = .next (backTarget w m) ∧
      Llama2c.word w 4 = reg s₀ .rsp + 8 ∧
      Llama2c.word w 3 = reg s₀ .rbx ∧ Llama2c.word w 5 = reg s₀ .rbp ∧
      Llama2c.word w 12 = reg s₀ .r12 ∧ Llama2c.word w 13 = reg s₀ .r13 ∧
      Llama2c.word w 14 = reg s₀ .r14 ∧ Llama2c.word w 15 = reg s₀ .r15 ∧
      Llama2c.word w 53 = Llama2c.word v 53 ∧ w[22] = v[22] ∧ w[39] = v[39] := by
    rw [Thread.blockStep_enter Build.lookup, Fn.build_tokenizer.b21_eval]
    erw [ite_eq_left (rd 24 (by decide)), ite_eq_left (rd 32 (by decide)),
      ite_eq_left (rd 40 (by decide)), ite_eq_left (rd 48 (by decide)),
      ite_eq_left (rd 56 (by decide)), ite_eq_left (rd 64 (by decide)),
      ite_eq_left ⟨rd 72 (by decide), low⟩, Thread.transfer_returned]
    have tag : (⟨64, memLoad m (Value.get 64 v[4] + 72) 64⟩ : Value) = ⟨64, 0x401220⟩ :=
      congrArg (Value.mk 64) r.link
    rw [Llama2c.Main.LegPlans.Site.tokenizer.ret (outer := []) (congrArg some tag)]
    refine ⟨_, rfl, ?_, r.bx, r.bp, r.r12, r.r13, r.r14, r.r15, rfl, rfl, rfl⟩
    change Llama2c.word v 4 + 80 = reg s₀ .rsp + 8
    rw [r.rsp]; bv_omega
  obtain ⟨w, go, regs⟩ := step
  have path := StepsN.of_blockStep (F := Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup go
  have len : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 21).length - 0) = 8 := by
    decide +kernel
  exact ⟨w, len ▸ path, regs⟩

theorem epilogueInside {v m t j} (apart : Basic.Space.FilesApart m)
    (path : StepsN image j (epilogueThread v m) t) (lt : j < 8) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body ∧
      Thread.pc image t ≠ some 0x401220 ∧ Files m t.cursor.store := by
  have inner := localInsideBlock path Build.lookup
    (by change 0 + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts 21).length; rw [epilogueLength]; omega)
    (Locality.b21 _ _)
  obtain ⟨fn, label, index, loc⟩ := inner
  have files := insideBlock path Build.lookup
    (by change 0 + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts 21).length; rw [epilogueLength]; omega)
    epilogueBody ⟨apart, rfl, fun _ _ _ _ => rfl⟩
  refine ⟨fn, loc, ?_, files.2⟩
  rw [builderPc fn, label, index, show (epilogueThread v m).label = 21 from rfl,
    show (epilogueThread v m).index = 0 from rfl]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem epilogueEnd {s₀ v m t} (r : EpilogueReads s₀ v m)
    (path : StepsN image 8 (epilogueThread v m) t) :
    ∃ w, t = backTarget w m ∧
      Llama2c.word w 4 = reg s₀ .rsp + 8 ∧
      Llama2c.word w 3 = reg s₀ .rbx ∧ Llama2c.word w 5 = reg s₀ .rbp ∧
      Llama2c.word w 12 = reg s₀ .r12 ∧ Llama2c.word w 13 = reg s₀ .r13 ∧
      Llama2c.word w 14 = reg s₀ .r14 ∧ Llama2c.word w 15 = reg s₀ .r15 ∧
      Llama2c.word w 53 = Llama2c.word v 53 ∧ w[22] = v[22] ∧ w[39] = v[39] := by
  obtain ⟨w, walk, regs⟩ := epilogueProgram r
  have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
  simp only [Nat.sub_self] at rest
  cases rest
  exact ⟨w, rfl, regs⟩

theorem epilogueNext {s₀ v m t j} (r : EpilogueReads s₀ v m)
    (path : StepsN image j (epilogueThread v m) t) (lt : j < 8) :
    ∃ t', t.step image = .next t' := by
  obtain ⟨w, walk, _⟩ := epilogueProgram r
  exact firstInstruction (Musl.Fmt.Scan.stepsPrefix' path walk (by omega)) (by omega)

/-- Facts at block 21 needed by the 8-instruction epilogue span. -/
structure EpilogueSource (l : Launch) (entry : List Decision) (x : State image) (v : Regs) : Prop where
  kernel : KernelFacts l x.machine
  safe : Llama2c.Safe l.initial x.machine l.tid l.ports
  reads : EpilogueReads (atPrefix l entry) v x.machine.external

private theorem kernelAndSafeAfterTimers {l : Launch} {s : KernelState} {k : KernelData}
    (kern : KernelFacts l s) (safe : Llama2c.Safe l.initial s l.tid l.ports)
    (times : TimersExpired s.external k) :
    KernelFacts l { s with external := k } ∧ Llama2c.Safe l.initial { s with external := k } l.tid l.ports := by
  generalize hs : s.external = a at times
  induction times generalizing s with
  | refl => subst hs; exact ⟨kern, safe⟩
  | @expire a a' file opened state deadline time found target armed rest ih =>
    subst hs
    let e : Expiration := ⟨file, state, deadline, time⟩
    have arm : e.armed s.external := ⟨opened, found, target, armed⟩
    exact ih (s := e.atState s) (e.kernel kern safe arm) (e.safe safe arm) rfl

theorem EpilogueSource.retimed {l entry x v k} (src : EpilogueSource l entry x v)
    (times : TimersExpired x.machine.external k) :
    KernelFacts l { x.machine with external := k } ∧
      Llama2c.Safe l.initial { x.machine with external := k } l.tid l.ports ∧
      EpilogueReads (atPrefix l entry) v k := by
  obtain ⟨kern', safe'⟩ := kernelAndSafeAfterTimers src.kernel src.safe times
  exact ⟨kern', safe', src.reads.timers times⟩

/-- A reached state of block 21 from `x` with registers `v`. -/
def EpiloguePos (l : Launch) (start : List Decision) (x : State image) (v : Regs)
    (now : List Decision) (y : State image) : Prop :=
  (∃ p, now = start ++ p ∧ OutsidePrefix l start p) ∧ atPrefix l now = y.machine ∧
  ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (epilogueThread v k) t ∧ j ≤ 8 ∧
    AtThread l.tid y t ∧ OnlyTask y.machine l.tid

private theorem storedEpilogue {v k t j} {y : State image} {tid}
    (path : StepsN image j (epilogueThread v k) t) (active : AtThread tid y t) :
    y.machine.external = { k with backing := y.machine.external.backing } := by
  rw [← active.relation.store]
  exact stepsN_store path

theorem EpiloguePos.inside {l entry start x v now y u} (src : EpilogueSource l entry x v)
    (h : EpiloguePos l start x v now y) (run : Running y l.tid u) (away : Thread.pc image u ≠ some 0x401220) :
    ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (epilogueThread v k) t ∧ j < 8 ∧
      AtThread l.tid y t ∧ OnlyTask y.machine l.tid ∧ u = t := by
  obtain ⟨_, _, k, t, j, times, path, le, active, only⟩ := h
  have same := runningUnique run active.running
  subst same
  refine ⟨k, u, j, times, path, ?_, active, only, rfl⟩
  rcases Nat.lt_or_ge j 8 with lt | ge
  · exact lt
  · obtain rfl : j = 8 := by omega
    obtain ⟨_, _, reads⟩ := src.retimed times
    obtain ⟨w, rfl, _⟩ := epilogueEnd reads path
    exact (away (backTargetPc w k)).elim

theorem EpiloguePos.physical {l entry x v k t j} {y : State image} (src : EpilogueSource l entry x v)
    (times : TimersExpired x.machine.external k) (path : StepsN image j (epilogueThread v k) t) (lt : j < 8)
    (active : AtThread l.tid y t) :
    t.fn = "build_tokenizer" ∧ Spec.Llama2c.Safe l.initial y.machine l.tid l.ports ∧
      (∀ id, y.machine.external.socket? id = none) ∧ NoExternalZombie y.machine.external := by
  obtain ⟨kernel, safe, _⟩ := src.retimed times
  have mem := storedEpilogue path active
  obtain ⟨fn, _, _, files⟩ := epilogueInside kernel.filesApart path lt
  refine ⟨fn, safeBacking safe mem (by rw [← active.relation.store]; exact files.2.2), fun id => ?_, ?_⟩
  · rw [mem]; exact kernel.socketAbsent id
  · obtain ⟨_, _, staged, _, _⟩ := kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

/-- The block-21 epilogue span, handing over at `.tokenizerBack` (`0x401220`). -/
noncomputable def epilogueSpan {l entry x v b} (src : EpilogueSource l entry x v) (start : List Decision)
    (atEnd : ∀ {now y th}, EpiloguePos l start x v now y → Agrees instrs.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc image th = some 0x401220 →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) 0x401220 where
  holds := EpiloguePos l start x v
  physical h := h.2.1
  safe h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (EpiloguePos.physical src times path lt active).2.1
  network h run away id event := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact engine_network_absent id event ((EpiloguePos.physical src times path lt active).2.2.1 id)
  zombies h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (EpiloguePos.physical src times path lt active).2.2.2
  sites h _ run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact builderSiteFacts active h.2.1.symm (EpiloguePos.physical src times path lt active).1
  boundary := by
    intro now y h done_
    have h' := h
    obtain ⟨_, state, k, t, j, times, path, le, active, only⟩ := h'
    have rip : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
    obtain ⟨kernel, _, reads⟩ := src.retimed times
    rcases Nat.lt_or_ge j 8 with lt | ge
    · have fn := (epilogueInside kernel.filesApart path lt).1
      exact (builderNotAtBack active state.symm fn (state ▸ rip)).elim
    · obtain rfl : j = 8 := by omega
      obtain ⟨w, rfl, _⟩ := epilogueEnd reads path
      exact (atEnd h active.agrees active.running only (backTargetPc w k)).sites
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    obtain ⟨_, _, reads⟩ := src.retimed times
    have fn := (EpiloguePos.physical src times path lt active).1
    obtain ⟨t', step⟩ := epilogueNext reads path lt
    obtain ⟨after_, alone⟩ := active.afterRun only step go
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.run i], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, t', j + 1, times, path.trans (.succ step (.zero _)), by omega, after_, alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    have fn := (EpiloguePos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.schedule d], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, u, j, times, path, by omega, active, only⟩
  keepTrigger := by
    intro now y z fl a u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    obtain ⟨kernel, _, _⟩ := src.retimed times
    have fn := (EpiloguePos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    rcases active.agrees.trigger_every fl a with no | ⟨opened, st, dl, tm, found, kind, armed, go', _⟩
    · rw [go] at no; cases no
    rw [go'] at go
    cases go
    have same : y.machine.external.openFiles = k.openFiles := by rw [storedEpilogue path active]
    have path' := expiredPath path (fun pre short => (epilogueInside kernel.filesApart pre (by omega)).2.1) fl st dl tm
    have runs : Running (expiredState y fl st dl tm) l.tid (u.withStore (expiredKernel u.cursor.store fl st dl tm)) := by
      rw [active.relation.store]; exact active.running.expired ..
    exact ⟨⟨p ++ [.trigger fl a], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      _, _, j, times.appendExpiry tm (same ▸ found) kind armed, path', by omega,
      ⟨active.agrees.expired fl st dl tm, runs⟩, onlyTask_expiredKernel only fl st dl tm⟩
  decode := by
    intro now y z i u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    refine ⟨by simp [Composition.callAt], ?_⟩
    intro q member
    obtain rfl := List.mem_singleton.mp member
    exact builderDecoded active (EpiloguePos.physical src times path lt active).1

/-- Run block 21 (`0x4044db`, 8 instructions) to `.tokenizerBack` (`0x401220`). -/
theorem epilogueWalk {l entry start x v} (src : EpilogueSource l entry x v)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted) (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (epilogueThread v x.machine.external))
    (only : OnlyTask x.machine l.tid) {b : Nat}
    (next : ∀ {now y th}, EpiloguePos l start x v now y → Agrees instrs.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc image th = some 0x401220 →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (8 + armedCount x.machine.external)) := by
  have apart := (src.retimed (.refl _)).1.filesApart
  obtain ⟨w, walk, _⟩ := epilogueProgram src.reads
  have held : EpiloguePos l start x v start x :=
    ⟨⟨[], by simp, OutsidePrefix.start ex⟩, state, x.machine.external, _, 0, .refl _, .zero _, by omega, ⟨ag, run⟩, only⟩
  have walk' := Walk.ofSteps walk (fun pre short => (epilogueInside apart pre short).2.1)
  exact (epilogueSpan src start next).indexedThen next _ ⟨_, _, held, ag, run, only, walk', backTargetPc w _⟩ (Nat.le_refl _)

private noncomputable def backBytes :=
  chunkedRead Img.load1Section.bytes ((0x401220 : BitVec 64).toNat - 0x401000) 4

private theorem backInside : ∀ x ∈ codeRange (0x401220 : BitVec 64) backBytes, x ∈ Img.code :=
  codeRange_sub_section (s := Img.load1Section) (.head _) ((0x401220 : BitVec 64).toNat - 0x401000) 4
    rfl (by decide +kernel) (by decide +kernel) rfl

/-- `.tokenizerBack` (`0x401220`) is an ordinary instruction and supports `Reentry`. -/
theorem backReentry {x : State Img.image} {tid u}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) (pc : x.machine.RIP = 0x401220) :
    Reentry x.machine := by
  obtain ⟨task, found, user⟩ := run.user
  obtain ⟨_, cpl, ready, _⟩ := (ag.tasks tid _ run.position).user found user
  obtain ⟨⟨sid, resident, all_⟩, processor, syscall⟩ := ag.machine ⟨tid, _, run.position⟩
  obtain ⟨t, found', space⟩ := all_ tid _ run.position
  cases Option.some.inj (found'.symm.trans found)
  have code := codeIn_of_space run.current found space resident
  have clear : (ThreadContext.capture x.machine).Repeat_String_Operation = false := by
    apply Bool.eq_false_iff.mpr
    intro repeats
    apply (ready.rep repeats).not_of_codeIn code (ib := backBytes)
    · decide +kernel
    · rw [pc]; exact backInside
    · decide +kernel
    · decide +kernel
  refine ⟨cpl, ready.threadReady clear, processor, syscall, ?_⟩
  intro img linked task' cur
  have taskAt : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?, run.current, found]
  cases Option.some.inj (taskAt.symm.trans cur)
  rw [space]
  unfold CodeInSpace at resident ⊢
  rwa [linked]

private theorem liveAtMain20 :
    ∀ i ∈ ([3, 4, 5, 12, 13, 14, 15, 22, 39, 53] : List Nat),
      (i, i) ∈ entryMap (Fn.main.live 20) := by
  decide +kernel

theorem backVal {y : State image} {tid w k} (active : AtThread tid y (backTarget w k))
    (i : Nat) (hi : i < Reg.count) (member : i ∈ ([3, 4, 5, 12, 13, 14, 15, 22, 39, 53] : List Nat)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = w[i] := by
  rw [argsOf_get, Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i (liveAtMain20 i member)).2.symm

/-- What `epilogueWalk` delivers at `.tokenizerBack` (`0x401220`): exact restored
    registers (`rsp`, `rbx`, `rbp`, `r12`–`r15`, `fs`, `df`, `mxcsr`), `AtPC`,
    `Reentry`, `TimersExpired`, and `OutsidePrefix`. -/
theorem EpiloguePos.atBack {l entry start x v now y th} (src : EpilogueSource l entry x v)
    (h : EpiloguePos l start x v now y) (ag : Agrees instrs.lifting y) (run : Running y l.tid th)
    (pc : Thread.pc image th = some 0x401220) :
    ∃ p k, now = start ++ p ∧ OutsidePrefix l start p ∧ atPrefix l now = y.machine ∧
      TimersExpired x.machine.external k ∧ y.machine.external = k ∧
      AtPC l y.machine 0x401220 ∧ Reentry y.machine ∧
      reg y.machine .rsp = reg (atPrefix l entry) .rsp + 8 ∧
      reg y.machine .rbx = reg (atPrefix l entry) .rbx ∧
      reg y.machine .rbp = reg (atPrefix l entry) .rbp ∧
      reg y.machine .r12 = reg (atPrefix l entry) .r12 ∧
      reg y.machine .r13 = reg (atPrefix l entry) .r13 ∧
      reg y.machine .r14 = reg (atPrefix l entry) .r14 ∧
      reg y.machine .r15 = reg (atPrefix l entry) .r15 ∧
      Llama2c.word (argsOf (Machine.ThreadContext.capture y.machine)) 53 = Llama2c.word v 53 ∧
      (argsOf (Machine.ThreadContext.capture y.machine))[22] = v[22] ∧
      (argsOf (Machine.ThreadContext.capture y.machine))[39] = v[39] := by
  obtain ⟨⟨p, rfl, outside⟩, state, k, t, j, times, path, le, active, _⟩ := h
  have same := runningUnique run active.running
  subst same
  obtain ⟨kernel, _, reads⟩ := src.retimed times
  rcases Nat.lt_or_ge j 8 with lt | ge
  · exact ((epilogueInside kernel.filesApart path lt).2.2.1 pc).elim
  obtain rfl : j = 8 := by omega
  obtain ⟨w, rfl, wrsp, wrbx, wrbp, wr12, wr13, wr14, wr15, wfs, wdf, wmx⟩ := epilogueEnd reads path
  have ext : y.machine.external = k := active.relation.store.symm
  have gpr (i : Nat) (hi : i < 16) (mem : i ∈ ([3, 4, 5, 12, 13, 14, 15, 22, 39, 53] : List Nat)) :
      (Machine.ThreadContext.capture y.machine).GPR[i]'(by omega) =
        Llama2c.word w (i := i) (h := by unfold Reg.count; omega) := by
    exact (argsOf_get64 _ i hi).symm.trans (congrArg (Value.get 64) (backVal active i (by unfold Reg.count; omega) mem))
  have ripEq : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := ripOfPc ag run pc
  have atPC : AtPC l y.machine 0x401220 := by
    obtain ⟨task, found, user⟩ := run.user
    exact ⟨⟨start ++ p, outside.exhausted, state⟩, run.current, ⟨task, found, user⟩, ripEq⟩
  exact ⟨p, k, rfl, outside, state, times, ext, atPC, backReentry ag run ripEq,
    (gpr 4 (by decide) (by decide)).trans wrsp,
    (gpr 3 (by decide) (by decide)).trans wrbx,
    (gpr 5 (by decide) (by decide)).trans wrbp,
    (gpr 12 (by decide) (by decide)).trans wr12,
    (gpr 13 (by decide) (by decide)).trans wr13,
    (gpr 14 (by decide) (by decide)).trans wr14,
    (gpr 15 (by decide) (by decide)).trans wr15,
    (congrArg (Value.get 64) (backVal active 53 (by decide) (by decide))).trans wfs,
    (backVal active 22 (by decide) (by decide)).trans wdf,
    (backVal active 39 (by decide) (by decide)).trans wmx⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
