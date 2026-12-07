import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDiagnosticTypes
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointShutdownWords

/-! The four call instructions that enter musl exit from the checkpoint reader. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open Musl.Stdio Llama2c.Calls Mallocng Llama2c.Main.Exit ProvableZdr.Llama2c.RunState.Machine

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-- A reader block ending in a direct call to `exit(1)`, with the return PC
    that the call pushes on the native stack. -/
inductive ReaderExitCall : Nat → Body KernelData → Ptr → Prop where
  | shortRead : ReaderExitCall 24 (Fn.read_checkpoint.b24 place_read_checkpoint) 0x40210c
  | failedFopen : ReaderExitCall 26 (Fn.read_checkpoint.b26 place_read_checkpoint) 0x40212c
  | failedMmap : ReaderExitCall 28 (Fn.read_checkpoint.b28 place_read_checkpoint) 0x402151
  | failedReopen : ReaderExitCall 30 (Fn.read_checkpoint.b30 place_read_checkpoint) 0x402176

private theorem ReaderExitCall.edge {b body pc} (site : ReaderExitCall b body pc)
    (v : Regs) (k : KernelData) (outer : List (Frame KernelData))
    (write : Writable code k (word v 4 - 8) 8) :
    ∃ w u, Thread.enterFn image "exit" w (memStore k (word v 4 - 8) pc)
        (frames (b+1) pc outer) = some u ∧
      word w 7 = 1 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [4,7] v w ∧
      Span 2 (ReadCheckpoint.block b body v k outer) u := by
  have call : ∃ w, (ReadCheckpoint.block b body v k outer).blockStep image =
      .ofOption (Thread.enterFn image "exit" w (memStore k (word v 4 - 8) pc)
        (frames (b+1) pc outer)) ∧
      word w 7 = 1 ∧ word w 4 = word v 4 - 8 ∧ RegistersKeptBut [4,7] v w := by
    cases site
    · exact exit24Call v k outer write
    · exact exit26Call v k outer write
    · exact exit28Call v k outer write
    · exact exit30Call v k outer write
  obtain ⟨w, step, status, sp, kept⟩ := call
  obtain ⟨u, enter⟩ : ∃ u, Thread.enterFn image "exit" w (memStore k (word v 4 - 8) pc)
      (frames (b+1) pc outer) = some u := by
    rw [Thread.enterFn_of_func Llama2c.Exit.func_exit]
    exact ⟨_, rfl⟩
  rw [enter] at step
  refine ⟨w, u, enter, status, sp, kept, ?_⟩
  cases site
  · exact (siteB24.checked ReadCheckpoint.lookup rfl).edge ReadCheckpoint.lookup (by decide) step
  · exact (siteB26.checked ReadCheckpoint.lookup rfl).edge ReadCheckpoint.lookup (by decide) step
  · exact (siteB28.checked ReadCheckpoint.lookup rfl).edge ReadCheckpoint.lookup (by decide) step
  · exact (siteB30.checked ReadCheckpoint.lookup rfl).edge ReadCheckpoint.lookup (by decide) step

/-- Run the actual reader call, libc cleanup, and `exit_group(1)`. The FILE
    table can be empty or contain the consumed checkpoint FILE. -/
theorem checkpointExitOfTravel {l : Launch} {b body pc} (site : ReaderExitCall b body pc)
    (words : ShutdownWords l)
    {v : Regs} {k : KernelData} {outer : List (Frame KernelData)}
    {x : LinuxUserProofs.VM.State image} {files : List OpenFileSlot}
    (reached : Reached l x.machine) (common : DiagnosticCommon v x.machine.external)
    (table : ExitFileTable files x.machine.external)
    (separate : ∀ f ∈ files, ∀ z ∈ [(0x417328, 4), (Crt.Dtor.completed, 1),
        ((word v 4 - 8) - BitVec.ofNat 64 1024, 1032)], NumDisjoint z (f.ptr, Musl.Stdio.fileBytes))
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (ReadCheckpoint.block b body v k outer))
    (travel : TravelReady l x.machine) (pipes : PipeFrame l x.machine) :
    TerminalGame l x (165 + armedCount x.machine.external) := by
  have hk : k = x.machine.external := by
    obtain ⟨task, hit, phase⟩ := run.user
    exact ((ag.tasks l.tid _ run.position).user hit phase).2.2.2.2.2
  subst hk
  obtain ⟨above, win, top⟩ := common.window
  obtain ⟨w, u, enter, status, sp, kept, span⟩ := site.edge v x.machine.external outer common.push
  let pushed := memStore x.machine.external (word v 4 - 8) pc
  let exitFrames := frames (b+1) pc outer
  have dlo : 0x419000 ≤ (word v 4 - 8).toNat := by have := common.floor; omega
  have dhi : (word v 4 - 8).toNat + 8 ≤ Memory.userLimit := by have := win.high; omega
  have at1024 : ((word v 4 - 8) - BitVec.ofNat 64 1024).toNat = (word v 4 - 8).toNat - 1024 :=
    win.at_ (k := 1024) (by decide)
  have slotWithin : Within (word v 4 - 8, 8) ((word v 4 - 8) - BitVec.ofNat 64 1024, 1032) := by
    change ((word v 4 - 8) - BitVec.ofNat 64 1024).toNat ≤ (word v 4 - 8).toNat ∧
      (word v 4 - 8).toNat + 8 ≤ ((word v 4 - 8) - BitVec.ofNat 64 1024).toNat + 1032
    rw [at1024]; have := win.low; omega
  have pushAway : ∀ f ∈ files,
      NumDisjoint (word v 4 - 8, 8) (f.ptr, Musl.Stdio.fileBytes) := by
    intro f hf
    exact NumDisjoint.within slotWithin ⟨Nat.le_refl _, Nat.le_refl _⟩ (separate f hf _ (by simp))
  have tabPush : ExitFileTable files pushed :=
    exitFileTableAfterHighStore table win.injective dlo dhi pushAway
  obtain ⟨readsPush, tidPush, spPush⟩ :=
    checkpointExitWordsAfterCall words span enter reached ag run
  have tlsPush : Readable pushed 0x418078 8 ∧ memLoad pushed 0x418078 64 = 0x418078 :=
    ⟨(KeptBytes.store _ _ _).readable common.tls.1,
     (loadAfterHighStore win.injective (by decide) dlo dhi).trans common.tls.2⟩
  have fsW : word w 53 = 0x418078 :=
    (congrArg (Value.get 64) (kept.get 53 (by decide) (by decide))).trans common.fs
  apply messageSpanGame (suffix := 163) span (fun _ => True)
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) _
    ag run travel pipes trivial
  intro y ay running vr pp _ times
  rw [Thread.enterFn_store enter] at times
  let caller : Call := ⟨w, y.machine.external⟩
  have actualEnter : Thread.enterFn image "exit" caller.args caller.mem exitFrames =
      some (u.withStore y.machine.external) := by
    obtain ⟨F, body, fn, hb, rfl⟩ := Thread.enterFn_eq_some enter
    rw [Thread.enterFn_of_func fn]
    exact Thread.enter_of_blocks fn hb _ _ _
  have view : Memory.space caller.mem = Memory.space x.machine.external :=
    (congrArg (·.getD {}) times.memory.1).trans (KeptBytes.store _ _ _).space
  have winY : Window caller.mem caller.rsp 2208 above := by
    change Window y.machine.external (word w 4) 2208 above
    rw [sp]
    exact win.of_space view
  have bottomY : 0x419000 ≤ caller.rsp.toNat - 2208 := by
    change 0x419000 ≤ (word w 4).toNat - 2208
    rw [sp]; exact common.floor
  have tlsY : Readable caller.mem 0x418078 8 ∧ memLoad caller.mem 0x418078 64 = 0x418078 :=
    ⟨Musl.Stdio.Exit.readableOfSpace (congrArg (·.getD {}) times.memory.1) tlsPush.1,
     (Musl.memLoad_of_memory times.memory.1 times.memory.2.1 _ _).trans tlsPush.2⟩
  have tidY : memLoad caller.mem 0x4180a8 32 = BitVec.ofNat 32 l.tid.val :=
    (Musl.memLoad_of_memory times.memory.1 times.memory.2.1 _ _).trans tidPush
  have spaceY : ∃ sp0, caller.mem.currentSpace? = some sp0 := by
    obtain ⟨sp0, hsp0⟩ := spPush
    exact ⟨sp0, times.memory.1.trans hsp0⟩
  have sepY : ∀ f ∈ files,
      ∀ z ∈ [(0x417328, 4), (Crt.Dtor.completed, 1), exitStack caller],
        NumDisjoint z (f.ptr, Musl.Stdio.fileBytes) := by
    intro f hf z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact separate f hf _ (by simp)
    · exact separate f hf _ (by simp)
    · have sub : Within (exitStack caller) ((word v 4 - 8) - BitVec.ofNat 64 1024, 1032) := by
        unfold exitStack Call.rsp
        rw [sp]
        exact ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 1024 ≤ 1032) _⟩
      exact NumDisjoint.within sub ⟨Nat.le_refl _, Nat.le_refl _⟩ (separate f hf _ (by simp))
  exact terminalExitFromCall actualEnter status (exitFileTableAfterTimers tabPush times)
    winY bottomY fsW tlsY sepY (exitReadsAfterTimers readsPush times) tidY spaceY ay running vr pp

theorem checkpointExitTerminal {l : Launch} {b body pc} (site : ReaderExitCall b body pc)
    (words : ShutdownWords l)
    {v : Regs} {k : KernelData} {outer : List (Frame KernelData)}
    {x : LinuxUserProofs.VM.State image} {files : List OpenFileSlot}
    (reached : Reached l x.machine) (common : DiagnosticCommon v x.machine.external)
    (table : ExitFileTable files x.machine.external)
    (separate : ∀ f ∈ files, ∀ z ∈ [(0x417328, 4), (Crt.Dtor.completed, 1),
        ((word v 4 - 8) - BitVec.ofNat 64 1024, 1032)], NumDisjoint z (f.ptr, Musl.Stdio.fileBytes))
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (ReadCheckpoint.block b body v k outer))
    (only : OnlyTask x.machine l.tid)
    (safe : Safe l.initial x.machine l.tid l.ports)
    (pipes : PipeFrame l x.machine) (kf : KernelFacts l x.machine) :
    TerminalGame l x (165 + armedCount x.machine.external) :=
  checkpointExitOfTravel site words reached common table separate ag run (travelReadyOfKernel safe only kf) pipes

/-- Framed-to-cut + expiry-continuation export for `read_checkpoint` block `b24`. -/
theorem checkpointB24Exit {l : Launch} (words : ShutdownWords l) (device : PipeDevice l)
    {v : Regs} {k : KernelData} {ds : List Decision} {x : LinuxUserProofs.VM.State image}
    {fp : Ptr} {base : Nat} (fit : 165 ≤ base)
    (common : DiagnosticCommon v x.machine.external)
    (table : ExitFileTable [⟨fp, .checkpoint⟩] x.machine.external)
    (separate : ∀ z ∈ [(0x417328, 4), (Crt.Dtor.completed, 1),
        ((word v 4 - 8) - BitVec.ofNat 64 1024, 1032)],
      NumDisjoint z (fp, Musl.Stdio.fileBytes))
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine)
    (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (ReadCheckpoint.block 24 (Fn.read_checkpoint.b24 place_read_checkpoint) v k []))
    (only : OnlyTask x.machine l.tid)
    (phys : Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine)
    (kf : KernelFacts l x.machine) :
    let D := base + armedCount l.initial.external
    (IndexedToCut l .weights (Here Concrete.carry l .weights) ds x.machine
        (D + armedCount l.initial.external) ∧
      ∃ F : CallerFrame l instrs (Here Concrete.carry l .weights),
        F.holds x ∧ F.expiryBudget ≤ D + armedCount l.initial.external) ∧
    ExpiryContinuation l (Here Concrete.carry l .weights) x.machine
      (D + armedCount x.machine.external) :=
  terminalGameToFramedToCut device
    (checkpointExitTerminal .shortRead words ⟨ds, ex, atX⟩ common table (by
      intro f hf
      obtain rfl := List.mem_singleton.mp hf
      exact separate) ag run only phys.1 phys.2 kf)
    atX kf.armedBound fit

end ProvableZdr.Llama2c.ReadCheckpoint
