import ProvableZdr.Gate.Proof.Sub.IoRetry.GrewOwn
import ProvableZdr.Gate.Proof.Machine.ProcessExitMemory
import ProvableZdr.Gate.LinuxLemmas.UserMemory

namespace ProvableZdr.Gate.Proof.KernelFrame.ExitCleanupGrowth
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Sub.IoRetry.GrewWalk

/-- Cleanup's copy operations retain the selected task's address space. Gate
waits exclude futex waiters, so a wake also keeps that task's row. -/
private structure Caller (sid : AddressSpaceId) (k : KernelData) : Prop where
  space : ∀ t, k.currentTask? = some t → t.space = sid
  waits : GateWaits k

private theorem Caller.memory {sid k u} (old : Caller sid k) (frame : Procs.MemoryFrame k u) : Caller sid u := by
  cases frame
  exact ⟨old.space, old.waits.of_tasks rfl⟩

private abbrev Acts (sid : AddressSpaceId) {α} (op : SysM α) := Own sid (Caller sid) op

private theorem reads (sid : AddressSpaceId) (addr : BitVec 64) (n : Nat) : Acts sid (readUserBytes addr n) := by
  unfold readUserBytes
  repeat' first | with_reducible apply Own.access (fun h => h.space) | with_reducible apply Own.space | own_packet

private theorem write (sid : AddressSpaceId) (addr : BitVec 64) (v : BitVec 32) : Acts sid (writeUser32 addr v) := by
  have fail (a n) : Acts sid (failStore a n) :=
    Own.changed _ (fun k h => h.memory (.failedStore k _ _))
  have copied {k next : KernelData} (h : Caller sid k) {bytes : List UInt8} {addr n : Nat}
      (got : (if AddressSpace.isUserRange addr n then k.copyToUser addr bytes else none) = some next) :
      Caller sid next := by
    split at got
    · exact h.memory (.copy got)
    · contradiction
  unfold writeUser32; unfold_writeUserScalar
  repeat' first
    | with_reducible apply Own.access (fun h => h.space)
    | with_reducible apply fail
    | (apply Own.put; exact copied (by assumption) (by assumption))
    | (with_reducible apply Own.inspect; intro c old)
    | own_packet

private theorem wake_no_growth (addr : BitVec 64) : Files.NoGrowth (Futex.wakeAt addr) := by
  have set (k : KernelData) : Files.NoGrowth (setKernel k) := by rintro _ _ _ _ _ ⟨⟩
  have edit (f : KernelData → KernelData) : Files.NoGrowth (modifyKernel f) := by rintro _ _ _ _ _ ⟨⟩
  have task : Files.NoGrowth getCurrentTask := by
    unfold getCurrentTask
    exact Files.NoGrowth.bind Files.NoGrowth.get (fun c => by cases c.kernel.currentTask? <;>
      first | apply Files.NoGrowth.invariant | apply Files.NoGrowth.pure)
  have choiceFrom (ids : List Tid) (count : Nat) : ∀ remaining selected distinct waiting full,
      Files.NoGrowth ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.WaiterChoice.readFrom)
        ids count remaining selected distinct waiting full) := by
    intro remaining
    induction remaining with
    | zero =>
      intro selected distinct waiting full
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.WaiterChoice.readFrom))))
      try dsimp only
      exact Files.NoGrowth.pure _
    | succ remaining ih =>
      intro selected distinct waiting full
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.WaiterChoice.readFrom))))
      try dsimp only
      refine Files.NoGrowth.bind Files.NoGrowth.answer (fun _ => ?_)
      repeat' first | exact ih _ _ _ _ | exact Files.NoGrowth.invalid | with_reducible apply Files.NoGrowth.pure
                    | (try dsimp only) <;> split
  have wake (key count bits) : Files.NoGrowth (Futex.wake key count bits) := by
    unfold Futex.wake
    repeat' first | exact Files.NoGrowth.get
                  | (unfold Futex.WaiterChoice.read; exact choiceFrom _ _ _ _ _ _ _)
                  | with_reducible apply edit | with_reducible apply Files.NoGrowth.pure
                  | with_reducible refine Files.NoGrowth.bind ?_ (fun _ => ?_) | (try dsimp only) <;> split
  have kernelWake : Files.NoGrowth Futex.KernelWakeChoice.read := by
    unfold Futex.KernelWakeChoice.read
    repeat' first | exact Files.NoGrowth.answer | exact Files.NoGrowth.invalid
                  | with_reducible apply Files.NoGrowth.pure
                  | with_reducible refine Files.NoGrowth.bind ?_ (fun _ => ?_) | (try dsimp only) <;> split
  have backing (sp : AddressSpace) (a : BitVec 64) : Files.NoGrowth
      ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.checkBacking) sp a) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.checkBacking))))
    repeat' first | exact Files.NoGrowth.get | with_reducible apply Files.NoGrowth.pure
                  | with_reducible apply Files.NoGrowth.gap
                  | with_reducible refine Files.NoGrowth.bind ?_ (fun _ => ?_) | (try dsimp only) <;> split
  unfold Futex.wakeAt
  repeat' first | exact Files.NoGrowth.get | with_reducible apply Files.NoGrowth.pure
                | with_reducible apply Files.NoGrowth.answer | with_reducible apply Files.NoGrowth.invalid
                | with_reducible apply set | with_reducible apply wake | with_reducible apply backing
                | with_reducible exact task | with_reducible exact kernelWake
                | with_reducible refine Files.NoGrowth.bind ?_ (fun _ => ?_) | (try dsimp only) <;> split

private theorem wakeAt (sid : AddressSpaceId) (addr : BitVec 64) : Acts sid (Futex.wakeAt addr) := by
  refine Own.of_noGrowth ?_ (wake_no_growth addr)
  intro c last v h ran
  exact h.memory (Procs.MemoryFrame.of_stores ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitMemory
    ProvableZdr.Gate.Proof.Procs.MemoryFrame.wakeAt) h.waits addr (.refl _) ran))

private theorem read32 (sid : AddressSpaceId) (addr : BitVec 64) : Acts sid (readUser32 addr) :=
  Own.bind (reads sid addr 4) (fun _ => Own.ret _)
private theorem read64 (sid : AddressSpaceId) (addr : BitVec 64) : Acts sid (readUser64 addr) :=
  Own.bind (reads sid addr 8) (fun _ => Own.ret _)

local macro "cleanup_copy" : tactic => `(tactic| first
  | with_reducible apply wakeAt | with_reducible apply read32 | with_reducible apply read64
  | with_reducible apply write | own_packet)

private theorem death (sid : AddressSpaceId) (caller addr pi pending) : Acts sid
    ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath) caller addr pi pending) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.handleDeath))))
  repeat' cleanup_copy

private theorem walk (sid : AddressSpaceId) (caller head offset pending fuel tagged) : Acts sid
    ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk) caller head offset pending fuel tagged) := by
  induction fuel generalizing tagged with
  | zero => exact Own.ret _
  | succ fuel ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
    repeat' first | with_reducible apply ih | with_reducible apply death | cleanup_copy

private theorem cleanup (sid : AddressSpaceId) (tid t shared) : Acts sid (Exit.cleanup tid t shared) := by
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first | with_reducible apply walk | with_reducible apply death | cleanup_copy

/-- A failing child-TID store or robust cleanup requests growth in the selected
task's own space, including after intermediate memory writes and futex wakes. -/
theorem owner {c : Context} {tid : Tid} {t : Task} {sid start count rem}
    (waits : GateWaits c.kernel) (cur : c.kernel.current = some tid) (row : c.kernel.task? tid = some t)
    (fault : (∃ a v, (writeUser32 a v).run c = .error (.input (.grewStack sid start count rem))) ∨
      (∃ shared, (Exit.cleanup tid t shared).run c = .error (.input (.grewStack sid start count rem)))) :
    sid = t.space.val := by
  have h : Caller t.space c.kernel := ⟨fun x active => by
    have eq : x = t := Option.some.inj (active.symm.trans (by simp [KernelData.currentTask?, cur, row]))
    exact eq ▸ rfl, waits⟩
  rcases fault with ⟨a, v, failed⟩ | ⟨shared, failed⟩
  · exact (write _ a v).grew h failed
  · exact (cleanup _ tid t shared).grew h failed

end ProvableZdr.Gate.Proof.KernelFrame.ExitCleanupGrowth
