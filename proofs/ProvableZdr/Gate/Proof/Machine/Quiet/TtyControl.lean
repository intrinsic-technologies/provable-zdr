import ProvableZdr.Gate.Proof.Machine.Quiet.SignalDelivery
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch
import ProvableZdr.Gate.Proof.Machine.ProcessMemory
import ProvableZdr.Gate.Proof.Invariant.TimerGenerated

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private abbrev ttyTable (k : KernelData) := k.ttys

private theorem ttyTable_retarget (k : KernelData) (tid t mask) :
    ttyTable (k.retargetSignals tid t mask) = ttyTable k := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply (privconst% LinuxUserProofs.VM.ExitGroup LinuxUserProofs.VM.forIn_preserves)
      (fun (b : BitVec 64 × KernelData) => ttyTable b.2)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]; rfl
      · simp only [ite_eq_right wake]; rfl

theorem memory_ttys {k u : KernelData} (frame : Procs.MemoryFrame k u) : u.ttys = k.ttys := by
  cases frame
  rfl

private instance ttyControl (base : KernelData) : Signals.SignalControl (fun k => k.ttys = base.ttys) where
  copy run same := (memory_ttys (Procs.MemoryFrame.copy run)).trans same
  cow same := (memory_ttys (Procs.MemoryFrame.pages ..)).trans same
  growFor := by
    intro k t a n g same
    unfold Signal.Frame.growFor
    split <;> try exact same
    split <;> try exact same
    unfold StackGrowth.grow
    split <;> exact same
  modify _ _ same := same
  set _ _ same := same
  process _ _ same := same
  mask := by
    intro k tid mask same
    unfold KernelData.setSignalMask
    simp only [Id.run]
    split <;> try exact same
    split <;> first | exact same | exact (ttyTable_retarget k tid _ _).trans same

private theorem generated_ttys {k u} (frame : Files.GeneratedExternal k u) : u.ttys = k.ttys := by
  obtain ⟨_, change⟩ := frame.changes
  rcases change with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> rfl

private theorem fp_ttys (p : Machine.Platform) (base : KernelData) :
    Signals.SavedFp (fun k => k.ttys = base.ttys) p := by
  intro s u addr saved same
  letI : X86.Machine.Bindings := p.bindings
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate⟩
  unfold Signal.Frame.saveFpArea at saved
  cases run : (X86.Instructions.Operations.FXSAVE true s.DS addr 64).run s with
  | mk result next =>
    rw [run] at saved
    cases result with
    | ok v =>
      cases v
      cases saved
      have frame := Generated.generated_fp_frame p s u addr run
      exact (generated_ttys ⟨frame.changes, frame.cursor⟩).trans same
    | error reason => cases reason <;> contradiction

/-- The fatal path covers both signal-induced group exit and last-process teardown. -/
def FatalTtys : Prop := ∀ base : KernelData, Signals.FatalView (fun k => k.ttys = base.ttys)

theorem deliver_ttys (fatal : FatalTtys) {p : Machine.Platform} {s u : KernelState}
    {tid es intr g out} (ran : Engine.deliverSignals p s tid es intr g = .next u out) :
    u.external.ttys = s.external.ttys := by
  have post := Signals.deliverSignals (s := s) (I := fun k => k.ttys = s.external.ttys) rfl
    (fp_ttys p s.external) (fatal s.external) tid es intr g
  rw [ran] at post
  exact post

theorem enterHandler_ttys (fatal : FatalTtys) {p : Machine.Platform} {s u : KernelState}
    {tid sig act info es out} (ran : Engine.enterHandler p s tid sig act info es = .next u out) :
    u.external.ttys = s.external.ttys := by
  have post := Signals.enterHandlerGrowing (s := s) (I := fun k => k.ttys = s.external.ttys) rfl
    (fp_ttys p s.external) (fatal s.external) tid sig act info es {}
  change (Engine.enterHandlerGrowing p s tid sig act info es {}).1 = _ at ran
  rw [ran] at post
  exact post

theorem beginThread_ttys (k : KernelData) (tid task status pf) :
    (Syscalls.Exit.beginThread k tid task status pf).ttys = k.ttys := by
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · rfl
  · have same := ttyTable_retarget k tid task (~~~task.blockedSignals)
    repeat first | exact same | split

/-- Every instruction attempt, including the page-copy and stack-growth retries, keeps the ttys. -/
theorem attempt_ttys {s u : KernelState} {tid} (i : StepInputs) (owner : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s owner i = .completed u ∨ Attempt.run P s owner i = .syscall u ∨
      ∃ trap, Attempt.run P s owner i = .trap trap u) : u.external.ttys = s.external.ttys := by
  apply Files.attempt_relation (fun k v => v.ttys = k.ttys) (fun a b => b.trans a)
    (fun s u stamp fault step => generated_ttys (FrameProofs.generatedPlatformFrame s u stamp fault step)) _ _ i owner ran
  · intro k u tid trap repair
    unfold Attempt.repairWrite? at repair
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repair
    obtain ⟨_, _, task, _, _, _, _, _, next, copy, rfl⟩ := repair
    change next.ttys = k.ttys
    exact memory_ttys (Procs.MemoryFrame.page copy)
  · intro k u tid trap failed grown
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some grown
    unfold StackGrowth.grow
    split <;> rfl

/-- Once fatal teardown has been framed, all signal dispositions are covered for both decisions. -/
theorem run_ttys (fatal : FatalTtys)
    {s u : KernelState} {i es} (step : Engine.step P s (.run i) = .next u es) :
    TtyKept s.external u.external := by
  apply TtyKept.of_ttys
  obtain plain | ⟨_, _, after, trap, ref, _, _, _, _, h, delivered⟩ := Files.run_relation_or_trapped
    (fun k v => v.ttys = k.ttys) (fun input owner => attempt_ttys input owner) (fun _ _ h => h) step
  · exact plain
  · have post := Signals.trapped h (fp_ttys P s.external) (fatal s.external) ref trap i.failingFrameGrowths
    rw [delivered] at post
    exact post

theorem schedule_ttys (fatal : FatalTtys)
    {s u : KernelState} {tid es} (step : Engine.step P s (.schedule tid) = .next u es) :
    TtyKept s.external u.external := by
  apply TtyKept.of_ttys
  have endTtys {k : KernelData} (ending : KernelFrame.SwitchEnd s.external k) : k.ttys = s.external.ttys := by
    cases ending with
    | switched h =>
      have field := congrArg KernelData.ttys h.fields
      exact field
    | @delivered v _ p tid events out intr h run =>
      have field := congrArg KernelData.ttys h.fields
      have post := Signals.deliverSignals (s := v) (I := fun k => k.ttys = s.external.ttys) field
        (fp_ttys p s.external) (fatal s.external) tid events intr {}
      rw [run] at post
      exact post
    | @killed v _ pid status events h run sel =>
      have field := congrArg KernelData.ttys h.fields
      have post := fatal s.external v pid status [] false field
      rw [run] at post
      exact post
  exact endTtys (KernelFrame.switch_end step)

end ProvableZdr.Gate.Proof.Quiet
