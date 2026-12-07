import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeExit
import ProvableZdr.Gate.Proof.Machine.Quiet.TtyControl

/-! # Signal delivery, instructions and scheduling keep the pipe bytes

A copy of `TtyControl` for `PipeKept`: the signal-control instance, the fatal
view (`PipeExit.fatal`), signal delivery and handler entry, then the `run` and `schedule`
decisions. An instruction keeps the pipe table exactly. -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem memory_pipes {k u : KernelData} (frame : Procs.MemoryFrame k u) : u.pipes = k.pipes := by
  cases frame
  rfl

instance pipeControl (base : KernelData) : Signals.SignalControl (fun k => PipeKept base k) where
  copy run same := same.trans (PipeKept.same (memory_pipes (Procs.MemoryFrame.copy run)))
  cow same := same.trans (PipeKept.same (memory_pipes (Procs.MemoryFrame.pages ..)))
  growFor := by
    intro k t a n g same
    unfold Signal.Frame.growFor
    split <;> try exact same
    split <;> try exact same
    unfold StackGrowth.grow
    split
    · exact same
    · exact same.trans (PipeKept.same rfl)
  modify _ _ same := same.trans (PipeKept.same rfl)
  set _ _ same := same.trans (PipeKept.same rfl)
  process _ _ same := same.trans (PipeKept.same rfl)
  mask _ _ same := same.trans (PipeKept.setSignalMask _ _ _)

theorem generated_pipes {k u} (frame : Files.GeneratedExternal k u) : u.pipes = k.pipes := by
  obtain ⟨_, change⟩ := frame.changes
  rcases change with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> rfl

theorem fp_pipes (p : Machine.Platform) (base : KernelData) :
    Signals.SavedFp (fun k => PipeKept base k) p := by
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
      exact same.trans (PipeKept.same (generated_pipes ⟨frame.changes, frame.cursor⟩))
    | error reason => cases reason <;> contradiction

/-- The fatal path covers both signal-induced group exit and last-process teardown. -/
def FatalPipes : Prop := ∀ base : KernelData, Signals.FatalView (fun k => PipeKept base k)

theorem fatalPipes : FatalPipes := by
  intro base s pid status es forced old
  rw [Files.fatal_delivery_eq]
  let first := if forced then s.external.clearUnkillable pid else s.external
  have safe : PipeKept base first := by
    unfold first KernelData.clearUnkillable
    repeat first | exact old | exact old.trans (PipeKept.same rfl) | split
  change Signals.ViewPost _ (match Syscalls.runOutcome first [] (Syscalls.Exit.fatal pid status) with
    | .ok r => .next {s with external := r.kernel} (es ++ r.events)
    | .error stop => .ofStop .unsupportedForm stop)
  cases accepted : Syscalls.runOutcome first [] (Syscalls.Exit.fatal pid status) with
  | error stop => cases stop <;> trivial
  | ok r =>
    obtain ⟨c, body, kernel⟩ := Walk.runOutcome_ok accepted
    change PipeKept base r.kernel
    rw [kernel]
    exact PipeExit.fatal base pid status (ctx := {kernel := first, answers := [], cpu := {}}) safe body

theorem deliver_pipes {p : Machine.Platform} {s u : KernelState}
    {tid es intr g out} (ran : Engine.deliverSignals p s tid es intr g = .next u out) :
    PipeKept s.external u.external := by
  have post := Signals.deliverSignals (s := s) (I := fun k => PipeKept s.external k) (PipeKept.refl _)
    (fp_pipes p s.external) (fatalPipes s.external) tid es intr g
  rw [ran] at post
  exact post

theorem enterHandler_pipes {p : Machine.Platform} {s u : KernelState}
    {tid sig act info es out} (ran : Engine.enterHandler p s tid sig act info es = .next u out) :
    PipeKept s.external u.external := by
  have post := Signals.enterHandlerGrowing (s := s) (I := fun k => PipeKept s.external k) (PipeKept.refl _)
    (fp_pipes p s.external) (fatalPipes s.external) tid sig act info es {}
  change (Engine.enterHandlerGrowing p s tid sig act info es {}).1 = _ at ran
  rw [ran] at post
  exact post

/-- Every instruction attempt, including the page-copy and stack-growth retries, keeps the pipes. -/
theorem attempt_pipes {s u : KernelState} {tid} (i : StepInputs) (owner : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s owner i = .completed u ∨ Attempt.run P s owner i = .syscall u ∨
      ∃ trap, Attempt.run P s owner i = .trap trap u) : u.external.pipes = s.external.pipes := by
  apply Files.attempt_relation (fun k v => v.pipes = k.pipes) (fun a b => b.trans a)
    (fun s u stamp fault step => generated_pipes (FrameProofs.generatedPlatformFrame s u stamp fault step)) _ _ i owner ran
  · intro k u tid trap repair
    unfold Attempt.repairWrite? at repair
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repair
    obtain ⟨_, _, task, _, _, _, _, _, next, copy, rfl⟩ := repair
    change next.pipes = k.pipes
    exact memory_pipes (Procs.MemoryFrame.page copy)
  · intro k u tid trap failed grown
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some grown
    unfold StackGrowth.grow
    split <;> rfl

theorem run_pipes {s u : KernelState} {i es} (step : Engine.step P s (.run i) = .next u es) :
    PipeKept s.external u.external := by
  obtain plain | ⟨_, _, after, trap, ref, _, _, _, _, h, delivered⟩ := Files.run_relation_or_trapped
    (fun k v => v.pipes = k.pipes) (fun input owner => attempt_pipes input owner) (fun _ _ h => h) step
  · exact PipeKept.same plain
  · have post := Signals.trapped (I := fun k => PipeKept s.external k) (PipeKept.same h)
      (fp_pipes P s.external) (fatalPipes s.external) ref trap i.failingFrameGrowths
    rw [delivered] at post
    exact post

theorem schedule_pipes {s u : KernelState} {tid es} (step : Engine.step P s (.schedule tid) = .next u es) :
    PipeKept s.external u.external := by
  have endPipes {k : KernelData} (ending : KernelFrame.SwitchEnd s.external k) : PipeKept s.external k := by
    cases ending with
    | switched h =>
      have e : k.pipes = s.external.pipes := (congrArg (fun x : KernelData => x.pipes) h.fields).trans rfl
      exact PipeKept.same e
    | @delivered v _ p tid events out intr h run =>
      have e : v.external.pipes = s.external.pipes := (congrArg (fun x : KernelData => x.pipes) h.fields).trans rfl
      have field := PipeKept.same e
      have post := Signals.deliverSignals (s := v) (I := fun k => PipeKept s.external k) field
        (fp_pipes p s.external) (fatalPipes s.external) tid events intr {}
      rw [run] at post
      exact post
    | @killed v _ pid status events h run sel =>
      have e : v.external.pipes = s.external.pipes := (congrArg (fun x : KernelData => x.pipes) h.fields).trans rfl
      have field := PipeKept.same e
      have post := fatalPipes s.external v pid status [] false field
      rw [run] at post
      exact post
  exact endPipes (KernelFrame.switch_end step)

end ProvableZdr.Gate.Proof.Quiet.Handlers
