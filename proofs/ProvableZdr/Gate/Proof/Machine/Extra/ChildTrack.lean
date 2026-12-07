import ProvableZdr.Gate.Proof.Machine.ExtraDefs
import ProvableZdr.Gate.Proof.Machine.EngineReadRequest

/-! # The selected child's fork and accepted execution prefix

The concrete rules constrain the setup, reporter, engine and exit phases, including a
suspended reporter's syscall and pipe iterator.
-/

namespace ProvableZdr.Gate.Proof.Extra
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The setup of the header read in `gate_main`: `0x400b5d` clears the header word, `0x400b66`
copies RBX (= RSP + 8, from `0x400a32`) into R12, `0x400b69` sets R13 := 8, `0x400b6f` is the nop
before the guarded read at `0x400b70`. -/
def headerPcs : List Nat := [0x400b5d, 0x400b66, 0x400b69, 0x400b6f]

def HeaderNoChild (h : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ headerPcs →
    outstandingChild h = none

namespace ChildTrack

structure AttemptChannels where
  attempt : Nat
  request : ByteArray
  weights : ByteArray
  input : PipeId
  output : PipeId
  status : PipeId
  statusFd : Nat

def RootCwd (s : KernelState) (t : Tid) : Prop :=
  ∃ task fs, s.external.task? t = some task ∧
    s.external.fsContext? task.fsContext = some fs ∧ fs.currentDirectory = 0

/-- One preparation and one successful fork identify the incarnation and all three pipes. -/
def Birth (pre : List Edge) (f : Edge) (t : Tid) (p : AttemptChannels) : Prop :=
  let h := pre ++ [f]
  outstandingChild pre = none ∧ 1 < t.val ∧
  (∃ args, f.call = some ⟨pid1, 57, args, some (Int.ofNat t.val)⟩) ∧
  (∃ call : KernelData.PendingSyscall f.before.external pid1,
    f.before.external.pendingSyscall? pid1 = some call ∧
    Engine.syscallNumber call.entry.context = 57 ∧
    ∃ task, f.after.external.task? t = some task ∧ task.phase = .parked (call.entry.complete 0)) ∧
  (∃ q, (monAt installed h).active = some p.attempt ∧
    (monAt installed h).attempts[p.attempt]? = some q ∧ q.child = some t ∧
    q.pipes[0]? = some p.input ∧ q.pipes[1]? = some p.output ∧ q.pipes[2]? = some p.status) ∧
  ChildFds.ForkRequest h p.attempt p.request p.weights ∧
  p.input ≠ p.output ∧ p.status ≠ p.input ∧ p.status ≠ p.output ∧
  RootCwd f.after t ∧
  descriptorFile? f.after t 2 = some (Llama2c.pipeFile p.input 0) ∧
  descriptorFile? f.after t 5 = some (Llama2c.pipeFile p.output 1) ∧
  descriptorFile? f.after t p.statusFd = some (Llama2c.pipeFile p.status 1) ∧
  Extra.taskBytes f.after t 0x451094 (Extra.leBytes 4 p.statusFd) ∧
  f.after.external.pipeHasWriter p.input = false ∧ f.after.external.pipeHasReader p.output = true ∧
  Llama2c.pipeBytes f.after p.input = (lines p.request).toList ∧
  Llama2c.pipeBytes f.after p.output = [] ∧ Llama2c.pipeBytes f.after p.status = [] ∧
  ∃ row, f.after.external.pipe? p.input = some row ∧ row.buffers.length ≤ 1

inductive Phase where
  | setup (completed : Fin 4)
  | reporter (completed : Fin 4)
  | engine | engineExit | loaderDeath | killed | reporterExit | retired

/-- Keep the identities from this fork when the child's table is duplicated or projected. -/
def SetupRow (s : KernelState) (t : Tid) (p : AttemptChannels) (j : Fin 4) : Prop :=
  ∀ r, Extra.taskResume? s t = some r →
    Extra.SetupTable s t j.val ∧ Extra.ArmPosition s t j.val r ∧ RootCwd s t ∧
    descriptorFile? s t (if j.val = 0 then 2 else 0) = some (Llama2c.pipeFile p.input 0) ∧
    descriptorFile? s t 5 = some (Llama2c.pipeFile p.output 1) ∧
    descriptorFile? s t p.statusFd = some (Llama2c.pipeFile p.status 1) ∧
    Extra.descriptorCloexec s t p.statusFd = some true

def ReporterLoad (s : KernelState) (t : Tid) (p : AttemptChannels) : Prop :=
  ∀ r, Extra.taskResume? s t = some r → r.pending = false → r.pc = 0x405db1 →
    (r.ctx.get .rbx).toNat = 0x44e040 ∧ Extra.taskBytes s t 0x451094 (Extra.leBytes 4 p.statusFd)

/-- The two tables to implement. A row describes the actual task phase, register/byte facts,
    descriptor and fs lookups. An edge identifies a measured instruction, syscall outcome,
    signal, retirement, or peer frame and its observed effects on the three channels. -/
structure Rules where
  row : Tid → AttemptChannels → Phase → KernelState → Prop
  edge : Tid → AttemptChannels → Phase → Edge → Phase → Prop

def Holds (rules : Rules) (t : Tid) (p : AttemptChannels) (phase : Phase) (s : KernelState) : Prop :=
  rules.row t p phase s ∧
  match phase with
  | .setup j => SetupRow s t p j
  | .reporter j => SetupRow s t p j ∧ ReporterLoad s t p
  | .engine => childExecutable s t = some 4
  | .engineExit | .loaderDeath | .killed | .reporterExit => Extra.taskResume? s t = none
  | .retired => s.external.task? t = none

inductive Walk (rules : Rules) (t : Tid) (p : AttemptChannels) (start : KernelState) :
    List Edge → Phase → KernelState → Prop where
  | born : Holds rules t p (.setup 0) start → Walk rules t p start [] (.setup 0) start
  | step {tail a b e} : Walk rules t p start tail a e.before →
      Engine.step P e.before e.decision = .next e.after e.events →
      rules.edge t p a e b → Holds rules t p b e.after →
      Walk rules t p start (tail ++ [e]) b e.after

end ChildTrack

open ChildTrack in
def ChildTrack (rules : Rules) (h : List Edge) (s : KernelState) : Prop :=
  HeaderNoChild h s ∧
  ∀ t, outstandingChild h = some t → ∃ pre f tail p ph,
    h = pre ++ f :: tail ∧ Birth pre f t p ∧
    (∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some t) ∧
    Walk rules t p f.after tail ph s

namespace ChildTrack

/-- The measured write installs a scalar wait only when its one-byte buffer
has made no progress. A retry that blocks again has the same remaining byte. -/
def BlockedAt (s : KernelState) (t : Tid) (p : AttemptChannels) : Prop :=
  ∀ task entry wait, s.external.task? t = some task → task.phase = .blocked entry wait →
    (entry.returnPoint.rip = 0x4001b6 ∧ Engine.syscallNumber entry.context = 34 ∧ wait = .pause) ∨
    (entry.returnPoint.rip = 0x400170 ∧ Engine.syscallNumber entry.context = 1 ∧
      ∃ file, descriptorId s t p.statusFd = some file ∧
        wait = .pipeWrite file (Engine.syscallArguments entry.context).arg2 1 0)

/-- A setup row is on the fork/dup arm or in the successful post-dup sequence.
The reporter is a separate phase even when reached after all three dup calls. -/
def Position (s : KernelState) (t : Tid) (p : AttemptChannels) : Phase → Prop
  | .setup j => ∀ r, taskResume? s t = some r →
      (r.pending = false ∧ ∃ row ∈ armRows, row.1 = r.pc ∧ row.2.2.holds s t r.ctx row.2.1 j.val) ∨
      (r.pending = true ∧ ∃ k < 3, r.pc = 0x400192 ∧ (dup2Regs k).holds s t r.ctx k j.val) ∨
      (j.val = 3 ∧ InRegion s t postPcs postWrappers r)
  | .reporter _ => (∀ r, taskResume? s t = some r → InRegion s t failPcs failWrappers r) ∧
      ReporterLoad s t p
  | .engine => childExecutable s t = some 4
  | .engineExit | .killed | .loaderDeath | .reporterExit =>
      ∃ task work, s.external.task? t = some task ∧ task.phase = .exiting work
  | .retired => s.external.task? t = none

def DupSuccess (t : Tid) (k : Fin 4) (e : Edge) : Prop :=
  ∃ args, e.call = some ⟨t,33,args,some (Int.ofNat k.val)⟩ ∧
    (args.arg1.setWidth 32).toNat = dup2Src k.val ∧ (args.arg2.setWidth 32).toNat = k.val

/-- Phase changes record the observed successful dup or exec. An engine's image
lookup may disappear at resource release while its notify-stage task remains. -/
def Changes (t : Tid) (a : Phase) (e : Edge) (b : Phase) : Prop :=
  match a, b with
  | .setup k, .setup j => j = k ∨ (j.val = k.val + 1 ∧ DupSuccess t k e)
  | .setup k, .reporter j => j = k
  | .setup k, .engine | .setup k, .engineExit => k.val = 3 ∧ executed e t = true
  | .setup k, .loaderDeath => k.val = 3 ∧ e.events.any (loaderDeathEvent · t) = true
  | .setup _, .killed | .reporter _, .killed | .reporter _, .reporterExit
  | .engine, .engineExit => True
  | _, .retired => e.after.external.task? t = none
  | _, _ => b = a

def rules : Rules where
  row t p ph s := Position s t p ph ∧
    (childExecutable s t ≠ some 4 → BlockedAt s t p)
  edge t _ a e b := Changes t a e b

theorem boot (r : Rules) (s : KernelState) : ChildTrack r [] s :=
  ⟨fun _ _ _ => rfl, fun _ impossible => nomatch impossible⟩

theorem Walk.last {r t p start tail ph s} (walk : Walk r t p start tail ph s) : Holds r t p ph s := by
  cases walk with
  | born row => exact row
  | step _ _ _ row => exact row

/-- The held domain identifies a non-parent task with the fork selected by this history. -/
theorem incarnation {h s r t task} (track : ChildTrack r h s)
    (domain : ProcessDomain s.external (outstandingChild h)) (child : t ≠ pid1)
    (found : s.external.task? t = some task) :
    ∃ pre f tail p ph, h = pre ++ f :: tail ∧ Birth pre f t p ∧
      (∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some t) ∧
      Walk r t p f.after tail ph s :=
  track.2 t ((domain.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr
    (Option.isSome_of_eq_some found))).resolve_left child).symm

/-- Kernel-stop's child wait classification, projected from the incarnation's last row. -/
theorem childWait_of_blocked {h s tid task entry wait} (track : ChildTrack rules h s)
    (domain : ProcessDomain s.external (outstandingChild h)) (child : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (found : s.external.task? tid = some task)
    (blocked : task.phase = .blocked entry wait) :
    (Engine.syscallNumber entry.context = 34 ∧ wait = .pause) ∨
    (Engine.syscallNumber entry.context = 1 ∧ ∃ f b n done, wait = .pipeWrite f b n done) := by
  obtain ⟨_, _, _, _, _, _, _, _, walk⟩ := incarnation track domain child found
  rcases walk.last.1.2 gate _ _ _ found blocked with ⟨_, nr, eq⟩ | ⟨_, nr, f, _, eq⟩
  · exact .inl ⟨nr, eq⟩
  · exact .inr ⟨nr, f, _, 1, 0, eq⟩

end ChildTrack
end ProvableZdr.Gate.Proof.Extra
