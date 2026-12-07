import ProvableZdr.Gate.Proof.Files.SocketCreate
import ProvableZdr.Gate.Proof.Files.Allocate

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUser.Syscalls.Socket.Create

/-- Allocating and installing the new VSOCK keeps the inode tree, credentials,
filesystem contexts and every allocator reference within its original bound. -/
structure SocketInstallation (source k : KernelData) : Prop where
  protocols : OnlyVsockSockets k
  tasks : k.tasks = source.tasks
  tree : k.fileSystem = source.fileSystem
  contexts : k.fsContexts = source.fsContexts
  refs : ∀ {n}, BoundedReferences n source → BoundedReferences n k

private structure InstallFrame (source k : KernelData) : Prop where
  tasks : k.tasks = source.tasks
  processes : k.processes = source.processes
  installation : OnlyVsockSockets source → SocketInstallation source k

private def Keeps (source : KernelData) {α : Type} (a : SysM α) : Prop := ∀ ctx value after,
  InstallFrame source ctx.kernel → a.run ctx = .ok (value, after) → InstallFrame source after.kernel

variable {source : KernelData}

private theorem ret {α} (x : α) : Keeps source (pure x) := by
  rintro _ _ _ p ⟨⟩
  exact p

private theorem stop {α} (err : Stop) : Keeps source (throw err : SysM α) := by
  rintro _ _ _ _ ⟨⟩

private theorem seqWith {α β} {a : SysM α} {f : α → SysM β} (first : Keeps source a)
    (rest : ∀ x, (∃ c u, a.run c = .ok (x,u)) → Keeps source (f x)) : Keeps source (a >>= f) := by
  intro c v u p h
  rw [StateT.run_bind] at h
  cases next : a.run c with
  | error err => rw [next] at h; contradiction
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [next] at h
    exact rest x ⟨c,mid,next⟩ mid v u (first c x mid p next) h

private theorem seq {α β} {a : SysM α} {f : α → SysM β}
    (first : Keeps source a) (rest : ∀ x, Keeps source (f x)) : Keeps source (a >>= f) :=
  seqWith first (fun x _ => rest x)

private theorem inspect {α} {f : Context → SysM α}
    (rest : ∀ c, InstallFrame source c.kernel → Keeps source (f c)) : Keeps source ((getThe Context) >>= f) := by
  intro c v u p h
  exact rest c p c v u p h

private theorem required {α} (r : Recorded α) (fact : MissingFact) : Keeps source (r.require fact) := by
  unfold Recorded.require liftRequire
  split <;> first | apply ret | apply stop

private theorem answer : Keeps source readAnswer := by
  rintro ⟨k,answers,events,failed,cpu⟩ x u p h
  cases answers with
  | nil => cases h
  | cons a rest => cases h; exact p

private theorem errorAnswer (es : List Errno) : Keeps source (readErrorAnswer? es) := by
  unfold readErrorAnswer?
  apply seq answer
  intro a
  repeat' first | apply ret | apply stop | split

private theorem currentTask : Keeps source getCurrentTask := by
  unfold getCurrentTask
  apply inspect
  intro _ _
  split <;> first | apply stop | apply ret

private theorem currentFiles : Keeps source getFileTable := by
  unfold getFileTable
  apply inspect
  intro _ _
  split <;> first | apply stop | apply ret

private theorem limit (resource : Nat) : Keeps source (resourceLimit resource) := by
  unfold resourceLimit
  apply seq (a := getProcess)
  · unfold getProcess
    apply inspect
    intro _ _
    split <;> first | apply stop | apply ret
  intro _
  apply required

private theorem reservation (t : FileTable) (lim : Nat) (ceiling : Option Nat) :
    Keeps source (DescriptorReservationChoice.read t lim ceiling 0) := by
  unfold DescriptorReservationChoice.read
  apply seq answer
  intro a
  repeat' first | apply ret | apply stop | split

private theorem discarded {α} {a : SysM α} (h : Keeps source a) : Keeps source (discard a) := by
  intro c v u p ran
  rw [show discard a = (a >>= fun _ => pure ()) from rfl] at ran
  exact seq h (fun _ => ret ()) c v u p ran

private theorem getK : Keeps source (get : SysM Context) := by
  rintro _ _ _ p ⟨⟩; exact p

private theorem orGap (es us : List Errno) (gap : String) :
    Keeps source (readErrorAnswerOrGap? es us gap) := by
  unfold readErrorAnswerOrGap? noAnswerLeft
  refine seq answer (fun a => ?_)
  repeat' first
    | with_reducible apply ret
    | with_reducible apply stop
    | (with_reducible refine seq getK (fun _ => ?_))
    | (with_reducible refine seq ?_ (fun _ => ?_))
    | split

private theorem create (args : Arguments) : Keeps source (sockCreate args) := by
  unfold sockCreate
  repeat' first
    | with_reducible apply ret
    | with_reducible apply stop
    | (with_reducible refine seq (errorAnswer _) (fun _ => ?_))
    | (with_reducible refine seq getK (fun _ => ?_))
    | (with_reducible refine seq ?_ (fun _ => ?_))
    | split

/-- On lean-x86 every socket is AF_VSOCK (`Socket.ProtocolState` has the one
constructor), so the family facts hold of every kernel. -/
private theorem all_vsock (k : KernelData) : OnlyVsockSockets k := by
  intro _ sock _
  cases h : sock.protocolState with
  | vsock st => exact ⟨st, h⟩

private theorem install_frame {a : RawArguments} {ctx last : Context} {value}
    (ran : (Socket.Create.execute (Arguments.decode a)).run ctx = .ok (value,last)) :
    InstallFrame ctx.kernel last.kernel := by
  suffices spec : Keeps ctx.kernel (Socket.Create.execute (Arguments.decode a)) from
    spec _ _ _ ⟨rfl,rfl,fun old => ⟨old,rfl,rfl,rfl,id⟩⟩ ran
  unfold Socket.Create.execute
  split
  · apply ret
  apply seq (create _); intro x
  cases x with
  | error err => apply ret
  | ok sock =>
    apply seq currentFiles; intro table
    apply seq (limit _); intro lim
    apply inspect; intro c _
    apply seq (reservation _ _ _); intro reserv
    cases reserv with
    | failed why => apply ret
    | reserved r =>
      apply seq currentTask; intro task
      apply seq (discarded (orGap _ _ _)); intro _
      apply inspect; intro c p
      try dsimp only
      generalize c.kernel.sockets.allocate _ = pair
      obtain ⟨id, sockets⟩ := pair
      try dsimp only
      refine seq ?_ (fun _ => ret _)
      unfold setKernel
      rintro _ _ _ _ ⟨⟩
      refine ⟨p.tasks, p.processes, fun protocols => ?_⟩
      have old := p.installation protocols
      refine ⟨all_vsock _, old.tasks, old.tree, old.contexts, fun h => ?_⟩
      have b := old.refs h
      have b' : BoundedReferences _ {c.kernel with sockets := sockets} :=
        ⟨b.tree, b.cwd, b.opened, b.spaces, b.execs⟩
      exact BoundedReferences.install b' _ _ _ _ trivial

/-- Covers descriptor reservation and file allocation failures, and successful
installation of the AF_VSOCK record and open-file description. -/
theorem socket_call_installation {a : RawArguments} (family : a.arg1 = 40)
    (type : a.arg2 = 0x80001) (protocol : a.arg3 = 0) {ctx last : Context} {value}
    (old : OnlyVsockSockets ctx.kernel)
    (ran : (Socket.Create.execute (Arguments.decode a)).run ctx = .ok (value,last)) :
    SocketInstallation ctx.kernel last.kernel :=
  (install_frame ran).installation old

/-- The release's socket constructor changes neither task nor process records,
including replies that fail after reserving a descriptor. -/
theorem socket_call_process_tables {a : RawArguments} (family : a.arg1 = 40)
    (type : a.arg2 = 0x80001) (protocol : a.arg3 = 0) {ctx last : Context} {value}
    (ran : (Socket.Create.execute (Arguments.decode a)).run ctx = .ok (value,last)) :
    last.kernel.tasks = ctx.kernel.tasks ∧ last.kernel.processes = ctx.kernel.processes := by
  have frame := install_frame ran
  exact ⟨frame.tasks,frame.processes⟩

theorem socket_call_tasks {a : RawArguments} (family : a.arg1 = 40)
    (type : a.arg2 = 0x80001) (protocol : a.arg3 = 0) {ctx last : Context} {value}
    (old : OnlyVsockSockets ctx.kernel)
    (ran : (Socket.Create.execute (Arguments.decode a)).run ctx = .ok (value,last)) :
    OnlyVsockSockets last.kernel ∧ last.kernel.tasks = ctx.kernel.tasks := by
  have installed := socket_call_installation family type protocol old ran
  exact ⟨installed.protocols,installed.tasks⟩

theorem socket_call_protocols {a : RawArguments} (family : a.arg1 = 40)
    (type : a.arg2 = 0x80001) (protocol : a.arg3 = 0) {ctx last : Context} {value}
    (old : OnlyVsockSockets ctx.kernel)
    (ran : (Socket.Create.execute (Arguments.decode a)).run ctx = .ok (value,last)) : OnlyVsockSockets last.kernel :=
  (socket_call_tasks family type protocol old ran).1

end ProvableZdr.Gate.Proof.Files
