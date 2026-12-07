import ProvableZdr.Gate.Proof.Machine.Extra.SocketCreateOwnership
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryBuffers
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Proof.Files.SocketCreate

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Transfers
open LinuxUser.Syscalls.Files Socket.Create Procs.Retry.Write

private def Created (h : List Edge) (s : KernelState) (k : KernelData) : Prop :=
  k = {s.external with fileTables := k.fileTables,openFiles := k.openFiles,sockets := k.sockets} ∧
    KernelStop h {s with external := k} ∧ VM.NoKvm k ∧ OnlyVsockSockets k

private theorem placed {h s k} (old : Created h s k) (sock : LinuxUser.Socket) (table fd status flag)
    (kind : sock.protocolState = .vsock .unconnected) :
    Created h s (socketInstall k sock table fd status flag) := by
  let u := socketInstall k sock table fd status flag
  change Created h s u
  obtain ⟨seed,free⟩ := socket_install_stop (s := {s with external := k}) old.2.1 old.2.2.2 old.2.2.1
    (table := table) (fd := fd) (status := status) (flag := flag) sock kind
  refine ⟨?_,stop_of_file_tables seed u.fileTables,free,?_⟩
  · dsimp only [u]; rw [old.1]; rfl
  · intro id live row
    change (k.sockets.sockets.insert k.sockets.nextSocket sock)[id]? = some live at row
    by_cases eq : k.sockets.nextSocket = id
    · subst id
      simp only [Std.TreeMap.getElem?_insert_self,Option.some.injEq] at row
      cases row
      exact ⟨_,kind⟩
    · exact old.2.2.2 id live (by simpa [KernelData.socket?,SocketTable.socket?,Std.TreeMap.getElem?_insert,eq] using row)

local macro "created_packet" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Files.WriteActions.KernelKeeps.answer
  | with_reducible exact Files.WriteActions.KernelKeeps.getState
  | with_reducible exact Files.WriteActions.KernelKeeps.task
  | with_reducible apply Files.WriteActions.KernelKeeps.required
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem keeps_inspect {base : KernelData → Prop} {α : Type} {f : Context → SysM α}
    (body : ∀ c, base c.kernel → Files.WriteActions.KernelKeeps base (f c)) :
    Files.WriteActions.KernelKeeps base ((getThe Context) >>= f) := by
  intro ctx last value held run
  exact body ctx held held run

private theorem keeps_error {base : KernelData → Prop} (errors : List Errno) :
    Files.WriteActions.KernelKeeps base (readErrorAnswer? errors) := by
  unfold readErrorAnswer?
  repeat' created_packet

private theorem keeps_create {base : KernelData → Prop} (args : LinuxUser.Syscalls.Socket.Create.Arguments) :
    Files.WriteActions.KernelKeeps base (sockCreate args) := by
  unfold sockCreate
  repeat' first
    | (with_reducible refine Files.WriteActions.KernelKeeps.seq (keeps_error _) (fun _ => ?_))
    | created_packet

private theorem keeps_reserve {base : KernelData → Prop} (table : FileTable) (limit : Nat) (ceiling : Option Nat) :
    Files.WriteActions.KernelKeeps base (DescriptorReservationChoice.read table limit ceiling 0) := by
  unfold DescriptorReservationChoice.read
  repeat' created_packet

private theorem keeps_orGap {base : KernelData → Prop} (es us : List Errno) (gap : String) :
    Files.WriteActions.KernelKeeps base (readErrorAnswerOrGap? es us gap) := by
  unfold readErrorAnswerOrGap? noAnswerLeft
  repeat' created_packet

/-- The measured `socket(AF_VSOCK, SOCK_STREAM|SOCK_CLOEXEC, 0)` in the model's `Socket.Create.execute`:
every return, including a failed descriptor reservation, keeps the stop facts; a success installs a
fresh unconnected VSOCK socket and its open description. -/
private theorem socket_body (h : List Edge) (s : KernelState) (raw : RawArguments)
    (family : raw.arg1 = 40) (kind : raw.arg2 = 0x80001) (protocol : raw.arg3 = 0) :
    Files.WriteActions.KernelKeeps (Created h s)
      (Socket.Create.execute (LinuxUser.Syscalls.Socket.Create.Arguments.decode raw)) := by
  let R := Created h s
  unfold Socket.Create.execute
  apply Files.WriteActions.KernelKeeps.branch
  · apply Files.WriteActions.KernelKeeps.ret
  · intro c last v old ran
    obtain ⟨out,mid,made,tail⟩ := run_bind_ok ran
    have kept : R mid.kernel := keeps_create _ old made
    cases out with
    | error err => cases tail; exact kept
    | ok sock =>
      have proto := ProvableZdr.Gate.Proof.socket_created_protocol family kind protocol made
      apply (show Files.WriteActions.KernelKeeps R _ from ?_) kept tail
      try dsimp only
      have files : Files.WriteActions.KernelKeeps R getFileTable := by
        unfold getFileTable; repeat' created_packet
      apply Files.WriteActions.KernelKeeps.seq files; intro table
      refine Files.WriteActions.KernelKeeps.seq (by first | exact Files.WriteActions.KernelKeeps.limit _ |
        (unfold resourceLimit; repeat' created_packet)) (fun lim => ?_)
      apply keeps_inspect; intro c' _
      refine Files.WriteActions.KernelKeeps.seq (keeps_reserve _ _ _) (fun reserv => ?_)
      cases reserv with
      | failed why => exact Files.WriteActions.KernelKeeps.ret _
      | reserved r =>
        try dsimp only
        refine Files.WriteActions.KernelKeeps.seq Files.WriteActions.KernelKeeps.task (fun task => ?_)
        refine Files.WriteActions.KernelKeeps.seq
          (Files.WriteActions.KernelKeeps.discarded (keeps_orGap _ _ _)) (fun _ => ?_)
        apply keeps_inspect; intro k held
        try dsimp only
        generalize hp : k.kernel.sockets.allocate _ = pair
        obtain ⟨id, sockets⟩ := pair
        try dsimp only
        refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => Files.WriteActions.KernelKeeps.ret _)
        unfold setKernel
        rintro _ _ _ _ ⟨⟩
        simp only [SocketTable.allocate,Prod.mk.injEq] at hp
        obtain ⟨rfl,rfl⟩ := hp
        exact placed held _ _ _ _ _ proto

/-- Socket creation on a reached reply installs a fresh unconnected VSOCK or
returns an error. A capacity reservation preserves the file rows on either path. -/
theorem socket_reply_step {h s u tid answers es r} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 41)
    (ran : Syscalls.execute s.external 41 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have parent : tid = pid1 := by
    by_cases eq : tid = pid1
    · exact eq
    have allowed := mi.childCalls.pending_number eq call
    rw [number] at allowed
    exact absurd allowed (by decide)
  subst tid
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs,_,_⟩ := mi.pid1Ctx.pending row phase
  obtain ⟨family,kind,protocol⟩ := regs.socket (by rw [number]; rfl)
  have which : catalog.lookup 41 = some (Handler.returning fun raw =>
      Socket.Create.execute (LinuxUser.Syscalls.Socket.Create.Arguments.decode raw)) := rfl
  have kept : Created h s r.kernel := Walk.returning_noKvm (R := Created h s)
    ⟨rfl,stop,mi.pid1.noKvm,mi.sockets⟩ (fun old => old.2.2.1) which (socket_body h s _ family kind protocol) ran
  obtain ⟨value,returned⟩ := (SetterFrame.SocketCreate.dispatch family kind protocol ran).2
  apply return_files_step stop mi noStart call returned .refl _ _ finish
  · rw [kept.1]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have seed := stop_of_file_tables kept.2.1 s.external.fileTables
    rw [kept.1] at seed ⊢
    exact seed

end ProvableZdr.Gate.Proof.Extra.KernelStop
