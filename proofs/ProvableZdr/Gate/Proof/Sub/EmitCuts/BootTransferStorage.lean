import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyCompletion
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.SocketReply

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The socket transfer's memory and log obligations at the edge target. -/
def TransferFields (h : List Edge) (e : Edge) : Prop :=
  e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests ∧
    Control.ImageLayout (h ++ [e]) e.after ∧ Control.PrivateBacking e.after ∧
    Control.PrivateWrites e.after.external

structure TransferMemory (before after : KernelData) : Prop extends HandlerWalks.CopyMemory before after where
  log : after.drivers.nsmRequests = before.drivers.nsmRequests

theorem TransferMemory.same {k u : KernelData} (spaces : u.spaces = k.spaces := by rfl)
    (back : u.backing = k.backing := by rfl) (fs : u.fileSystem = k.fileSystem := by rfl)
    (log : u.drivers.nsmRequests = k.drivers.nsmRequests := by rfl) : TransferMemory k u :=
  ⟨.same spaces back fs, log⟩

theorem TransferMemory.of_read {buf n k u} (rel : ReadParts.KRel buf n k u) : TransferMemory k u :=
  ⟨⟨rel.bss.spaces,rel.bss.nextPage,rel.bss.fileSystem,rel.extra.bssPages⟩,rel.bss.nsmRequests⟩

/-- Signal delivery and the rseq return preserve the handler's storage. -/
theorem transferReply {h s w u a es r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (ref : KernelData.PendingSyscall s.external pid1)
    (pend : s.external.pendingSyscall? pid1 = some ref)
    (member : (Engine.syscallNumber ref.entry.context).toNat ∈ closedReplyNumbers)
    (ran : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
      (Engine.syscallArguments ref.entry.context) a (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) (mem : TransferMemory s.external r.kernel) :
    TransferFields h ⟨s,.reply a,u,es⟩ := by
  have ready := Files.DeliveryReady.of_process inv.endpoint.pid1Process mi.defaultActions
  obtain ⟨handled,normal⟩ := Handlers.closed ready mi.sockets (KernelFrame.callerTargets mi ref)
    (KernelFrame.ioctlSite mi ref) member ran
  have completed := KernelFrame.handler_storage_all mi ref pend ran done_
  exact ⟨(congrArg (fun k : KernelData => k.drivers.nsmRequests) completed.fields).trans mem.log,
    HandlerWalks.copy_layout_of_reply inv mi done_ handled normal mem.toCopyMemory⟩

theorem transferResume {h s w d u es} (inv : Invariant installed h s w)
    (mem : TransferMemory s.external u.external)
    (home : ∀ t, u.external.task? pid1 = some t → t.space = ⟨0⟩) :
    TransferFields h ⟨s,d,u,es⟩ :=
  ⟨mem.log,mem.toCopyMemory.layout (e := ⟨s,d,u,es⟩) inv home⟩

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
