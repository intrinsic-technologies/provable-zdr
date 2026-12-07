import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextNotify

namespace ProvableZdr.Gate.Proof.Quiet.ExitNotify
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Resources observed across process retirement and parent notifications. -/
def resources (k : KernelData) := (k.ttys, k.fileSystem, k.backing, k.spaces, k.pipes, k.openFiles, k.drivers.kvm)

variable {base : KernelData}
private abbrev Kept (base k : KernelData) := resources k = resources base

theorem finished {k u : KernelData} {pid status notify es} (free : (Kept base) k)
    (ran : k.finishProcess pid status notify = .ok (u,es)) : (Kept base) u :=
  (congrArg Prod.fst (Pid1Entries.FsContextNotify.finished (base := k) rfl ran)).trans free

theorem parent {k u : KernelData} {answers es} (got : k.notifyParent answers = some (u,es)) :
    resources u = resources k :=
  congrArg Prod.fst (Pid1Entries.FsContextNotify.parent got)

local macro "exfn " nm:ident : term => pure (Lean.mkIdent
  (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit (`LinuxUser.Syscalls.Exit ++ nm.getId.eraseMacroScopes)))
theorem reparent {k u : KernelData} {tid t ctx last}
    (ran : ((exfn reparent) k tid t).run ctx = .ok (u,last)) : resources u = resources k :=
  congrArg Prod.fst (Pid1Entries.FsContextNotify.reparent ran)

end ProvableZdr.Gate.Proof.Quiet.ExitNotify
