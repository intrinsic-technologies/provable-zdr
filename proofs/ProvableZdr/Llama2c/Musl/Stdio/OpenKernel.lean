import ProvableZdr.Llama2c.Musl.Stdio.OpenRequest
import ProvableZdr.Llama2c.Musl.Stdio.OpenDescriptor

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenEntry
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img

/-- Live kernel resources for the request. The expected descriptor is the first
hole in the caller's file table, including the raw checkpoint fd during tokenizer open. -/
structure KernelRoom (k : KernelData) (ptr : Ptr) (token : Bool) where
  task : LinuxUser.Task
  proc : LinuxUser.Process
  limit : Nat
  space : AddressSpace
  table : FileTable
  ctx : FsContext
  current : k.currentTask?=some task
  process : k.currentProcess?=some proc
  descriptorLimit : (Open.nofileLimit proc).toOption=some limit
  selected : k.currentSpace?=some space
  descriptors : k.currentFileTable?=some table
  cwd : k.currentFsContext?=some ctx
  mapped : k.hostFacts.fileIdentitiesMapped=.known true
  noKvm : NoKvm k
  path : OpenLookup.PathWord space k.backing ptr token
  /-- Spec: launch fd table. At the first checkpoint open the raw descriptor 3 must be free. -/
  available : OpenLookup.Available k (if token then 4 else 3)

def Returned (k : KernelData) (token : Bool) (ckpt tok : FileId) (v : BitVec 64) (dst : KernelData) : Prop :=
  let fd := if token then 4 else 3
  let id := if token then tok else ckpt
  OpenLookup.Failed k v dst ∨
  (v=BitVec.ofNat 64 fd ∧ DescriptorIs dst fd (.file id) ∧
    (∀ old target, DescriptorIs k old target → DescriptorIs dst old target) ∧
    ∃ task, k.currentTask?=some task ∧ dst=k.installOpenFile task.fileTable fd (OpenLookup.releaseFile id) false)

theorem Returned.noRestart {k token ckpt tok v dst} (h : Returned k token ckpt tok v dst) :
    Errno.restartCode? v = none := by
  rcases h with ⟨err, rfl, _⟩ | ⟨rfl, _⟩
  · exact err.property
  · cases token <;> decide

theorem replies {s₀ : KernelState} {tid body ckpt tok} (files : Spec.Llama2c.FilesAre s₀ tid body ckpt tok)
    {k token c v} (req : Request c v) (env : KernelRoom k (word c.args 7) token)
    (fs : k.fileSystem=s₀.external.fileSystem) (cpu : CpuInfo) :
    (∀ answers, (∃ err, Syscalls.execute k (callNumber v) (callArguments v) answers cpu=.error (.input err)) ∨
      ∃ raw dst, Returned k token ckpt tok raw dst ∧ Syscalls.execute k (callNumber v) (callArguments v) answers cpu=.ok ⟨.returns raw,dst,[]⟩) ∧
    (∃ answers raw dst, Returned k token ckpt tok raw dst ∧ Syscalls.execute k (callNumber v) (callArguments v) answers cpu=.ok ⟨.returns raw,dst,[]⟩) := by
  let a := callArguments v
  have path : OpenLookup.PathWord env.space k.backing a.arg1 token := by
    change OpenLookup.PathWord env.space k.backing (callArguments v).arg1 token
    rw [req.path]; exact env.path
  have ready := OpenLookup.readyForMode files k fs env.mapped env.current env.process env.descriptorLimit env.selected env.descriptors env.cwd a req.flags token path
  have rel := OpenLookup.release files k fs env.mapped a req.flags token (by intro sp sel; cases env.selected.symm.trans sel; exact path)
  have number : callNumber v=Open.number := req.number
  rw [number]
  constructor
  · intro answers
    rcases OpenLookup.every ready rel env.noKvm answers cpu with fail | ⟨raw,dst,post,ran⟩
    · exact .inl fail
    · exact .inr ⟨raw,dst,OpenLookup.descriptors post env.available,ran⟩
  · obtain ⟨answers,raw,dst,post,ran⟩ := OpenLookup.someReply ready rel env.noKvm cpu
    exact ⟨answers,raw,dst,OpenLookup.descriptors post env.available,ran⟩

end ProvableZdr.Llama2c.Musl.Stdio.OpenEntry
