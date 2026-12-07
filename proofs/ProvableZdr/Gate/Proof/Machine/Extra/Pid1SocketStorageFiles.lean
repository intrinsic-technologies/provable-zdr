import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageCalls
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageRelease
import ProvableZdr.Gate.Proof.Machine.ProcessOpen

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

variable {shape : BootStorage.DescriptorStorage}
local notation "Tracked" => BootStorage.DescriptorStorage.Holds shape

private theorem contents {k : KernelData} (old : Tracked k) (file size) :
    Tracked (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  repeat first | exact old | (apply sync; exact old) | split

private theorem truncate {k : KernelData} (old : Tracked k) (rs file md req) :
    Tracked ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.truncateOnOpen)
      k rs file md req) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
  split
  · unfold KernelData.truncateFile
    repeat first | exact old | exact contents old _ _ | split
  · exact old

private theorem effect {k rs req} (h : Tracked k) (choice : Open.Choice k rs req) :
    Tracked (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain rfl := Files.open_target_kernel got
    exact shape.install _ _ _ _ _ (truncate h rs file md req)
  | created _ _ _ _ _ _ _ _ _ => exact shape.install _ _ _ _ _ h
  | failed err why =>
    cases why <;> first | exact h | skip
    case truncation st => cases st <;> first | exact h | exact contents h _ _

theorem files {s : KernelState} {tid a r} (mi : MachineInv s) (h : Tracked s.external)
    (c : KernelData.PendingSyscall s.external tid) (member : (Engine.syscallNumber c.entry.context).toNat ∈ [2,3])
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) a (Engine.cpuInfo P) = .ok r) : Tracked r.kernel := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n
  · rw [show Engine.syscallNumber c.entry.context = 2 from BitVec.eq_of_toNat_eq n] at ran
    apply returning (f := fun raw => growingStacks (Open.execute (.decode raw))) h rfl _ ran
    apply growing
    intro ctx l v old body
    obtain ⟨rs,choice,_,actual,_⟩ := Files.open_run_effect body
    exact actual ▸ effect old choice
  · rw [show Engine.syscallNumber c.entry.context = 3 from BitVec.eq_of_toNat_eq n] at ran
    apply dispatch (handler := Handler.returning fun raw => Close.execute (.decode raw)) rfl _ ran
    intro last out act
    obtain ⟨_,body,_⟩ := Walk.returning_run act
    rcases Files.close_run_selected _ body with eq | ⟨caller,f,es,_,closed⟩
    · exact eq ▸ h
    · exact release (shape.erase _ caller.fileTable _ h) (by exact mi.sockets) closed

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
