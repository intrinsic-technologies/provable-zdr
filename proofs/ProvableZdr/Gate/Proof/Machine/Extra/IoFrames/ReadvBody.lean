import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadOperations
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadFileFrames
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WritevCase

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers

/-- The engine's successful read descriptor lookup names its input pipe or a regular file. -/
def ReadFd (fd : Nat) (k : KernelData) : Prop :=
  ∀ table entry opened, k.currentFileTable? = some table → table.descriptors.get? fd = some entry →
    k.openFiles.openFiles.get? entry.openFileId = some opened →
    (∃ id, opened.target = .pipe id) ∨ (∃ ino, opened.target = .file ino)

theorem ReadFd.grow {fd k} (source : ReadFd fd k) (id start count perms kind) :
    ReadFd fd (StackGrowth.grow k id start count perms kind) := by
  unfold StackGrowth.grow
  split <;> exact source

theorem engine_read_fd {s : KernelState} {tid} (mi : MachineInv s)
    (child : tid ≠ pid1) (engine : childExecutable s tid = some 4)
    (call : KernelData.PendingSyscall s.external tid)
    (reads : (Engine.syscallNumber call.entry.context).toNat = 0 ∨
      (Engine.syscallNumber call.entry.context).toNat = 19) :
    ReadFd ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat s.external := by
  intro table entry f ft row opened
  let raw := Engine.syscallArguments call.entry.context
  have actual : Quiet.rawFile? s.external raw = some f := by
    simp only [Quiet.rawFile?, ft, Option.bind_eq_bind, Option.bind_some, raw, row, opened]
  rw [Quiet.rawFile_eq call.selected] at actual
  let c : Call := ⟨tid,(Engine.syscallNumber call.entry.context).toNat,raw,none⟩
  rcases CallPolicy.engineReadTarget (c := c) (mi.childCalls.engine.pending tid child call engine).1.args reads
    (mi.childFds.engine _ _ _ child engine actual) with ⟨_,pipe⟩ | ⟨file | file,_⟩
  · exact .inl pipe
  · exact .inr ⟨_,file⟩
  · exact .inr ⟨_,file⟩

theorem engine_of_readv {s : KernelState} {tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : (Engine.syscallNumber call.entry.context).toNat = 19) :
    tid ≠ pid1 ∧ childExecutable s tid = some 4 := by
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    obtain ⟨pc,_,_,row,_⟩ := Coverage.pid1SiteNumbers_of_ctx mi.pid1Ctx _ _ found phase 19 number
    exact ((by decide +kernel : ∀ p ∈ Coverage.syscallRows, p.2 ≠ 19) _ row rfl)
  refine ⟨child,?_⟩
  apply Classical.byContradiction
  intro other
  have allowed := (mi.childCalls.gate.pending tid child call other).allowed
  rw [number] at allowed
  exact (by decide : 19 ∉ childGateNumbers) allowed

theorem readv_body {c last : Context} {out} (args : Files.Readv.Arguments)
    (target : ReadFd args.descriptor.toNat c.kernel)
    (ran : (Files.Readv.execute args).run c = .ok (out,last)) : TransferFrame c.kernel last.kernel := by
  unfold Files.Readv.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, ft, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨startEq, found⟩ := Transfers.run_getFileTable ft
  subst c1
  obtain ⟨space, c2, sp, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨d, c3, fd, tail⟩ := Walk.run_bind_ok tail
  have kernel := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fd).trans
    (ProvableZdr.Gate.Proof.Walk.Reads.space sp)
  cases d with
  | none => cases tail; exact kernel ▸ TransferFrame.refl _
  | some d =>
    dsimp only at tail
    have nr := Transfers.run_descriptorContext fd
    have kind := target table d.entry d.openFile found (nr ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨choice,c4,checked,tail⟩ := Walk.run_bind_ok tail
    have same : c4.kernel = c.kernel := (Transfers.checkedReadVector _ _ checked).trans kernel
    cases choice with
    | error e => cases tail; exact same ▸ TransferFrame.refl _
    | ok _ =>
      change (Files.FileOperations.readv d space args.vector args.count).run c4 = .ok (out,last) at tail
      unfold Files.FileOperations.readv at tail
      rcases kind with ⟨p,pipe⟩ | ⟨ino,file⟩
      · rw [pipe] at tail
        exact same ▸ ReadOperations.pipeVector _ _ _ _ _ tail
      · rw [file] at tail
        exact (Walk.From.map _ (ReadOperations.regularReadv (TransferFrame.refl _) d _ _ _))
          (same ▸ TransferFrame.refl _) tail

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
