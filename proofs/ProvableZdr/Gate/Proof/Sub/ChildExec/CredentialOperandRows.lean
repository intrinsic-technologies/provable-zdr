import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialWrapper

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath

def firstPcs : List Nat := [copyPc .group false,copyPc .user false]
def secondPcs : List Nat := [copyPc .group true,copyPc .user true]
def packetPcs : List Nat := [0x4044cd,0x4044ed] ++ ChildService.gid.wrapper.pcs ++ ChildService.uid.wrapper.pcs

/-- The credential arguments that have already been initialized at this PC. -/
structure OperandRow (r : Resume) : Prop where
  first : r.pc ∈ firstPcs → r.ctx.get .rdi = 65534
  second : r.pc ∈ secondPcs → r.ctx.get .rdi = 65534 ∧ r.ctx.get .rsi = 65534
  packet : r.pc ∈ packetPcs → IdArguments r.ctx

def OperandRows (s : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? s tid = some r → OperandRow r

theorem OperandRow.inactive {r} (away : r.pc ∉ firstPcs ++ secondPcs ++ packetPcs) : OperandRow r := by
  simp only [List.mem_append,not_or] at away
  exact ⟨fun h => (away.1.1 h).elim, fun h => (away.1.2 h).elim, fun h => (away.2 h).elim⟩

private theorem OperandRow.completed {e : SyscallEntry} (v : BitVec 64) (old : OperandRow (entryView e)) :
    OperandRow (contextView (e.complete v)) := by
  have pc : (contextView (e.complete v)).pc = (entryView e).pc :=
    congrArg BitVec.toNat (Census.syscallComplete_rip e v)
  have stable (r : X86.Syntax.Reg) (apart : X86.Syntax.Reg.rax.fin.val ≠ r.fin.val) :
      (e.complete v).get r = e.context.get r := by
    simp only [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set,
      Vector.getElem_set_ne _ _ apart]
  refine ⟨fun h => (stable .rdi (by decide)).trans (old.first (pc ▸ h)),?_,?_⟩
  · intro h
    have got := old.second (pc ▸ h)
    exact ⟨(stable .rdi (by decide)).trans got.1,(stable .rsi (by decide)).trans got.2⟩
  · intro h
    have got := old.packet (pc ▸ h)
    exact ⟨(stable .rdi (by decide)).trans got.1,(stable .rsi (by decide)).trans got.2.1,
      (stable .rdx (by decide)).trans got.2.2⟩

/-- A surviving setup child's kernel step keeps the operand row in its saved
context. The setup-walk proof excludes the interrupted-entry alternative. -/
theorem OperandRows.kernel {s u tid} (old : OperandRows s tid) (frame : KernelPath s u tid)
    (plain : ∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code) : OperandRows u tid := by
  intro r found
  cases frame.context r found with
  | saved was => exact old _ was
  | completed e v was => exact (old _ was).completed v
  | restarted t e code row ph => exact (plain t e code row ph).elim

/-- At a pending setup setter the measured wrapper return PC selects the fully
initialized ABI row. -/
theorem OperandRows.pending {s tid p j} (old : OperandRows s tid) (kind : Setresid.Kind)
    (mi : MachineInv s) (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (gate : childExecutable s tid ≠ some 4) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = setresNumber kind) :
    Setresid.Arguments.decode (Engine.syscallArguments call.entry.context) = dropIds := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have shown : taskResume? s tid = some (entryView call.entry) := by simp [taskResume?,entryView,found,phase]
  apply IdArguments.packet
  apply (old _ shown).packet
  rcases setup_pending_site held shown rfl with dup | ⟨wrap,member,atPc,number⟩
  · have ne : (Engine.syscallNumber call.entry.context).toNat ≠ 33 := by rw [nr]; cases kind <;> decide
    exact (return_ne_dup (mi.childCalls.gate.pending tid other call gate) ne dup).elim
  · have n : (Engine.syscallNumber call.entry.context).toNat = wrap.nr := by
      unfold Engine.syscallNumber
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2^32 < 2^64))]
      exact number
    rw [nr] at n
    rw [atPc]
    exact (by cases kind <;> decide +kernel :
      ∀ w ∈ postWrappers, (setresNumber kind).toNat = w.nr → w.sys + 2 ∈ packetPcs) _ member n

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
