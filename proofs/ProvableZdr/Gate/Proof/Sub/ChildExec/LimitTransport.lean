import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath X86

theorem bytes_transfer {s u tid a bs} (same : ∀ n, taskByte u tid n = taskByte s tid n)
    (old : taskBytes s tid a bs) : taskBytes u tid a bs :=
  fun n lt => (same _).trans (old n lt)

theorem Ready.reads {s u tid r c st} (old : Ready s tid r c st)
    (same : ∀ n, taskByte u tid n = taskByte s tid n) : Ready u tid r c st := by
  cases st with
  | first => exact old
  | second => exact ⟨old.1,bytes_transfer same old.2⟩
  | lea => exact bytes_transfer same old
  | resource => exact ⟨bytes_transfer same old.1,old.2⟩
  | call => exact ⟨bytes_transfer same old.1,old.2⟩

private theorem CallerAt.transport {s u tid r q c} (old : CallerAt s tid c r)
    (ip : q.pc = r.pc) (regs : ∀ reg : Syntax.Reg, reg.fin.val ≠ 0 → q.ctx.get reg = r.ctx.get reg)
    (same : ∀ n, taskByte u tid n = taskByte s tid n) : CallerAt u tid c q := by
  unfold CallerAt at old ⊢
  rw [ip,regs .rsp (by decide)]
  refine ⟨bytes_transfer same old.1,?_,?_,fun h => (regs .rdi (by decide)).trans (old.2.2.2 h)⟩
  · apply Eq.trans (regs _ ?_) old.2.1
    change (if r.pc = 0x400120 then Syntax.Reg.rsi else .rdx).fin.val ≠ 0
    split <;> decide
  · apply Eq.trans (regs _ ?_) old.2.2.1
    change (if r.pc = 0x400120 ∨ r.pc = 0x400123 then Syntax.Reg.rdi else .rsi).fin.val ≠ 0
    split <;> decide

theorem Row.reads {s u tid r} (old : Row s tid r) (same : ∀ n, taskByte u tid n = taskByte s tid n) :
    Row u tid r := by
  refine ⟨fun c st hit => (old.body c st hit).reads same,?_⟩
  intro loc
  obtain ⟨c,bytes,caller⟩ := old.wrapper loc
  exact ⟨c,bytes_transfer same bytes,caller.transport rfl (fun _ _ => rfl) same⟩

/-- Completing a pending call can replace RAX. No preparation instruction is a
syscall return PC, and the saved caller uses only registers preserved by completion. -/
theorem Rows.kernel {s u tid p j} (rows : Rows s tid) (held : Holds rules tid p (.setup j) s)
    (frame : KernelPath s u tid)
    (plain : ∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code) : Rows u tid := by
  intro r shown
  have reads := frame.reads _ shown
  cases frame.context r shown with
  | saved old => exact (rows _ old).reads reads
  | restarted t e code found ph => exact (plain t e code found ph).elim
  | completed e v prior =>
    have ip : (contextView (e.complete v)).pc = (entryView e).pc := congrArg BitVec.toNat (Census.syscallComplete_rip e v)
    have off : preparation (entryView e).pc = none := by
      rcases setup_pending_site held prior rfl with dup | ⟨w,listed,pos,_⟩
      · rw [dup]; rfl
      · rw [pos]; exact (by decide +kernel : ∀ w ∈ postWrappers, preparation (w.sys + 2) = none) _ listed
    refine ⟨fun c st hit => by rw [ip,off] at hit; contradiction,?_⟩
    intro loc
    obtain ⟨c,bytes,caller⟩ := (rows _ prior).wrapper (ip ▸ loc)
    refine ⟨c,bytes_transfer reads bytes,caller.transport ip ?_ reads⟩
    intro reg apart
    have ne : Syntax.Reg.rax.fin.val ≠ reg.fin.val := Ne.symm apart
    simp only [contextView,entryView,SyscallEntry.complete,Machine.ThreadContext.get,Machine.ThreadContext.set,
      Vector.getElem_set_ne _ _ ne]

end ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
