import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupFrameArchive

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack CallSetup KernelFrame

namespace ResumeOrigin

private theorem saved_interrupted {s : KernelState} {tid t e code} (found : s.external.task? tid = some t)
    (ph : t.phase = .interrupted e code) : taskResume? s tid = some (entryView e) := by
  simp [taskResume?, found, ph, entryView]

theorem rbx {s tid r} (origin : ResumeOrigin s tid r) :
    ∃ q, taskResume? s tid = some q ∧ r.ctx.get .rbx = q.ctx.get .rbx := by
  cases origin with
  | saved shown => exact ⟨_, shown, rfl⟩
  | completed e v shown =>
    exact ⟨_, shown, Vector.getElem_set_ne (by decide) (by decide) (by decide)⟩
  | restarted t e code found ph =>
    refine ⟨_, saved_interrupted found ph, ?_⟩
    simp only [contextView, entryView, rewindContext, SyscallEntry.complete, Machine.ThreadContext.get,
      Machine.ThreadContext.set, Vector.getElem_set_ne _ _ (by decide : Syntax.Reg.rax.fin.val ≠ Syntax.Reg.rbx.fin.val)]

private def NumberRow (r : Extra.Resume) (pc n : Nat) : Prop :=
  ((r.pending = false ∧ r.pc = pc) ∨ (r.pending = true ∧ r.pc = pc + 2)) → (r.ctx.get .rax).toNat = n

private def issuePcs := 0x400190 :: childServices.map (fun svc => svc.wrapper.sys)

private theorem number {s tid p j r pc n} (origin : ResumeOrigin s tid r) (held : Holds rules tid p (.setup j) s)
    (listed : pc ∈ issuePcs) (old : ∀ q, taskResume? s tid = some q → NumberRow q pc n)
    (restart : ∀ t e, s.external.task? tid = some t → t.phase ≠ .interrupted e Syscalls.Errno.ERESTART_RESTARTBLOCK) :
    NumberRow r pc n := by
  cases origin with
  | saved shown => exact old _ shown
  | completed e v shown =>
    rintro (⟨_, ip⟩ | ⟨bad, _⟩)
    · have «ends» : e.returnPoint.rip.toNat = pc := ip
      have off : ∀ x ∈ issuePcs, x ≠ 0x400192 ∧ ∀ w ∈ postWrappers, x ≠ w.sys + 2 := by decide +kernel
      rcases setup_pending_site held shown rfl with dup | ⟨w, member, atW, _⟩
      · exact ((off _ listed).1 (ends.symm.trans dup)).elim
      · exact ((off _ listed).2 w member (ends.symm.trans atW)).elim
    · cases bad
  | restarted t e code found ph =>
    rintro (⟨_, ip⟩ | ⟨bad, _⟩)
    · have normal : code ≠ Syscalls.Errno.ERESTART_RESTARTBLOCK := fun eq => restart t e found (eq ▸ ph)
      have keep : (rewindContext (e.complete code.result) (e.context.get .rax) code).get .rax = e.context.get .rax := by
        have apart : code.val ≠ Syscalls.Errno.ERESTART_RESTARTBLOCK.val := fun eq => normal (Subtype.ext eq)
        simp [rewindContext, Machine.ThreadContext.get, Machine.ThreadContext.set, apart]
      have small := (by decide +kernel : ∀ a ∈ issuePcs, a + 2 < 2^64) _ listed
      change (e.returnPoint.rip - (2 : BitVec 64)).toNat = pc at ip
      have repr : e.returnPoint.rip - 2 = BitVec.ofNat 64 pc := by
        apply BitVec.toNat_inj.mp
        rw [ip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pc < 2^64)]
      have back := congrArg (fun x : BitVec 64 => x + 2) repr
      rw [BitVec.sub_add_cancel] at back
      have addr : e.returnPoint.rip.toNat = pc + 2 := by
        rw [back, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pc < 2^64)]
        exact Nat.mod_eq_of_lt small
      exact (congrArg BitVec.toNat keep).trans (old _ (saved_interrupted found ph) (.inr ⟨rfl, addr⟩))
    · cases bad

end ResumeOrigin

private theorem setup_before_reporter {s tid p j r} (held : Holds rules tid p (.setup j) s)
    (shown : taskResume? s tid = some r) :
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildRun ProvableZdr.Gate.Proof.Extra.ChildTrack.BeforeReporter) r.pc := by
  let early := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildRun ProvableZdr.Gate.Proof.Extra.ChildTrack.BeforeReporter)
  rcases held.1.1 _ shown with ⟨_, row, mem, pc, _⟩ | ⟨_, _, _, pc, _⟩ | ⟨_, region⟩
  · exact pc ▸ (by decide +kernel : ∀ row ∈ armRows, early row.1) _ mem
  · exact pc ▸ (by decide +kernel : early 0x400192)
  · rcases region with ⟨_, mem⟩ | ⟨w, wm, _, _, _, ⟨_, pos⟩ | ⟨_, pc, _⟩⟩
    · exact (by decide +kernel : ∀ a ∈ postPcs, early a) _ mem
    · exact (by decide +kernel : ∀ w ∈ postWrappers, ∀ a ∈ w.pcs, early a) _ wm _ pos
    · exact pc ▸ (by decide +kernel : ∀ w ∈ postWrappers, early (w.sys + 2)) _ wm

/-- The only kernel context that can install a different syscall number at an issue PC is
an interrupted ERESTART_RESTARTBLOCK entry. Normal restarts restore its original RAX. -/
theorem KernelPath.operands {s u tid p j n} (frame : KernelPath s u tid) (old : SetupFrame s tid p)
    (held : Holds rules tid p (.setup j) s) (next : Holds rules tid p (.setup n) u)
    (restart : ∀ t e, s.external.task? tid = some t → t.phase ≠ .interrupted e Syscalls.Errno.ERESTART_RESTARTBLOCK) :
    SetupFrame u tid p := by
  refine ⟨frame.toPathState, old.session.transport (fun r hr => (frame.context r hr).rbx)
    (fun r hr _ => frame.reads r hr _), ?_⟩
  apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildRun ProvableZdr.Gate.Proof.Extra.ChildTrack.before_reporter)
  · intro r hr
    exact (frame.context _ hr).number held (pc := 0x400190) (by decide +kernel) old.saved.dupNumber restart
  · intro svc r hr
    apply (frame.context _ hr).number held _ (old.saved.serviceNumbers svc) restart
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨svc, svc.listed, rfl⟩)
  · exact fun _ hr => setup_before_reporter next hr

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
