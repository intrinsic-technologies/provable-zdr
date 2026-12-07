import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupFrameArchive

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Sub.ChildExecPath

private def issuePcs := 0x400190 :: childServices.map (fun svc => svc.wrapper.sys)
private def atNumber (r : Resume) (pc : Nat) : Prop :=
  (r.pending = false ∧ r.pc = pc) ∨ (r.pending = true ∧ r.pc = pc + 2)
private def markerPcs := [0x405dc0,0x405dc8,0x405dcd]

/-- Read obligations at a saved return instruction and its restarted SYSCALL. -/
private def pcReads (fromPC toPC : Nat) : Prop :=
  setupSp fromPC = setupSp toPC ∧
  (toPC ∈ reporterFdPcs → fromPC ∈ reporterFdPcs) ∧
  (∀ w ∈ failWrappers, (toPC ∈ w.pcs ∨ toPC = w.sys + 2) → fromPC ∈ w.pcs) ∧
  (toPC ∈ markerPcs → fromPC = toPC) ∧
  (toPC ∈ ChildService.write.wrapper.pcs → fromPC ∈ ChildService.write.wrapper.pcs)

private instance (a b : Nat) : Decidable (pcReads a b) := by unfold pcReads; infer_instance

private theorem sameReads (a : Nat) : pcReads a a := by
  refine ⟨rfl, id, ?_, fun _ => rfl, id⟩
  intro w wm pos
  rcases pos with pos | rfl
  · exact pos
  · exact (by decide +kernel : ∀ v ∈ failWrappers, v.sys + 2 ∈ v.pcs) w wm

private theorem pending_site {s tid p j e} (held : Holds rules tid p (.reporter j) s)
    (shown : taskResume? s tid = some (entryView e)) : ∃ w ∈ failWrappers, e.returnPoint.rip.toNat = w.sys + 2 := by
  rcases held.1.1.1 _ shown with ⟨bad,_⟩ | ⟨w,mem,_,_,_,⟨bad,_⟩ | ⟨_,pc,_⟩⟩
  · cases bad
  · cases bad
  · exact ⟨w,mem,pc⟩

private structure FromContext (q r : Resume) : Prop where
  reg : ∀ reg : Syntax.Reg, Syntax.Reg.rax.fin.val ≠ reg.fin.val → r.ctx.get reg = q.ctx.get reg
  number : ∀ pc ∈ issuePcs, atNumber r pc → atNumber q pc ∧ r.ctx.get .rax = q.ctx.get .rax
  reads : pcReads q.pc r.pc

private theorem context {s tid p j r} (origin : ResumeOrigin s tid r) (held : Holds rules tid p (.reporter j) s)
    (normal : ∀ t e, s.external.task? tid = some t → t.phase ≠ .interrupted e Syscalls.Errno.ERESTART_RESTARTBLOCK) :
    ∃ q, taskResume? s tid = some q ∧ FromContext q r := by
  cases origin with
  | saved shown => exact ⟨_,shown,fun _ _ => rfl,fun _ _ atPc => ⟨atPc,rfl⟩,sameReads _⟩
  | completed e v shown =>
    obtain ⟨w,mem,addr⟩ := pending_site held shown
    refine ⟨_,shown,?_,?_,sameReads _⟩
    · intro reg neq
      simp only [contextView,entryView,SyscallEntry.complete,Machine.ThreadContext.get,
        Machine.ThreadContext.set,Vector.getElem_set_ne _ _ neq]
    · intro pc site atPc
      rcases atPc with ⟨_,ip⟩ | ⟨bad,_⟩
      · change e.returnPoint.rip.toNat = pc at ip
        exact ((by decide +kernel : ∀ x ∈ issuePcs, ∀ w ∈ failWrappers, x ≠ w.sys + 2)
          pc site w mem (ip.symm.trans addr)).elim
      · cases bad
  | restarted t e code found ph =>
    have shown : taskResume? s tid = some (entryView e) := by simp [taskResume?,entryView,found,ph]
    obtain ⟨w,mem,addr⟩ := pending_site held shown
    have small := (by decide +kernel : ∀ w ∈ failWrappers, w.sys + 2 < 2^64) w mem
    have repr : e.returnPoint.rip = BitVec.ofNat 64 (w.sys + 2) := BitVec.toNat_inj.mp (addr.trans (Nat.mod_eq_of_lt small).symm)
    have rew : (e.returnPoint.rip - (2 : BitVec 64)).toNat = w.sys := by
      rw [repr]; exact (by decide +kernel : ∀ v ∈ failWrappers, (BitVec.ofNat 64 (v.sys + 2) - 2).toNat = v.sys) w mem
    refine ⟨_,shown,?_,?_,?_⟩
    · intro reg apart
      simp only [contextView,entryView,rewindContext,SyscallEntry.complete,Machine.ThreadContext.get,
        Machine.ThreadContext.set,Vector.getElem_set_ne _ _ apart]
    · intro pc listed atPc
      rcases atPc with ⟨_,ip⟩ | ⟨bad,_⟩
      · change (e.returnPoint.rip - (2 : BitVec 64)).toNat = pc at ip
        have eq := rew.symm.trans ip
        refine ⟨.inr ⟨rfl,addr.trans (congrArg (· + 2) eq)⟩,?_⟩
        have ne : code.val ≠ Syscalls.Errno.ERESTART_RESTARTBLOCK.val :=
          fun h => normal _ _ found ((Subtype.ext h) ▸ ph)
        simp [contextView,entryView,rewindContext,Machine.ThreadContext.get,Machine.ThreadContext.set,ne]
      · cases bad
    · change pcReads e.returnPoint.rip.toNat (e.returnPoint.rip - (2 : BitVec 64)).toNat
      rw [addr,rew]
      exact (by decide +kernel : ∀ v ∈ failWrappers, pcReads (v.sys + 2) v.sys) w mem

/-- A kernel edge that restores a saved reporter context preserves the status descriptor,
marker byte, wrapper arguments and return word. A restarted write or pause reuses its saved
number and arguments. A completed syscall exposes its result at RET. -/
theorem context_operands {s u tid p j} (held : Holds rules tid p (.reporter j) s)
    (orig : ∀ r, taskResume? u tid = some r → ResumeOrigin s tid r)
    (read : ∀ r, taskResume? u tid = some r → ∀ addr, taskByte u tid addr = taskByte s tid addr)
    (normal : ∀ t e, s.external.task? tid = some t → t.phase ≠ .interrupted e Syscalls.Errno.ERESTART_RESTARTBLOCK)
    (stack : ∀ q, taskResume? s tid = some q → q.ctx.get .rsp = setupSp q.pc)
    (session : SessionFrame s tid p) (args : SavedOperands s tid p) :
    (∀ r, taskResume? u tid = some r → r.ctx.get .rsp = setupSp r.pc) ∧ SessionFrame u tid p ∧ SavedOperands u tid p := by
  have fromRow r hr := context (orig r hr) held normal
  refine ⟨?_,session.transport ?_ (fun r hr _ => read r hr _),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro r hr
    obtain ⟨q,hq,c⟩ := fromRow r hr
    exact (c.reg .rsp (by decide)).trans ((stack q hq).trans c.reads.1)
  · intro r hr
    obtain ⟨q,hq,c⟩ := fromRow r hr
    exact ⟨q,hq,c.reg .rbx (by decide)⟩
  · intro r hr atPc
    obtain ⟨q,hq,c⟩ := fromRow r hr
    obtain ⟨old,reg⟩ := c.number 0x400190 (by decide +kernel) atPc
    exact (congrArg BitVec.toNat reg).trans (args.dupNumber _ hq old)
  · intro svc r hr atPc
    obtain ⟨q,hq,c⟩ := fromRow r hr
    have member : svc.wrapper.sys ∈ issuePcs := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨svc,svc.listed,rfl⟩)
    obtain ⟨old,reg⟩ := c.number _ member atPc
    exact (congrArg BitVec.toNat reg).trans (args.serviceNumbers svc q hq old)
  · intro r hr atPc
    obtain ⟨q,hq,c⟩ := fromRow r hr
    exact (congrArg BitVec.toNat (c.reg .rdi (by decide))).trans (args.reporterFd q hq (c.reads.2.1 atPc))
  · intro r hr w member atPc
    obtain ⟨q,hq,c⟩ := fromRow r hr
    have pos := c.reads.2.2.1 w member (atPc.imp_right And.right)
    rw [c.reg .rsp (by decide)]
    exact fun k hk => (read r hr _).trans (args.reporterReturn q hq w member (.inl pos) k hk)
  · intro r hr
    obtain ⟨q,hq,c⟩ := fromRow r hr
    obtain ⟨lea,push,write⟩ := args.markerArgs q hq
    rw [c.reg .rsi (by decide),c.reg .rdx (by decide),c.reg .rsp (by decide)]
    refine ⟨fun ip => lea ((c.reads.2.2.2.1 (ip ▸ (by decide : 0x405dc8 ∈ markerPcs))).trans ip),
      fun ip => push ((c.reads.2.2.2.1 (ip ▸ (by decide : 0x405dcd ∈ markerPcs))).trans ip),
      fun pos => write (c.reads.2.2.2.2 pos)⟩
  · intro r hr
    obtain ⟨q,hq,c⟩ := fromRow r hr
    obtain ⟨body,write⟩ := args.markerByte q hq
    rw [c.reg .rsp (by decide),c.reg .rsi (by decide),c.reg .rbp (by decide)]
    exact ⟨fun pos => (read r hr _).trans (body ((c.reads.2.2.2.1 pos).symm ▸ pos)),
      fun pos => (read r hr _).trans (write (c.reads.2.2.2.2 pos))⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep
