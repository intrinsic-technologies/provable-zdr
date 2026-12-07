import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadSlot
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.LedgerCalls
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Resources
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ReadEndsLedger

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ForkHistory Pid1OpenSites

/-- The key and access flags of a pipe description installed in PID 1's slot. -/
structure PipeSlot (s : KernelState) (fd : Nat) (key : OpenFileId) (pipe : PipeId) (flags : BitVec 32) : Prop where
  held : ∃ t tbl ent f, s.external.task? pid1 = some t ∧ s.external.fileTable? t.fileTable = some tbl ∧
    tbl.descriptors.get? fd = some ent ∧ ent.openFileId = key ∧
    s.external.openFiles.openFiles.get? key = some f ∧ f.target = .pipe pipe ∧ f.status = flags

theorem PipeSlot.key {s fd key id st} (slot : PipeSlot s fd key id st) :
    descriptorId s pid1 fd = some key := by
  obtain ⟨t,tbl,e,_,found,row,look,rfl,_,_,_⟩ := slot.held
  simp only [descriptorId,found,row,look,Option.bind_some,Option.bind_eq_bind,Option.pure_def]

theorem PipeSlot.through {s u : KernelState} {fd key id st S}
    (eq : Pid1FdsEqExcept S s.external u.external) (keep : ¬S fd)
    (slot : PipeSlot s fd key id st) : PipeSlot u fd key id st := by
  obtain ⟨t,tbl,ent,f,atT,atTbl,atEnt,rfl,atF,target,flags⟩ := slot.held
  obtain ⟨t',atU,table,_⟩ := eq.task _ atT
  obtain ⟨tbl',atTbl',«slots»,_⟩ := eq.table _ _ atT atTbl
  obtain ⟨f',atF',st',tg⟩ := eq.openForth _ _ _ _ _ keep atT atTbl atEnt atF
  exact ⟨_,_,_,_,atU,table ▸ atTbl',(«slots» _ keep).trans atEnt,rfl,atF',
    ChildReadEnds.pipe_of_targetKept tg target,st'.trans flags⟩

/-- A successful allocation selects free slots. Outside a close of this descriptor,
all four descriptor-changing syscalls therefore preserve this installed description. -/
theorem pipeSlotStep {h s w d u es fd key id flags} (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es) (slot : PipeSlot s fd key id flags)
    (keep : ∀ a (ref : KernelData.PendingSyscall s.external pid1), d = .reply a →
      s.external.pendingSyscall? pid1 = some ref → Engine.syscallNumber ref.entry.context = 3 →
      ((Engine.syscallArguments ref.entry.context).arg1.setWidth 32).toNat ≠ fd) :
    PipeSlot u fd key id flags := by
  have mi := inv.machineInv
  have same (eq : Pid1FdsEq s.external u.external) : PipeSlot u fd key id flags :=
    slot.through (eq := Pid1FdsEqExcept.of_fdsEq (S := fun _ => False) eq) (fun h => h)
  cases hd : fdReply ⟨s,d,u,es⟩ with
  | none => exact same (fdsEq_of_skip descriptorFrame inv mi step hd)
  | some call =>
    cases d <;> try cases hd
    rename_i answers
    simp only [fdReply] at hd
    split at hd <;> try contradiction
    obtain ⟨ref,pending,hc⟩ := Option.bind_eq_some_iff.mp hd
    split at hc <;> try contradiction
    rename_i member
    obtain ⟨_,cur,t,tbl,found,row,r,ran,fin⟩ := fdReply_run inv mi step pending member
    obtain ⟨_,_,e,_,atT,atTbl,lookup,_,_,_,_⟩ := slot.held
    cases Option.some.inj (found.symm.trans atT)
    cases Option.some.inj (row.symm.trans atTbl)
    have occupied : tbl.occupied fd = true := by simp only [FileTable.occupied,lookup,Option.isSome_some]
    have excl {x} (free : tbl.occupied x = false) : fd ≠ x := fun h => by rw [← h,occupied] at free; contradiction
    have use {S} (eq : Pid1FdsEqExcept S s.external r.kernel) (untouched : ¬S fd) :=
      slot.through (u := u) (eq.trans_fdsEq fin) untouched
    have agree := ledgerAt inv inv.sourceFacts.prefixMachine descriptorFrame
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with op | op | op | op
    · rw [show Engine.syscallNumber ref.entry.context = 2 from BitVec.eq_of_toNat_eq op] at ran
      obtain ⟨v,out,_,failed | ⟨x,f,_,low,_,eq⟩⟩ := pid1_open_execute cur inv.endpoint.noKvm agree.noReserved ran
      · exact same (failed.2.2.trans fin)
      · exact use eq (excl (low _ _ found row).1)
    · have num : Engine.syscallNumber ref.entry.context = 3 := BitVec.eq_of_toNat_eq op
      rw [num] at ran
      obtain ⟨v,out,_,_,_,⟨_,eq,_⟩ | ⟨_,_,eq,_,_⟩⟩ :=
        pid1_close_execute cur inv.endpoint.noKvm mi.sockets agree.noReserved ran
      · exact same (eq.trans fin)
      · exact use eq (Ne.symm (keep _ ref rfl pending num))
    · rw [show Engine.syscallNumber ref.entry.context = 41 from BitVec.eq_of_toNat_eq op] at ran
      obtain ⟨v,out,_,_,failed | ⟨x,_,_,_,low,_,eq⟩⟩ := pid1_socket_execute cur inv.endpoint.noKvm agree.noReserved ran
      · exact same (failed.2.2.trans fin)
      · exact use eq (excl (low _ _ found row).1)
    · rw [show Engine.syscallNumber ref.entry.context = 293 from BitVec.eq_of_toNat_eq op] at ran
      obtain ⟨v,out,_,failed | ⟨_,x,y,_,low,_,_,_,eq⟩⟩ := pid1_pipe2_fds cur inv.endpoint.noKvm agree.noReserved ran
      · exact same (failed.2.trans fin)
      · obtain ⟨free,_,free',_⟩ := low _ _ found row
        have different := excl free
        apply use eq
        intro atFd
        rcases atFd with h | h
        · exact different h
        · subst y
          simp [FileTable.occupied] at free'
          exact Bool.noConfusion (free'.symm.trans (Std.TreeMap.mem_iff_contains.mp
            (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some lookup))))

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
