import ProvableZdr.Gate.Proof.Pid1Prov.PrepSites
import ProvableZdr.Gate.Census.Prov.PrepWrappers
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census.Prov Launch X86 X86Proofs

private theorem pendingByte {h s u d es a} (src : SourceFacts h s)
    {c : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some c)
    (zombies : VM.NoExternalZombie s.external)
    (disj : AvoidRel.SyscallWriteDisjoint configByte s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context))
    (step : Engine.step P s d = .next u es) (watched : configByte a) :
    Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup c
  by_cases reply : ∃ answers, d = .reply answers
  · obtain ⟨answers,rfl⟩ := reply
    have pk := src.extra.prefixData src.machine
    obtain ⟨rel,_⟩ := avoidRel_nonPid1Run (Q := configByte) pk src.extra.noKvmDevice src.machine
      (fun _ eq => by cases eq) (fun _ call _ _ saved => by cases Option.some.inj (pending.symm.trans saved); exact disj)
      (fun _ _ _ _ eq => by cases eq) step
    exact rel.bytes pk a (by unfold Pid1BssAddress; unfold configByte at watched; omega) watched
  · exact (pending_nonreply_silent_prep src.machine c.selected found phase zombies (fun a eq => reply ⟨a,eq⟩) step).1.gateByte a

private theorem onSolo {h s u d es a} (src : SourceFacts h s) (solo : Solo pid1 s)
    (step : Engine.step P s d = .next u es)
    (run : ∀ i, d = .run i → Engine.step P s (.run i) = .next u es → Control.gateByte u a = Control.gateByte s a) :
    Control.gateByte u a = Control.gateByte s a := by
  by_cases ran : ∃ i, d = .run i
  · obtain ⟨i,rfl⟩ := ran; exact run i rfl step
  · exact (nonrun_solo_silent_prep src.machine solo (fun i eq => ran ⟨i,eq⟩) step).1.gateByte a

private theorem mapMember {pc : BitVec 64} {pcs : List (BitVec 64)} {rows : List Nat}
    (member : pc ∈ pcs) (inside : ∀ n ∈ pcs.map BitVec.toNat, n ∈ rows) : pc.toNat ∈ rows :=
  inside _ (List.mem_map_of_mem member)

/-- Every accepted decision within request preparation after the spill preserves both
CONFIG words. This covers all three pipe allocations, the input write and close,
both memsets, every wrapper RET, and passive decisions in live and pending states. -/
theorem prepStage_configByte_of_table {h s w d u es a} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (stage : PrepStage h s) (later : ∀ i, d = .run i → Control.selected s → s.RIP.toNat ≠ 0x402bdf)
    (step : Engine.step P s d = .next u es) (watched : configByte a) :
    Control.gateByte u a = Control.gateByte s a := by
  have body (solo : Solo pid1 s) (site : s.RIP.toNat ∈ prepPCs) :=
    onSolo src solo step (fun i eq ran => prepRun_configByte_of_table inv (.inPrep stage) (selected_of_solo_prep solo)
      site (later i eq (selected_of_solo_prep solo)) ran watched)
  have wrapper (solo : Solo pid1 s) (site : s.RIP.toNat ∈ prepWrapperPCs) :=
    onSolo src solo step (fun _ _ ran => prepWrapper_gateByte inv (selected_of_solo_prep solo) site ran a)
  cases stage with
  | pipes pipes =>
    cases pipes with
    | prePipe1 solo _ site _ _ _ _ _ _ _ => exact body solo (mapMember site (by decide +kernel))
    | inMemset1 solo _ ms slot _ _ _ regs =>
      exact onSolo src solo step (fun _ _ ran => prepMemset_configByte_of_table inv solo (.inl ⟨rfl,rfl⟩) ms regs slot ran watched)
    | inMemset2 solo _ ms slot _ _ regs _ =>
      exact onSolo src solo step (fun _ _ ran => prepMemset_configByte_of_table inv solo (.inr ⟨rfl,rfl⟩) ms regs slot ran watched)
    | inPipe2Pre _ solo _ st _ _ => exact wrapper solo (mapMember st.pc (by decide +kernel))
    | inPipe2Ret _ solo _ ip _ _ _ _ _ => exact wrapper solo (by rw [ip]; decide +kernel)
    | inPipe2Pending which _ pend _ =>
      obtain ⟨c,found,nr,a1,_⟩ := pend.call
      apply pendingByte src found pend.zombies _ step watched
      rw [nr]
      change ∀ j < 8, ¬ configByte ((Engine.syscallArguments c.entry.context).arg1.toNat+j)
      rw [a1]; cases which <;> unfold configByte <;> intro j small <;> simp [Pipe2Which.fildes] <;> omega
    | postPipe which solo _ _ _ _ st => cases which <;> exact body solo (mapMember st.1 (by decide +kernel))
  | format f => cases f with
    | f1 st | f2 st => exact body st.solo (mapMember st.inPCs (by decide +kernel))
  | writeSetup st | postWrite _ st | wipeClose _ st | toClock st =>
    exact body st.solo (mapMember st.inPCs (by decide +kernel))
  | inWritePre solo _ ex => obtain ⟨_,_,_,_,_,_,_,st,_⟩ := ex; exact wrapper solo (mapMember st.pc (by decide +kernel))
  | inClosePre solo _ ex => obtain ⟨_,_,_,_,_,st,_⟩ := ex; exact wrapper solo (mapMember st.pc (by decide +kernel))
  | inWriteRet _ solo _ ip _ _ _ _ _ _ | inCloseRet solo _ ip _ _ _ =>
    exact wrapper solo (by rw [ip]; decide +kernel)
  | inWritePending _ ex =>
    obtain ⟨_,_,_,_,pend⟩ := ex
    obtain ⟨c,found,nr,_⟩ := pend.call
    exact pendingByte src found pend.zombies (nr ▸ True.intro) step watched
  | inClosePending _ ex =>
    obtain ⟨_,_,_,pend⟩ := ex
    obtain ⟨c,found,nr,_⟩ := pend.call
    exact pendingByte src found pend.zombies (nr ▸ True.intro) step watched

end ProvableZdr.Gate.Proof.Pid1Prov
