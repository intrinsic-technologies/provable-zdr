import ProvableZdr.Gate.Proof.Pid1Prov.ClockEpisode
import ProvableZdr.Gate.Census.Prov.ClockPrelude
import ProvableZdr.Gate.Contracts.CallSetup.WrapperFirst

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CryptoBridge CallSetup Census Census.Prov X86Proofs X86.UserProcess

private theorem retiredOutside {s : KernelState} (ret : Pid1Phase.RetSuccessor s) :
    ¬(s.RIP ∈ clockPrelude.sites ∨ s.RIP = clockPrelude.issue) := by
  have checked : ((clockPrelude.issue :: clockPrelude.sites).map BitVec.toNat).all
      (fun n => Qemu.image.byte (0x23000 + (n - 0x400000)) != 0xc3) = true := by decide +kernel
  intro present
  have member : s.RIP ∈ clockPrelude.issue :: clockPrelude.sites := List.mem_cons.mpr present.symm
  exact (bne_iff_ne.mp (List.all_eq_true.mp checked _ (List.mem_map_of_mem member))) ret.2.2

/-- The clock return, its issue/reply and the passive interleavings after its RET. -/
theorem clockInvocation_at_continuation {h s w} (inv : Invariant installed h s w) (episode : ClockEpisode h) :
    ∃ pre push body ret tail, h = pre ++ push :: (body ++ ret :: tail) ∧ push.before.RIP = 0x4036db ∧
      Control.selected push.before ∧ (∃ i, push.decision = .run i) ∧ push.call = none ∧ push.after.external.drivers.nsmRequests = push.before.external.drivers.nsmRequests ∧
      Solo pid1 push.after ∧ push.after.RIP = clockPrelude.entry ∧ FrameInterval body [] ∧
      FirstWrapperReply clockPrelude ⟨push,5⟩ body ret.before ∧
      (∃ i, ret.decision = .run i) ∧ Control.selected ret.before ∧ ret.after.RIP = 0x4036e0 ∧
      (∀ e ∈ tail, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) ∧
      ∀ e ∈ tail, SameProcessView e.before e.after := by
  obtain ⟨pre,⟨⟨k,d,a,events⟩,len⟩,body,ret,tail,i,j,c,cut,prior,on,ip,choose,ordinary,interval,
    chosen,user,opcode,after,_,quiet,views⟩ := episode.matched
  change d = .run j at choose
  subst d
  let push : Edge := ⟨k,.run j,a,events⟩
  change h = pre ++ push :: (body ++ ret :: tail) at cut
  change Invariant installed pre k c at prior
  change Control.selected k at on
  change k.RIP = 0x4036db at ip
  change Ordinary pid1 k j a at ordinary
  have run := (last_segment (e := push) (cut ▸ inv.reached)).1
  have silent : events = [] := (Step.Result.next.inj (run.symm.trans ordinary.step)).2
  subst events
  let through := pre ++ push :: body
  have split : h = through ++ ret :: tail := by simp [through,cut]
  obtain ⟨v,archived⟩ := inv.prefix through.length ret (by rw [split]; simp)
  have before : Invariant installed through ret.before v := by simpa [split] using archived
  have sp : stackPtr k = 0x4479d0 := BitVec.toNat_inj.mp (prior.endpoint.refined.machine.dispatcher.stack _
    (Control.activeContext on.1 on.2) (.inl (by change 0x4011b1 ≤ k.RIP.toNat ∧ k.RIP.toNat ≤ 0x4057e4; rw [ip]; decide)))
  have slot : pushAddr k = 0x4479c8 := by change stackPtr k - 8 = _; rw [sp]; rfl
  have solo := dispatcher_solo prior.endpoint on (by rw [ip]; decide +kernel)
  have direct : gateCallLength k.RIP.toNat = some 5 := by rw [ip]; decide +kernel
  have target : relativeBranchAt k.RIP.toNat = some clockPrelude.entry := by rw [ip]; decide +kernel
  have issued := wrapper_first_issue_reply clockPrelude before solo ordinary direct target
    (by rw [slot]; decide) (by rw [slot]; decide) user (retiredOutside opcode)
  obtain ⟨row,_,atPC,_⟩ := gateCallSite_of_length direct
  have tabs := (row.enter prior.endpoint.refined.machine on atPC ordinary.step).2.2.2.1
  have child := solo.of_tables tabs
  have dest := (F4011a0P09.step4036db prior on ip ordinary.step).2.2.1
  exact ⟨pre,push,body,ret,tail,cut,ip,on,⟨j,rfl⟩,rfl,tabs.project (fun k => k.drivers.nsmRequests) (fun _ _ => rfl),child,dest,interval,issued,⟨i,chosen⟩,user,after,quiet,views⟩

end ProvableZdr.Gate.Proof.Pid1Prov
