import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageFallthrough

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census CallSetup

private theorem call_table {addr site} (found : postCall? addr = some site) :
    ∃ k : Index, addr.toNat = callPc k ∧ place addr.toNat = .before k.val ∧
      place site.entry.toNat = .wrapper (service k) ∧ site.entry.toNat ≠ (service k).wrapper.sys + 2 := by
  unfold postCall? at found
  split at found <;> cases found
  all_goals first
    | exact ⟨0,rfl,rfl,rfl,by decide⟩
    | exact ⟨1,rfl,rfl,rfl,by decide⟩
    | exact ⟨2,rfl,rfl,rfl,by decide⟩
    | exact ⟨3,rfl,rfl,rfl,by decide⟩
    | exact ⟨4,rfl,rfl,rfl,by decide⟩
    | exact ⟨5,rfl,rfl,rfl,by decide⟩
    | exact ⟨6,rfl,rfl,rfl,by decide⟩
    | exact ⟨7,rfl,rfl,rfl,by decide⟩

theorem call_position {s u tid p i es xs site} (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (facts : PreExecRunFacts s tid p)
    (old : Positions s tid xs) (found : postCall? s.RIP = some site)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  obtain ⟨k,atCall,source,dest,entry⟩ := call_table found
  obtain ⟨low,write⟩ := facts.post.push (Option.isSome_of_eq_some found)
  obtain ⟨_,ran,target,sp,put,_,bytes,_⟩ := child_call_rel32 ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) rfl
    site.text site.allowed (site.target ▸ site.low) low write
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have ip := target.trans site.target
  obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) (s.RIP + 5)
  have inner : ¬ s.RIP.toNat < 0x401000 := atCall ▸
    (by decide +kernel : ∀ j : Index, ¬ callPc j < 0x401000) k
  have push : pushAddr s = 0x4479c8 := by rw [pushAddr,path.stack_at ref,setupSp,ite_eq_right inner]; rfl
  have repr : (BitVec.add s.RIP 5).toNat = callPc k + 5 := by
    refine (BitVec.toNat_add s.RIP (5 : BitVec 64)).trans ?_
    rw [atCall]
    exact Nat.mod_eq_of_lt ((by decide +kernel : ∀ j : Index, callPc j + 5 < 2^64) k)
  change taskBytes u tid (stackPtr u).toNat (leBytes 8 (BitVec.add s.RIP 5).toNat) at bytes
  rw [sp,push,repr] at bytes
  have seen := old _ (resume_live ref)
  change At s tid xs (live s) (place s.RIP.toNat) at seen
  rw [source] at seen
  intro r shown
  cases Option.some.inj ((live_frame ref (put.trans back)).symm.trans shown)
  change At u tid xs (live u) (place u.RIP.toNat)
  rw [ip,dest]
  exact ⟨k,rfl,bytes,by rw [ite_eq_right (fun h => entry ((congrArg BitVec.toNat ip).symm.trans h.1))]; exact seen⟩

theorem wrapper_ret_place (svc : ChildService) (post : svc.region = .post) :
    place (svc.wrapper.sys + 2) = .wrapper svc := by cases svc <;> first | rfl | cases post

theorem ret_position {s u tid i es xs} (svc : ChildService) (post : svc.region = .post)
    (path : PathState s tid) (ref : KernelData.UserExecution s.external tid) (old : Positions s tid xs)
    (pc : s.RIP.toNat = svc.wrapper.sys + 2) (step : Engine.step P s (.run i) = .next u es) :
    Positions u tid xs := by
  have before := old _ (resume_live ref)
  change At s tid xs (live s) (place s.RIP.toNat) at before
  rw [pc,wrapper_ret_place svc post] at before
  obtain ⟨k,_,word,after_⟩ := before
  rw [ite_eq_left ⟨pc,rfl⟩] at after_
  have inner : s.RIP.toNat < 0x401000 := by rw [pc]; cases svc <;> decide
  have sp : stackPtr s = 0x4479c8 := by rw [path.stack_at ref,setupSp,ite_eq_left inner]
  obtain ⟨_,run,ip,_⟩ := post_ret_exact svc ((by decide +kernel : ∀ j : Index, callPc j + 5 ∈ postPcs) k)
    (by rw [sp]; exact word) ref (user_execution_lookup ref) (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
    i (path.cpu.ready ref i) pc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  obtain ⟨_,_,_,_,same,rax⟩ := setup_return svc path ref pc step
  intro r shown
  cases Option.some.inj ((live_frame ref same).symm.trans shown)
  change At u tid xs (live u) (place u.RIP.toNat)
  rw [ip,(by decide +kernel : ∀ j : Index, place (callPc j + 5) = if j.val < 7 then .test (j.val + 1) else .past) k]
  split
  · rename_i lt
    exact fun ok => after_ lt ((congrArg BitVec.msb rax).symm.trans ok)
  · trivial

theorem arm_position {s u tid p j i es xs} (path : PathState s tid) (ref : KernelData.UserExecution s.external tid)
    (held : Holds rules tid p (.setup j) s) (facts : PreExecRunFacts s tid p)
    (old : Positions s tid xs) (loc : ∃ row ∈ armRows, row.1 = s.RIP.toNat)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  obtain ⟨_,_,ran,_,_,_,dest⟩ := fork_dup_run_position held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i)
    (fun pc => ⟨(path.cpu.cpu _ (TaskAt.lookup ref.toTaskAt)).2,facts.dupNumber pc⟩)
    facts.flagWrite facts.dupPush facts.dupFailure loc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  obtain ⟨row,mem,pc⟩ := loc
  have before := old _ (resume_live ref)
  change At s tid xs (live s) (place s.RIP.toNat) at before
  rw [←pc,(by decide +kernel : ∀ row ∈ armRows, place row.1 = .before 0) _ mem] at before
  intro r shown
  rcases (by decide +kernel : ∀ a ∈ forkDestinations, place a = .before 0 ∨ place a = .past) _ (dest _ shown) with h | h
  · rw [h]; exact before
  · rw [h]; trivial

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
