import ProvableZdr.Gate.Proof.Sub.ChildExec.SetupReturn

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census CallSetup

private theorem call_class {addr site} (found : postCall? addr = some site) :
    offPc site.entry.toNat || limits.any (fun c => c.pc == addr && site.entry == 0x400120) := by
  unfold postCall? at found
  split at found <;> cases found <;> rfl

private theorem push_keeps {s u : KernelState} {tid} (c : LimitCall) (v : BitVec 64)
    (put : u.external = memStore s.external 0x4479c8 v) (old : Payload s tid c) : Payload u tid c := by
  have apart : ∀ k : Fin 8, ∀ n : Fin 16,
      ((0x4479c8 : BitVec 64) + BitVec.ofNat 64 k.val).toNat % BackingStore.pageSize ≠
      (0x447bb0 + n.val) % BackingStore.pageSize := by decide +kernel
  intro n hn
  have bound : n < 16 := by cases c <;> exact hn
  exact (taskByte_word_apart v put (fun k => apart k ⟨n,bound⟩)).trans (old n hn)

section
variable {s u : KernelState} {tid p i es} (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (step : Engine.step P s (.run i) = .next u es)

include path ref step

theorem call_rows {site} (facts : PreExecRunFacts s tid p) (old : Rows s tid)
    (found : postCall? s.RIP = some site) : Rows u tid := by
  obtain ⟨low,write⟩ := facts.post.push (Option.isSome_of_eq_some found)
  have img := (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
  obtain ⟨_,ran,ip,_,put,_,_,_⟩ := region_call_step site ref (user_execution_lookup ref) img i (path.cpu.ready ref i) rfl low write
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) (s.RIP + 5)
  have view := live_frame ref (put.trans back)
  intro r shown
  cases Option.some.inj (view.symm.trans shown)
  rcases Bool.or_eq_true_iff.mp (call_class found) with away | active
  · apply Row.off
    change Off u.RIP.toNat
    rw [ip]; exact off_of_check away
  · obtain ⟨c,_,eq⟩ := List.any_eq_true.mp active
    obtain ⟨atCall,entry⟩ := Bool.and_eq_true_iff.mp eq
    have pc := (beq_iff_eq.mp atCall).symm
    have src : (live s).pc = c.pc.toNat := congrArg BitVec.toNat pc
    have ready := (old _ (resume_live ref)).body c .call (by rw [src]; cases c <;> rfl)
    obtain ⟨_,run,_,caller,_⟩ := limit_caller_at_call c ref (user_execution_lookup ref) img i
      (path.cpu.ready ref i) pc ready.2.2 low write
    obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans run)
    have ptr : s.regValue .rsi = 0x447bb0 := ready.2.1
    rw [ptr] at caller
    have addr : pushAddr s = 0x4479c8 := by
      rw [pushAddr,path.stack_at ref,pc,setupSp,ite_eq_right (by cases c <;> decide)]; rfl
    rw [addr] at put
    have loc : (live u).pc ∈ ChildService.limit.wrapper.pcs := by
      change u.RIP.toNat ∈ _
      rw [ip,beq_iff_eq.mp entry]; decide
    exact .wrapperOnly loc (push_keeps c _ put ready.1) (caller _ view loc)

theorem jump_rows {site} (found : postJump? s.RIP = some site) : Rows u tid := by
  obtain ⟨_,ran,_,same,_,next⟩ := region_jump site.form ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) rfl site.checked
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  intro r shown
  cases Option.some.inj ((live_frame ref same).symm.trans shown)
  apply Row.off
  change Off u.RIP.toNat
  have away {addr site} (pos : postJump? addr = some site) :
      offPc (site.form.target addr).toNat && offPc (addr + BitVec.ofNat 64 site.form.length).toNat := by
    unfold postJump? at pos
    split at pos <;> cases pos <;> rfl
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp (away found)
  rw [next]
  split <;> first | exact off_of_check yes | exact off_of_check no

theorem ret_rows (svc : ChildService) (pc : s.RIP.toNat = svc.wrapper.sys + 2) : Rows u tid := by
  obtain ⟨ret,member,_,ip,same,_⟩ := setup_return svc path ref pc step
  intro r shown
  cases Option.some.inj ((live_frame ref same).symm.trans shown)
  apply Row.off
  change Off u.RIP.toNat
  rw [ip]
  exact off_of_check ((by decide +kernel : ∀ a ∈ setupReturns, offPc a = true) _ member)

theorem arm_rows {j} (held : Holds rules tid p (.setup j) s) (facts : PreExecRunFacts s tid p)
    (loc : ∃ row ∈ armRows, row.1 = s.RIP.toNat) : Rows u tid := by
  obtain ⟨_,_,ran,_,_,_,dest⟩ := fork_dup_run_position held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i)
    (fun pc => ⟨(path.cpu.cpu _ (TaskAt.lookup ref.toTaskAt)).2,facts.dupNumber pc⟩)
    facts.flagWrite facts.dupPush facts.dupFailure loc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact fun r shown => .off (off_of_check ((by decide +kernel :
    ∀ a ∈ forkDestinations, offPc a = true) _ (dest _ shown)))

end
end ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
