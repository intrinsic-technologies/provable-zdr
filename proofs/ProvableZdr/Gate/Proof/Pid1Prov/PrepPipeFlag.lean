import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeContinuation

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov Receive X86 X86Proofs X86.UserProcess
open F4011a0P06

private inductive Segment where | first | second | third

private def Segment.path : Segment → InstructionPath
  | .first => ⟨fun j => BitVec.ofNat 64 ([0x402c21,0x402c27,0x402c2e].getD j 0),2⟩
  | .second => ⟨fun j => BitVec.ofNat 64 ([0x402c33,0x402c36,0x402c3c,0x402c3f].getD j 0),3⟩
  | .third => ⟨fun j => BitVec.ofNat 64 ([0x402c44,0x402c47].getD j 0),1⟩

private def RegisterOrigin (pc : BitVec 64) (h : List Edge) (s : KernelState) : Prop :=
  ∃ pre e rest, h = pre ++ e :: rest ∧ Control.selected e.before ∧ e.before.RIP = pc ∧
    s.regValue .r13 = e.before.regValue .r13

private def keepsPCs : List Nat := [0x402c21,0x402c27,0x402c33,0x402c36,0x402c3c,0x402c44]

private theorem kept {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (site : s.RIP.toNat ∈ keepsPCs) (ran : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.regValue .r13 = s.regValue .r13 := by
  have rows : ∀ n ∈ keepsPCs, n ∈ [0x402c21,0x402c36] ∨
      n ∈ [row402c27,row402c33,row402c3c,row402c44].map (fun r => r.pc.toNat) := by decide +kernel
  rcases rows _ site with branch | normal
  · exact (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ConfigArrival ProvableZdr.Gate.Proof.Pid1Prov.atJump)
      inv on ((by decide +kernel : ∀ n ∈ [0x402c21,0x402c36], n ∈ _) _ branch) ran
  · obtain ⟨r,listed,pc⟩ := List.mem_map.mp normal
    have unchanged : Component.reg 13 ∉ (r.effect (attemptState s i.bits)).components := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl
    obtain ⟨eff,_,ext⟩ := r.step inv.endpoint.refined.machine on (BitVec.toNat_inj.mp pc).symm ran
    exact ⟨by unfold KernelTables; rw [ext],eff.agrees.agree (.reg 13) unchanged rfl⟩

private theorem segmentOrigin (part : Segment) {h s w k} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (pos : 0 < k) (bound : k ≤ part.path.steps) (here : parentAt s (part.path.pc k)) :
    RegisterOrigin (part.path.pc 0) h s := by
  refine (quietField_of_arrivals (b := part.path) PriorTransfers
    (fun {h e} old {pre x tail} split => old (pre := pre) (post := tail ++ [e]) (by simp [split]))
    (fun old prior => old.noExceptional prior (by cases part <;> unfold ProtectedInterior <;> decide +kernel)
      (by cases part <;> decide +kernel)) (by cases part <;> decide +kernel)
    (fun prior sel pc => dispatcher_solo prior.endpoint sel (by rw [pc]; cases part <;> decide +kernel))
    (fun _ => RegisterOrigin (part.path.pc 0)) ?_ ?_ past inv pos bound here).2
  · rintro j hist e view _ _ ⟨pre,x,rest,cut,on,pc,reg⟩
    exact ⟨pre,x,rest ++ [e],by simp [cut],on,pc,(congrArg (fun t => t.regValue .r13) view.cpu).trans reg⟩
  · intro j hist t v i u es prior on pc previous ran _
    have measured : ∀ j : Fin part.path.steps, (part.path.pc j.val).toNat ∈ keepsPCs := by cases part <;> decide +kernel
    obtain ⟨tables,same⟩ := kept prior on (pc ▸ measured j) ran
    refine ⟨tables,?_⟩
    by_cases zero : j.val = 0
    · exact ⟨hist,_,[],rfl,on,zero ▸ pc,same⟩
    · obtain ⟨pre,e,rest,cut,sel,atRoot,reg⟩ := previous (Nat.pos_of_ne_zero zero)
      exact ⟨pre,e,rest ++ [⟨t,.run i,u,es⟩],by simp [cut],sel,atRoot,same.trans reg⟩

private theorem prefixInputs {h s w pre e tail} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) (cut : h = pre ++ e :: tail) :
    (∃ v, Invariant installed pre e.before v) ∧ SourceFacts pre e.before ∧ PreparationHistory pre := by
  obtain ⟨v,arch⟩ := inv.prefix pre.length e (by simp [cut])
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past cut
  exact ⟨⟨v,by simpa [cut] using arch⟩,⟨mi,extra,fun {p x rest} eq =>
    src.past (pre := p) (tail := rest ++ e :: tail) (by simp [cut,eq])⟩,
    fun {p x rest} eq => stages (pre := p) (tail := rest ++ e :: tail) (by simp [cut,eq])⟩

private abbrev SetAt (pc : BitVec 64) : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → PreparationHistory h → parentAt s pc →
    (s.regValue .r13).extractLsb' 0 8 = 1

private theorem along (part : Segment) (k : Nat) (pos : 0 < k) (bound : k ≤ part.path.steps)
    (initial : SetAt (part.path.pc 0)) : SetAt (part.path.pc k) := by
  intro h s w inv src stages here
  obtain ⟨pre,e,tail,cut,on,pc,reg⟩ := segmentOrigin part inv src.extra.transfers pos bound here
  obtain ⟨⟨_,prior⟩,facts,chain⟩ := prefixInputs inv src stages cut
  rw [reg]
  exact initial prior facts chain ⟨_,Control.activeContext on.1 on.2,pc⟩

private theorem across {caller target : BitVec 64} (member : target.toNat ∈ [0x402c33,0x402c44])
    (prev : previousStart target.toNat = some caller.toNat) (initial : SetAt caller) : SetAt target := by
  intro h s w inv src stages here
  obtain ⟨pre,f,body,ret,idle,_,_,cut,_,on,atCall,_,_,_,_,_,_,reg⟩ := pipeContinuationCaller_of_table inv src stages member here
  obtain ⟨⟨_,prior⟩,facts,chain⟩ := prefixInputs inv src stages cut
  rw [reg]
  exact initial prior facts chain ⟨_,Control.activeContext on.1 on.2,BitVec.toNat_inj.mp (Option.some.inj (atCall.symm.trans prev))⟩

/-- Both later pipe error branches carry the byte set after the first pipe
returned. The second and third allocations each preserve their own caller's R13. -/
private theorem bothFlags : SetAt 0x402c36 ∧ SetAt 0x402c47 := by
  have first : SetAt 0x402c21 := fun inv src _ here => preparationFlag_at_errorBranch false inv src.extra.transfers here
  have secondCall : SetAt 0x402c2e := along .first 2 (by decide) (by decide) first
  have secondRet : SetAt 0x402c33 := across (by decide) (by decide +kernel) secondCall
  have thirdCall : SetAt 0x402c3f := along .second 3 (by decide) (by decide) secondRet
  have thirdRet : SetAt 0x402c44 := across (by decide) (by decide +kernel) thirdCall
  exact ⟨along .second 1 (by decide) (by decide) secondRet,along .third 1 (by decide) (by decide) thirdRet⟩

/-- The R13 error flag at each of the two later pipe branches, at the actual
source state occurring in this history. -/
theorem laterPipeFlags_of_table {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) (site : parentAt s 0x402c36 ∨ parentAt s 0x402c47) :
    (s.regValue .r13).extractLsb' 0 8 = 1 :=
  site.elim (bothFlags.1 inv src stages) (bothFlags.2 inv src stages)

/-- Invert a specified visit to the CONFIG load. A caller can use the very
visit identified by its own fork history or monitor cut. -/
theorem closeJump_before_config_of_table {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) (atRead : parentAt s 0x4036ab) (clear : (s.regValue .r13).extractLsb' 0 8 = 0) :
    ∃ pre jump idle i, h = pre ++ jump :: idle ∧ jump.decision = .run i ∧ Control.selected jump.before ∧
      jump.before.RIP = 0x403415 ∧ (∀ x ∈ idle, idleAt x 0x4036ab) ∧ SameProcessView jump.after s := by
  obtain ⟨pre,e,idle,i,cut,choice,on,sites,silent,view⟩ := configArrival_of_clear inv src atRead clear
  refine ⟨pre,e,idle,i,cut,choice,on,?_,silent,view⟩
  obtain ⟨⟨_,prior⟩,facts,chain⟩ := prefixInputs inv src stages cut
  have no : e.before.RIP ≠ 0x4036a8 := fun eq => noPrepXor_of_table prior facts chain
    ⟨_,Control.activeContext on.1 on.2,eq⟩
  have failed (bad : e.before.RIP.toNat = 0x402c36 ∨ e.before.RIP.toNat = 0x402c47) : False := by
    have flag := laterPipeFlags_of_table prior facts chain (bad.imp
      (fun p => ⟨_,Control.activeContext on.1 on.2,BitVec.toNat_inj.mp p⟩)
      (fun p => ⟨_,Control.activeContext on.1 on.2,BitVec.toNat_inj.mp p⟩))
    have run := (last_segment (e := e) (cut ▸ inv.reached)).1
    have reg := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ConfigArrival ProvableZdr.Gate.Proof.Pid1Prov.atJump)
      prior on ((by decide +kernel : ∀ n ∈ [0x402c36,0x402c47], n ∈ _) _ (by simpa using bad)) (choice ▸ run)
    have actual := (congrArg (fun t => t.regValue .r13) view.cpu).trans reg.2
    rw [actual,flag] at clear
    cases clear
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sites
  rcases sites with a | b | c | d
  · exact (failed (.inl a)).elim
  · exact (failed (.inr b)).elim
  · exact BitVec.toNat_inj.mp c
  · exact (no (BitVec.toNat_inj.mp d)).elim

/-- At a fork issue the executed CONFIG load follows the post-close jump.
The monitor implication refers to this same visit and this pending fork. -/
theorem closeJump_at_fork_of_table {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ pre jump idle read tail i, h = pre ++ jump :: (idle ++ read :: tail) ∧
      jump.decision = .run i ∧ Control.selected jump.before ∧ jump.before.RIP = 0x403415 ∧
      (∀ x ∈ idle, idleAt x 0x4036ab) ∧ SameProcessView jump.after read.before ∧
      Control.selected read.before ∧ read.before.RIP = 0x4036ab ∧ (∃ j, read.decision = .run j) ∧
      (read.before.regValue .r13).extractLsb' 0 8 = 0 ∧ Launch.StartingPost (pre ++ jump :: idle) ∧
      (ActiveSetupPassed (pre ++ jump :: idle) → configPointer read.before = 0x44e008 →
        memLoad read.before.external 0x44e038 64 = 500200 →
        ∃ i input output status req weights q keys kill reply,
          (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧
          (monAt installed h).session.phase = .forking keys i kill reply ∧ q.t.isSome = true ∧ q.child = none ∧
          q.pipes[0]? = some input ∧ q.pipes[1]? = some output ∧ q.pipes[2]? = some status ∧
          ChildFds.ForkRequest h i req weights) := by
  obtain ⟨front,read,tail,cut,on,pc,executed,clear,monitor⟩ := monitorChannels_at_fork_of_table inv src pending nr
  obtain ⟨⟨_,prior⟩,facts,chain⟩ := prefixInputs inv src stages cut
  obtain ⟨pre,jump,idle,i,split,choice,sel,ip,quiet,view⟩ := closeJump_before_config_of_table prior facts chain
    ⟨_,Control.activeContext on.1 on.2,pc⟩ clear
  have start := (prepJoinChecks_of_table (stages cut) on).1 pc
  exact ⟨pre,jump,idle,read,tail,i,by simp [cut,split],choice,sel,ip,quiet,view,on,pc,executed,clear,
    split ▸ start,split ▸ monitor start⟩

end ProvableZdr.Gate.Proof.Pid1Prov
