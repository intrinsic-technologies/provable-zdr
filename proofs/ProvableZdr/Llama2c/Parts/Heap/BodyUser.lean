import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Heap

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

open ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

namespace BodyUser

private theorem allocatorReach {f : Sym} (member : f ∈ allocatorNames) (k : Nat) :
    Certificates.ChatCode.ReachExt.chatReach f k := by
  have ne : f ≠ "printf_core" := fun eqn => by
    subst f
    exact (by decide : "printf_core" ∉ allocatorNames) member
  simp [Certificates.ChatCode.ReachExt.chatReach]

private theorem stackOfCallers {outer st}
    (base : ChatStack outer) (calls : Callers imageLayout.member outer st) : ChatStack st := by
  induction calls with
  | root => exact base
  | @call f k pc st member _ ih =>
    obtain ⟨frames,rfl,labels⟩ := ih
    refine ⟨.call f k pc :: frames,rfl,?_⟩
    intro fr mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨f,k,pc,rfl,.inr member,allocatorReach member k⟩
    · exact labels fr tail

private theorem closureAt {l row q x r active} (b : ChatBody l row q x r active) :
    ∃ C : ClosureCertificate, ClosureWrites C ∧ C.Location l.tid r.invocation.stack x := by
  obtain ⟨t,enter,run⟩ := b.admitted.entered
  have a := b.admitted
  have pre := a.pre
  cases r with
  | mk inv site c pos visits =>
    cases site <;> first
      | exact ⟨MallocReach.certificate, WriteForms.mallocWrites,
          (malloc_interiorPC MallocReach.certificate (by decide) replyRule l _ _ _ c _ t
            pre enter a.agrees run a.phys.only a.floor a.phys.kernel.socketAbsent
            a.phys.noExternalZombie b.inside).1⟩
      | exact ⟨FreeReach.certificate, WriteForms.freeWrites,
          (free_interiorPC replyRule l _ _ _ c _ t pre enter a.agrees run a.phys.only
            a.floor a.phys.kernel.socketAbsent a.phys.noExternalZombie b.inside).1⟩

end BodyUser

/-- Decode and frame one user instruction in the recorded native body. -/
theorem bodyUser {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pureLocal : ChatPureLocal) : BodyUser l ds := by
  intro q x r active b
  obtain ⟨i,tid,outer,_,states⟩ := b.walked
  have state := (states b.inside).1
  have ag : Agrees Img.instrs.lifting x := by
    cases state with
    | user agrees _ _ _ _ _ _ _ => exact agrees
    | pending _ _ call _ _ _ _ => exact call.agrees
  refine ⟨fun _ go => b.observe.observed b.inside go, ?_, ChatReplay.ofLabels pureLocal ag ?_⟩
  · intro y input u v run next go
    obtain ⟨_,_,entryRun⟩ := b.admitted.entered
    have physical := b.physical (b.admitted.phys.toPhysicalFacts entryRun.current) b.inside
    obtain ⟨C,writes,loc⟩ := BodyUser.closureAt b
    obtain ⟨z,fired,running,agrees⟩ := Img.instrs.run_step next ag run input
    rw [go] at fired
    cases fired
    exact (writes.run loc ag run agrees running next physical.apart).2
  · intro _ u run
    rw [←tid] at run
    cases state with
    | user _ actual _ _ _ _ head calls =>
      cases actual.position.symm.trans run.position
      exact ⟨.inr head.member, BodyUser.allocatorReach head.member _,
        BodyUser.stackOfCallers (outer ▸ b.admitted.callers) calls⟩
    | pending _ _ call _ _ _ _ => cases call.pending.position.symm.trans run.position

end ProvableZdr.Llama2c.Parts.Heap
