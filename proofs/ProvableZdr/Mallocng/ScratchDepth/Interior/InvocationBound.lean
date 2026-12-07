import ProvableZdr.Mallocng.ScratchDepth.Interior.Admitted
import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalStep

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Img

/-- One admitted native invocation traced through each physical prefix. -/
def Walked (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData)) : Prop :=
  ∃ i : Invocation, i.tid = l.tid ∧ i.outer = stack ∧ i.sp = rsp start.machine ∧
    ∀ {now x}, AllocatorInterior l instrs entry start stack now x → WalkState i x ∧ atPrefix l entry = start.machine

/-- Keep the rule chosen at entry available at each physical prefix. -/
theorem admitted_walk_with_rule {f : Sym} {S : CallsSpec false}
    (contract : SatisfiesCalls image f S) (member : f ∈ allocatorNames)
    {l : Launch} {entry : List Decision} {start : State image} {stack : List (Frame KernelData)} {c : S.Ctx} {args t}
    (pre : S.pre c args start.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    {selected rule} (post : ∀ o rs, S.post c o rs → HeapTrace selected rule rs)
    (noExit : ∀ t rs, ¬ S.exit c l.tid t rs) :
    ∃ i : Invocation, i.tid = l.tid ∧ i.outer = stack ∧ i.sp = rsp start.machine ∧ i.rule = rule ∧
      ∀ {now x}, AllocatorInterior l instrs entry start stack now x → WalkState i x ∧ atPrefix l entry = start.machine := by
  let i : Invocation := ⟨S,c,l.tid,stack,rsp start.machine,selected,rule,post,noExit⟩
  obtain ⟨n,segments⟩ := contract.callSteps pre enter
  have suffix : i.Suffix n [] t := segments instrs.knows instrs.lifting l.tid run.current only _ recordReply []
  have live := (i.usable (Shifted.start t) (running_relation ag run).boundary suffix).fn enter member
  have active := Active.enterFn (layout := imageLayout) enter live member floor .root (AtDepth.start start.machine)
  have callers : Callers imageLayout.member stack t.stack := by
    obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some enter
    exact .root
  have init : WalkState i start := .user ag run only ⟨quiet,kvm,sockets,zombies⟩ (.start t) suffix active callers
  refine ⟨i,rfl,rfl,rfl,rfl,?_⟩
  intro now x inside
  induction inside with
  | entryState _ eqn => exact ⟨init,eqn⟩
  | step _ before go ih =>
    exact ⟨ih.1.step (fun input thread out deq running ret => before ⟨input,thread,out,deq,running,ret⟩) go,ih.2⟩

/-- An entry-anchored native call proof and the linked allocator layout bound
    every physical prefix strictly before execution of the matching RET. -/
theorem admitted_walk {f : Sym} {S : CallsSpec false}
    (contract : SatisfiesCalls image f S) (member : f ∈ allocatorNames)
    (environment : ∀ c args k, S.pre c args k → CurrentQuiet k ∧ NoKvm k)
    (trace : ∀ c, ∃ selected rule, ∀ o rs, S.post c o rs → HeapTrace selected rule rs)
    (noExit : ∀ c tid t rs, ¬ S.exit c tid t rs) : AdmittedProperty f S Walked := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies
  obtain ⟨quiet,kvm⟩ := environment c args _ pre
  obtain ⟨_,_,post⟩ := trace c
  obtain ⟨i,tid,outer,sp,_,states⟩ := admitted_walk_with_rule (entry := entry) contract member
    pre enter ag run only floor quiet kvm sockets zombies post (noExit c l.tid)
  exact ⟨i,tid,outer,sp,states⟩

theorem Walked.stackBound {l entry start stack} (walked : Walked l entry start stack) :
    AllocatorStackBound l instrs entry start stack := by
  obtain ⟨i,_,_,sp,walk⟩ := walked
  intro now x inside
  obtain ⟨state,anchor⟩ := walk inside
  rw [inside.physical.2,anchor]
  change (rsp x.machine).toNat ≤ (rsp start.machine).toNat
  rw [←sp]
  exact state.bound

/-- An entry-anchored native call proof and the linked allocator layout bound
    every physical prefix strictly before execution of the matching RET. -/
theorem admitted_of_contract {f : Sym} {S : CallsSpec false}
    (contract : SatisfiesCalls image f S) (member : f ∈ allocatorNames)
    (environment : ∀ c args k, S.pre c args k → CurrentQuiet k ∧ NoKvm k)
    (trace : ∀ c, ∃ selected rule, ∀ o rs, S.post c o rs → HeapTrace selected rule rs)
    (noExit : ∀ c tid t rs, ¬ S.exit c tid t rs) : AdmittedStackBound f S := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies
  exact (admitted_walk contract member environment trace noExit l entry start stack c args t
    pre enter ag run only floor sockets zombies).stackBound

end ProvableZdr.Mallocng.ScratchDepth.Interior
