import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Heap

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

open ScratchDepth.Interior

namespace StartBody

theorem applyAtRoot {l row r} (a : ChatRoot.Admitted l row r)
    {P : Launch → List Decision → State Img.image → List (Frame KernelData) → Prop}
    (malloc : AdmittedProperty "malloc" (mallocSpec replyRule) P)
    (free : AdmittedProperty "free" (freeSpec replyRule) P) :
    P l r.invocation.key.entry r.invocation.start r.invocation.stack := by
  have prop : AdmittedProperty r.site.fn r.site.spec P := by
    cases r.site <;> first | exact malloc | exact free
  obtain ⟨t, enter, run⟩ := a.entered
  exact prop _ _ _ _ _ _ t a.pre enter a.agrees run a.phys.only a.floor
    a.phys.kernel.socketAbsent a.phys.noExternalZombie

private theorem walked {l row r} (a : ChatRoot.Admitted l row r) :
    Walked l r.invocation.key.entry r.invocation.start r.invocation.stack := by
  apply applyAtRoot a
  · exact admitted_walk (public_malloc_of_impl (Malloc.Public.malloc_satisfies replyRule)) (by decide)
      (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
      (fun c => ⟨c.call.mem.current,replyRule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
  · exact admitted_walk (public_free_satisfies replyRule) (by decide)
      (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
      (fun c => ⟨c.call.mem.current,replyRule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)

end StartBody

/-- Open the native cursor on the exact paid heap. -/
theorem startBody {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) : StartBody l ds := by
  intro r a
  have cert : AdmittedReturn r.site.fn r.site.spec (fun l e x st c =>
      ScratchDepth.Interior.Observe.Facts l e x st ∧ NativeReturn l e x st r.site.spec c ∧
      AllocatorPhysical l e x st) := by
    cases r.site <;> first | exact mallocAtEntry replyRule | exact freeAtEntry replyRule
  obtain ⟨t, enter, run⟩ := a.entered
  obtain ⟨obs, native, phys⟩ := cert _ _ _ _ _ _ t a.pre enter a.agrees run a.phys.only
    a.floor a.phys.kernel.socketAbsent a.phys.noExternalZombie
  refine ⟨a, native, StartBody.walked a, obs, phys, a.live.inside,
    ⟨by simp, by simp, fun _ => a.paid.closed⟩, by simp, [], by simp, ?_⟩
  intro entry stop rest eqn lt
  have sub : stop <+: r.invocation.key.entry := ⟨rest, by simpa using eqn.symm⟩
  exact (Nat.not_lt_of_ge sub.length_le lt).elim

end ProvableZdr.Llama2c.Parts.Heap
