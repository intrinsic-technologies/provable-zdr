import ProvableZdr.Llama2c.CallLegs.InvocationReceipts

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs

/-- A schedule or timer expiry can visit a public entry more than once
    before its first instruction. Every such prefix has its own key. -/
structure SameCaller (l : Launch) (root alias_ : HeapInvocation) : Prop where
  stack : alias_.stack = root.stack
  caller : alias_.key.caller = root.key.caller
  rsp : reg (atPrefix l alias_.key.entry) .rsp = reg (atPrefix l root.key.entry) .rsp
  word : memLoad (atPrefix l alias_.key.entry).external (reg (atPrefix l alias_.key.entry) .rsp) 64 =
    memLoad (atPrefix l root.key.entry).external (reg (atPrefix l root.key.entry) .rsp) 64

/-- Timer expiry preserves the exact return word at a repeated public entry. -/
theorem SameCaller.ofTimers {l : Launch} {root alias_ : HeapInvocation} (stack : alias_.stack = root.stack)
    (caller : alias_.key.caller = root.key.caller)
    (rsp : reg (atPrefix l alias_.key.entry) .rsp = reg (atPrefix l root.key.entry) .rsp)
    (times : TimersExpired (atPrefix l root.key.entry).external (atPrefix l alias_.key.entry).external) :
    SameCaller l root alias_ := by
  refine ⟨stack,caller,rsp,?_⟩
  rw [rsp]
  have kept {a b} (history : TimersExpired a b) (p : BitVec 64) : memLoad b p 64 = memLoad a p 64 := by
    induction history with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  exact kept times _

def atDecision (p : List Decision) (x : State Img.image) (d : Decision) (y : State Img.image)
    (a : HeapInvocation) : InvocationReturn := ⟨a,p,x,d,y⟩

/-- At the actual hardware RET, seal all repeated visits to this call. The
    enclosing calloc remains live when the return belongs to its nested malloc. -/
theorem aliasesAtRet {l row now x d y root aliases enclosing pending}
    (ledger : InvocationLedger l row now x ((aliases ++ [root]) ++ enclosing) pending)
    (same : ∀ a ∈ aliases, SameCaller l root a)
    (none : OrdinaryTravel.NoEntry l now (now ++ [d]))
    (ret : AllocatorRetDecision l root.stack x d)
    (outer : ∀ a ∈ enclosing, ¬AllocatorRetDecision l a.stack x d)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [])
    (actual : (atDecision now x d y root).Physical l) :
    InvocationLedger l row (now ++ [d]) y enclosing (atDecision now x d y root :: pending) := by
  have returned (a) (mem : a ∈ aliases ++ [root]) : AllocatorRetDecision l a.stack x d := by
    rcases List.mem_append.mp mem with alias_ | last
    · exact (same a alias_).stack ▸ ret
    · exact List.mem_singleton.mp last ▸ ret
  have next := ledger.atRet (aliases ++ [root]) none returned outer go
  change InvocationLedger l row (now ++ [d]) y enclosing
    (((aliases ++ [root]).map (atDecision now x d y)) ++ pending) at next
  simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] at next
  refine ⟨next.live,fun r hr => next.first r (List.mem_append_right _ hr),?_⟩
  intro paid
  apply next.log
  intro r hr
  rcases List.mem_append.mp hr with alias_ | remaining
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp alias_
    have matching := same a ha
    exact ⟨matching.caller ▸ actual.1,
      actual.2.1.trans (congrArg (· + 8) matching.rsp.symm),actual.2.2.trans matching.word.symm⟩
  · exact paid r remaining

end ProvableZdr.Llama2c.RunState.Machine
