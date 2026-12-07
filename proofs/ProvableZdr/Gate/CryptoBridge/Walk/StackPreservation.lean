import ProvableZdr.Gate.CryptoBridge.Walk.PushSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- Check preservation of RSP against the installed row's evaluated effects. -/
def PreservesStack {text} (table : BodyTable text) (pc : BitVec 64) : Prop :=
  ∃ row, table.lookup pc.toNat = some row ∧ ∀ s : KernelState, Component.reg 4 ∉ (row.effect s).components

/-- Carry a stack-depth observation through an already-paired instruction.
The registered effect applies to both ordinary and mid-REP successors. -/
theorem AtPC.withStack {text} {table : BodyTable text} {inside b watch initial small origin f g n m tick pc next depth live after}
    (src : KeyCursor b watch f g n m initial small origin)
    (start : StackPush.Located table inside b watch initial small origin tick live pc depth)
    (finish : AtPC table inside b watch initial small origin (tick+1) next after)
    (kept : PreservesStack table pc) : StackPush.Located table inside b watch initial small origin (tick+1) after next depth := by
  refine ⟨finish.paired, ?_⟩
  intro r p k here
  refine ⟨finish.rip here, ?_⟩
  apply here.afterOne src (fun t _ _ => stackPtr t = stackPtr initial - BitVec.ofNat 64 depth) (fun _ old => old)
  intro r p k prev i
  obtain ⟨t,q,u,owned⟩ := finish.paired.1 prev (Nat.lt_succ_self _) i
  obtain ⟨pcR,sp⟩ := start.position prev
  obtain ⟨_,_,_,_,cur⟩ := prev.cursor src
  obtain ⟨row,lookup,noSP⟩ := kept
  have ip : k.RIP = pc := cur.fullCPU.rip.symm.trans pcR
  exact ⟨t,q,u,owned,(owned.keepsRegister cur.fullCPU (ip ▸ lookup) 4 (noSP _)).trans sp⟩

end ProvableZdr.Gate.CryptoBridge.RegisterEffect
