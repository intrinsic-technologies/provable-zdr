import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigWord
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExecPath

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census.Prov
open Sub.Kept Sub.ExecIsolation.ConfigWord

/-- After the indicated CONFIG store, PID 1 follows the same spans to the fork as
for CONFIG.engine. Its first live boot instruction is the one after this store. -/
def row (store next addr : Nat) : Row where
  anchors := [⟨store,store,[]⟩]
  live := ⟨next,0x400b56,[]⟩ :: engineRow.live.tail
  bytes := [(addr,addr+8)]

/-- The generic CONFIG copy-out exclusion and the measured fork wrapper turn
a closed eight-byte boot-store row into a fork instruction word. -/
theorem at_fork {store next : Nat} {addr : BitVec 64}
    (closed : (row store next addr.toNat).closed = true)
    (lo : 0x44e008 ≤ addr.toNat) (hi : addr.toNat + 8 ≤ 0x44e040)
    (stores : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = store →
      Engine.step P s (.run i) = .next u es → memLoad u.external addr 64 = 65534 ∧ Control.selected u) :
    Sub.ChildExecPath.ForkWord addr.toNat 65534 := by
  intro h s w inv sel pc
  let r := row store next addr.toNat
  have inConfig : Sub.ExecIsolation.ConfigCalls.InConfig r.Q := by
    rintro a ⟨b,mem,lb,ub⟩
    obtain rfl := List.mem_singleton.mp mem
    change addr.toNat ≤ a at lb
    change a < addr.toNat + 8 at ub
    exact ⟨by omega,by omega⟩
  have live : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p := by
    refine ⟨⟨0x400200,0x400216,[]⟩,List.mem_cons_of_mem _ (by decide),?_,?_,List.nil_prefix⟩
    · change 0x400200 ≤ s.RIP.toNat
      rw [pc]; decide
    · change s.RIP.toNat ≤ 0x400216
      rw [pc]; decide
  have low : 0x408000 ≤ addr.toNat := by omega
  have high : addr.toNat + 8 ≤ 0x554728 := by omega
  have load := configWord_of_row r closed rfl rfl rfl rfl inConfig (List.mem_singleton_self _)
    low high stores Pid1Prov.outputSpill inv sel live
  exact WordAt.of_bss_load (u := s) inv.endpoint.refined.machine sel rfl low high load

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
