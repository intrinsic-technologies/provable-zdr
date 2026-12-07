import ProvableZdr.Gate.Census.Prov.PrepFlag
import ProvableZdr.Gate.Census.Rows.F4011a0P09
import ProvableZdr.Gate.Proof.Pid1Prov.ForkMonitorSource
import ProvableZdr.Gate.Census.Prov.LastBranch

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov Receive
open X86 X86Proofs X86.UserProcess

private def jumps : List Nat := [0x402c21,0x402c36,0x402c47,0x4033e9,0x403415]

private def jump (pc : Nat) : JumpForm :=
  if pc = 0x403415 then .jmp32 0x291
  else .jcc32 (if pc = 0x4033e9 then 5 else 8) (BitVec.ofNat 32 (0x4036ab - (pc+6)))

private theorem atJump {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (listed : s.RIP.toNat ∈ jumps) (ran : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.regValue .r13 = s.regValue .r13 := by
  obtain ⟨lo,hi,check⟩ := (by decide +kernel : ∀ n ∈ jumps, 0x400000 ≤ n ∧ n < 0x407000 ∧
    (jump n).check (BitVec.ofNat 64 n) = true) _ listed
  obtain ⟨_,ext,regs,_⟩ := jumpForm_step_exact (jump s.RIP.toNat) inv.endpoint.refined.machine sel lo hi
    (by simpa using check) ran
  exact ⟨by unfold KernelTables; rw [ext],congrArg (fun rs => rs[13]) regs⟩

set_option maxRecDepth 8192 in
/-- The actual instruction that reached the CONFIG load when the preparation byte
is clear. The first pipe-error and write-error jumps preserve a byte set before them. -/
theorem configArrival_of_clear {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (atRead : parentAt s 0x4036ab) (clear : (s.regValue .r13).extractLsb' 0 8 = 0) :
    ∃ pre e idle i, h = pre ++ e :: idle ∧ e.decision = .run i ∧ Control.selected e.before ∧
      e.before.RIP.toNat ∈ [0x402c36,0x402c47,0x403415,0x4036a8] ∧
      (∀ x ∈ idle, idleAt x 0x4036ab) ∧ SameProcessView e.after s := by
  obtain ⟨pre,e,idle,v,i,split,before,run,sel,step,_,quiet,incoming⟩ :=
    lastBranch inv src.extra.transfers src.prefixMachine (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) atRead
  obtain ⟨⟨_,extra⟩,_⟩ := src.past split
  have choices : e.before.RIP.toNat ∈ jumps ∨ e.before.RIP = 0x4036a8 := by
    rcases incoming with next | direct
    · change previousStart 0x4036ab = some e.before.RIP.toNat at next
      rw [show previousStart 0x4036ab = some 0x4036a8 by decide +kernel] at next
      exact .inr (BitVec.toNat_inj.mp (Option.some.inj next).symm)
    · exact .inl ((by decide +kernel : ∀ n ∈ gateDirectSources 0x4036ab, n ∈ jumps) _ direct)
  have outside : ¬ ChildWindow e.before.RIP.toNat := by
    rcases choices with sites | one
    · exact (by decide +kernel : ∀ n ∈ jumps, ¬ ChildWindow n) _ sites
    · rw [one]; decide +kernel
  have view (tables : KernelTables e.before e.after) : SameProcessView e.after s := by
    apply (privconst% ProvableZdr.Gate.Contracts.CallSetup.LastProtected ProvableZdr.Gate.Proof.CallSetup.recorded_idle_view)
      (last_segment (e := e) (split ▸ inv.reached)).2 ((dispatcher_solo before.endpoint sel outside).of_tables tables)
    exact fun x mem => (quiet x mem).1
  rcases choices with listed | skip
  · obtain ⟨tables,same⟩ := atJump before sel listed step
    have carries := view tables
    have start : (e.before.regValue .r13).extractLsb' 0 8 = 0 := by
      rw [register_view carries,same] at clear; exact clear
    have impossible (write : Bool) (matchPC : e.before.RIP = if write then 0x4033e9 else 0x402c21) : False := by
      have bad := preparationFlag_at_errorBranch write before extra.transfers ⟨_,Control.activeContext sel.1 sel.2,matchPC⟩
      exact (by decide : (1 : BitVec 8) ≠ 0) (bad.symm.trans start)
    refine ⟨pre,e,idle,i,split,run,sel,?_,quiet,carries⟩
    simp only [jumps,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with a | b | c | d | f
    · exact (impossible false (BitVec.toNat_inj.mp a)).elim
    · simp [b]
    · simp [c]
    · exact (impossible true (BitVec.toNat_inj.mp d)).elim
    · simp [f]
  · obtain ⟨_,_,ext⟩ := F4011a0P09.row4036a8.step before.endpoint.refined.machine sel skip step
    exact ⟨pre,e,idle,i,split,run,sel,by simp [skip],quiet,view (by unfold KernelTables; rw [ext])⟩

end ProvableZdr.Gate.Proof.Pid1Prov
