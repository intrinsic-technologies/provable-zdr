import ProvableZdr.Gate.Proof.Sub.SealSite.PlainKillRejected

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Sub.Kept
open Pid1OpenSites.Launch

/-- The three carried calls on the kill walk and the values needed at their returns. -/
inductive KCall (st : BitVec 32) (e : SyscallEntry) : Lv → Prop where
  | kill (ret : e.returnPoint.rip = 0x400297) (nr : (Engine.syscallNumber e.context).toNat = 62) :
      KCall st e .k0
  | wait (ret : e.returnPoint.rip = 0x400272) (nr : (Engine.syscallNumber e.context).toNat = 61)
      (slot : (Engine.syscallArguments e.context).arg2 = 0x447bb0)
      (child : (Engine.syscallArguments e.context).arg1 = e.context.get .r13) : KCall st e .k0
  | marker (ret : e.returnPoint.rip = 0x4000d0) (nr : (Engine.syscallNumber e.context).toNat = 0)
      (slot : (Engine.syscallArguments e.context).arg2 = 0x447bb0)
      (one : (Engine.syscallArguments e.context).arg3 = 1)
      (status : (e.context.get .rbp).setWidth 32 = st) (ptr : e.context.get .r13 = 0x447bb0) :
      KCall st e .w3

private theorem atKill {st mb pc reg zf cf j} (k : KStage st mb pc reg zf cf j)
    (ip : pc = 0x400295) : j = .k0 := by subst pc; cases k <;> simp_all

private theorem atWait {st mb pc reg zf cf j} (k : KStage st mb pc reg zf cf j)
    (ip : pc = 0x400270) : j = .k0 ∧ reg .rsi = 0x447bb0 ∧ reg .rdi = reg .r13 := by
  subst pc; cases k <;> simp_all

private theorem atMarker {st mb pc reg zf cf j} (k : KStage st mb pc reg zf cf j)
    (ip : pc = 0x4000ce) : j = .w3 ∧ (reg .rbp).setWidth 32 = st ∧ reg .r13 = 0x447bb0 ∧
      reg .rdx = 1 ∧ reg .rsi = 0x447bb0 := by subst pc; cases k <;> simp_all

theorem killW_call (source : ReachedSource) {h s w task entry st mb j} (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (onRow : ∃ p ∈ KillW.live ++ KillW.anchors, onSpan h (Pid1Prov.savedIssueContext entry) p)
    (stage : KStage st mb (Pid1Prov.savedIssueContext entry).RIP (Pid1Prov.savedIssueContext entry).get
      (fl (Pid1Prov.savedIssueContext entry)).ZF (fl (Pid1Prov.savedIssueContext entry)).CF j) :
    KCall st entry j := by
  obtain ⟨pc, ret, regs, _⟩ := Sub.Pid1Stack.measured_of_carries (source inv).machine found carries
  have ip : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - 2 = pc
    rw [ret]; exact BitVec.add_sub_cancel _ _
  obtain ⟨p, hp, lo, hi, _⟩ := onRow
  change p.lo ≤ (Pid1Prov.savedIssueContext entry).RIP.toNat at lo
  change (Pid1Prov.savedIssueContext entry).RIP.toNat ≤ p.hi at hi
  rw [ip] at lo hi
  have table : (KillW.live ++ KillW.anchors).all (fun span => Coverage.syscallRows.all (fun pair =>
    !(decide (span.lo ≤ pair.1) && decide (pair.1 ≤ span.hi)) ||
    decide (pair = (0x400295, 62) ∨ pair = (0x400270, 61) ∨ pair = (0x4000ce, 0)))) = true := by
    decide +kernel
  have row := List.all_eq_true.mp (List.all_eq_true.mp table p hp) _ regs.row
  simp only [lo, hi, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    decide_eq_true_eq, Prod.mk.injEq] at row
  rcases row with ⟨addr, nr⟩ | ⟨addr, nr⟩ | ⟨addr, nr⟩
  · have pc' := ip_of addr
    cases atKill stage (ip.trans pc')
    exact .kill (by rw [ret, pc']; decide) nr
  · have pc' := ip_of addr
    obtain ⟨rfl, slot, child⟩ := atWait stage (ip.trans pc')
    exact .wait (by rw [ret, pc']; decide) nr slot child
  · have pc' := ip_of addr
    obtain ⟨rfl, status, ptr, one, slot⟩ := atMarker stage (ip.trans pc')
    exact .marker (by rw [ret, pc']; decide) nr slot one status ptr

/-- The marker read can only modify the status slot, beyond the spilled record pointer. -/
theorem marker_spill_kept (source : ReachedSource) {h s w d u es task entry st}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (nr : (Engine.syscallNumber entry.context).toNat = 0)
    (slot : (Engine.syscallArguments entry.context).arg2 = 0x447bb0)
    (one : (Engine.syscallArguments entry.context).arg3 = 1) (mem : KMem st s .w3) :
    KMem st u .w3 := by
  have keep := carried_bytes (Q := fun a => 0x447b98 ≤ a ∧ a < 0x447ba0) source
    (fun _ _ => by omega) inv step found carries (by
      simp only [AvoidRel.SyscallWriteDisjoint, nr, slot, one]
      exact ⟨by decide, fun i _ => by change ¬ (0x447b98 ≤ 0x447bb0 + i ∧ 0x447bb0 + i < 0x447ba0); omega⟩)
  exact Word.of_bytes mem fun k hk => keep _ (by change k < 8 at hk; omega)

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
