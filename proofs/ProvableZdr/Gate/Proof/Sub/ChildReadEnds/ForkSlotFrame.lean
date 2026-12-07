import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkWaitStep
import ProvableZdr.Gate.Proof.Sub.Kept.SlotCallsIssue
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlot
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Contracts.Reply Census Census.Prov Kept

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- The three instructions that write the PID word in the fork-to-wait region. -/
def writers : List Nat := [0x4037bc,0x403874,0x40042e]

private def wordRow : Row where
  anchors := []
  live := []
  bytes := [(0x451098,0x4510a0)]

private def inRegion (pc : Nat) : Bool := forkWaitSpans.any (fun sp => sp.has pc)

private theorem writes_checked : WriteCensus.All.allEntries.all (fun r =>
    !inRegion r.1.toNat || writers.contains r.1.toNat || writeOK wordRow r.1.toNat r.2) = true := by
  decide +kernel

/-- Every other store in the measured region misses all eight bytes. -/
theorem own_word {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (old : ForkWaitState h s) (notWriter : s.RIP.toNat ∉ writers)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ j < 8, Control.gateByte u (0x451098 + j) = Control.gateByte s (0x451098 + j) := by
  obtain ⟨sp, mem, pos⟩ := old _ (here_capture on)
  have inside : inRegion s.RIP.toNat = true := List.any_eq_true.mpr ⟨sp,mem,has_of_on pos⟩
  have bh : ∀ p ∈ forkWaitSpans, 0x400000 ≤ p.lo ∧ p.hi < 0x407000 := by decide
  have gate := inv.endpoint.refined.machine.gateAt on (Nat.le_trans (bh _ mem).1 pos.1)
    (Nat.lt_of_le_of_lt pos.2.1 (bh _ mem).2)
  intro j hj
  refine own_bytes_of_ok (r := wordRow) inv (parts_of_src src) (@past_of_src _ _ src) on
    (gate_reached_of_gateInstruction gate) (fun wk row => ?_) step _ ?_
  · have ok := List.all_eq_true.mp writes_checked _ row
    have ne : writers.contains s.RIP.toNat = false := by simpa using notWriter
    simpa only [inside, ne, Bool.not_true, Bool.false_or] using ok
  · exact ⟨(0x451098,0x4510a0), by decide, by omega, by omega⟩

private theorem issue_arguments {h s w en} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (saved : SavedEntry s en) :
    ∃ g z v, Invariant installed g z v ∧ SourceFacts g z ∧ Control.selected z ∧
      z.RIP = (Pid1Prov.savedIssueContext en).RIP ∧
      Engine.syscallArguments en.context = Engine.syscallArguments (ThreadContext.capture z) := by
  obtain ⟨g,x,tail,interval⟩ := entry_interval inv.reached saved
  obtain ⟨w0, prior⟩ := inv.prefix g.length x (by rw [interval.split]; simp)
  have prior : Invariant installed g x.before w0 := by simpa [interval.split] using prior
  have past := src_prefix src interval.split
  obtain ⟨_, rec, ret⟩ := interval.issuedSaved prior past.machine
  obtain ⟨i, run, on, rfl⟩ := parentInstruction_source rec
  have ran := run ▸ interval.step
  rcases pid1_run_row_or_syscall prior on ran with row | ⟨t, entry, found, ph, issued⟩
  · obtain ⟨t, after, phase⟩ := interval.after
    exact (interval.before ⟨t,row.task ▸ after,phase⟩).elim
  · obtain ⟨t', after, state | ⟨wait,blocked⟩⟩ := interval.after
    · cases Option.some.inj (after.symm.trans found)
      cases Task.Phase.syscall.inj (state.symm.trans ph)
      refine ⟨g, x.before, w0, prior, past, on, ?_, issued.arguments⟩
      change _ = en.returnPoint.rip - 2
      rw [ret, BitVec.add_sub_cancel]
    · cases Option.some.inj (after.symm.trans found)
      rw [ph] at blocked; contradiction

private theorem bounds_at_saved {h s w t en} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : ForkWaitState h s) (row : s.external.task? pid1 = some t)
    (state : t.phase = .syscall en ∨ ∃ wait, t.phase = .blocked en wait) :
    AvoidRel.SyscallWriteDisjoint MTruncate.ChildSlotAddress s.external
      (Engine.syscallNumber en.context) (Engine.syscallArguments en.context) := by
  have carries : Coverage.Carries t.phase en := state.elim Or.inl (fun b => Or.inr (Or.inl b))
  obtain ⟨pc, ret, regs, _⟩ := Pid1Stack.measured_of_carries src.machine row carries
  have ip : (Pid1Prov.savedIssueContext en).RIP = pc := by
    change en.returnPoint.rip - 2 = pc
    rw [ret]; exact BitVec.add_sub_cancel _ _
  obtain ⟨sp, mem, lo, hi, _⟩ := old _ (.inr ⟨t,en,row,carries,rfl⟩)
  rw [ip] at lo hi
  have casesAt : ∀ sp ∈ forkWaitSpans, ∀ r ∈ Coverage.syscallRows, sp.lo ≤ r.1 → r.1 ≤ sp.hi →
      r.2 = 3 ∨ r.2 = 62 ∨ (r.2 = 230 ∧ r.1 = 0x400349) ∨ (r.2 = 61 ∧ r.1 = 0x400270) := by decide
  have possibilities := casesAt _ mem _ regs.row lo hi
  dsimp only at possibilities
  rcases possibilities with close | kill | ⟨sleep, site⟩ | ⟨wait, site⟩
  · simp [AvoidRel.SyscallWriteDisjoint, close]
  · simp [AvoidRel.SyscallWriteDisjoint, kill]
  · obtain ⟨g,z,v,prior,past,on,issue,argv⟩ := issue_arguments inv src ⟨t,row,state⟩
    have rip : z.RIP = 0x400349 := issue.trans (ip.trans (BitVec.eq_of_toNat_eq site))
    rw [AvoidRel.SyscallWriteDisjoint, sleep, argv]
    exact SlotCalls.sleep_apart prior past on rip
  · obtain ⟨g,z,v,prior,past,on,issue,argv⟩ := issue_arguments inv src ⟨t,row,state⟩
    have rip : z.RIP = 0x400270 := issue.trans (ip.trans (BitVec.eq_of_toNat_eq site))
    simp only [AvoidRel.SyscallWriteDisjoint, wait]
    exact ⟨.inr (argv ▸ SlotCalls.wait_apart prior past on rip), .inl (regs.wait wait).2⟩

/-- PID-1 kernel replies and retries in the region, as well as child and
scheduler steps, preserve the PID word. The only copy-outs are the wait status
and a possible sleep remainder, both measured outside the slot. -/
theorem peer_word {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : ForkWaitState h s) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s) :
    ∀ j < 8, Control.gateByte u (0x451098 + j) = Control.gateByte s (0x451098 + j) := by
  have bss : ∀ a, MTruncate.ChildSlotAddress a → 0x408000 ≤ a ∧ a < 0x554728 := by
    rintro a (rfl | ⟨l,r⟩) <;> omega
  intro j hj
  apply peer_step_bytes bss inv (parts_of_src src) step notOwn
  · intro pending
    obtain ⟨found, ph, _⟩ := Contracts.Attempt.ref_task pending
    exact bounds_at_saved inv src old found (.inl ph)
  · intro task en wait row ph
    exact src.extra.stop.pid1_blocked_write_disjoint row ph (bounds_at_saved inv src old row (.inr ⟨wait,ph⟩))
  · exact .inr ⟨by omega, by omega⟩

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlot
