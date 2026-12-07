import ProvableZdr.Gate.Proof.Sub.Kept.ForkRows
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArmDefs
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Contracts.Cleanup.ForkHistory
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Contracts.CallSetup.RetCensus
import ProvableZdr.Gate.Contracts.CallSetup.VisibleHistory
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.CallSetup.LastArrival
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Proof.Machine.ParentFrame

/-! # Child-arm program facts without `Sub.Kept.OfInv`

Verbatim copies of the lemmas of `Sub/Kept/ChildArm.lean` that `Guard/ChildArmSrc.lean` uses, and
of `Sub.Kept.inv_split` (`Sub/Kept/OfInv.lean`). None of them needs `OfInv`'s source facts, but
both modules import `Machine.HistoryInduction` (`ChildArm` through `OfInv`); importing these copies
instead keeps `Guard.Assemble`'s closure clear of `HistoryInduction` and `PendingFork`. Only
`hidden_install` changes: it is public here (it is private in `ChildArm.lean`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace QuietRest.Uncovered.Guard.ArmSrc
open Sub.Kept

/-- `Sub.Kept.inv_split` (`Sub/Kept/OfInv.lean`): the invariant at the source of an earlier edge. -/
theorem inv_split {h s w pre x tail} (inv : Invariant installed h s w)
    (split : h = pre ++ x :: tail) : ∃ c, Invariant installed pre x.before c := by
  obtain ⟨c, arch⟩ := inv.prefix pre.length x (by simp [split])
  exact ⟨c, by simpa [split] using arch⟩

/-! ## Program facts -/

theorem call_len_4037a5 : gateCallLength 0x4037a5 = some 5 := by decide +kernel

theorem fork_only_row : Coverage.syscallRows.all (fun r => r.2 != 57 || r.1 == 0x400214) = true := by
  decide +kernel

/-- The flow of a measured instruction does not land on `t`. -/
def avoids (t : Nat) : Nat × Flow → Bool
  | (_, .next ts) => !ts.contains t
  | (_, .call a c) => a != t && c != t
  | _ => true

/-- No measured instruction other than the fork SYSCALL lands on `0x400216`. -/
theorem flows_avoid_400216 : successors.all (avoids 0x400216) = true := by decide +kernel

theorem crypto_avoid_400216 : ReleasePC.cryptoCalls.all (fun r => r.2.2 != 0x400216) = true := by
  decide +kernel

/-- The kind of a measured instruction is a RET's. -/
def isRetKind : StepKind → Bool
  | .ord .retPop .ret => true
  | _ => false

theorem isRetKind_eq {k : StepKind} (ok : isRetKind k = true) : k = .ord .retPop .ret := by
  cases k with
  | sys => simp [isRetKind] at ok
  | ord se np => cases se <;> cases np <;> simp_all [isRetKind]

theorem kind_400216 : All.allEntries.all (fun p => p.1 != 0x400216 || isRetKind p.2) = true := by
  decide +kernel


/-- A step from a state hiding PID 1's context to one showing it at `target` completes PID 1's
saved call, whose return point is `target`. -/
theorem hidden_install {h w} {e : Edge} {target : BitVec 64}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (hidden : Control.scrubContext e.before = none) (shown : parentAt e.after target) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      entry.returnPoint.rip = target := by
  obtain ⟨ctx, shownCtx, rip⟩ := shown
  have idle : ¬ Control.selected e.before := fun selected => by
    have live := Control.activeContext selected.1 selected.2
    rw [hidden] at live
    cases live
  have unparked : ∀ task saved, e.before.external.task? pid1 = some task →
      task.phase ≠ .parked saved := by
    intro task saved found phase
    simp [Control.scrubContext, found, phase, bind, Option.bind, pure] at hidden
  have measured : ∀ {held : ThreadContext}, Coverage.Source e.before held →
      ∃ task entry, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
        held.RIP = entry.returnPoint.rip := by
    rintro held (⟨selected, _⟩ | ⟨task, found, phase⟩ | ⟨task, entry, v, found, carries, rfl⟩)
    · exact (idle selected).elim
    · exact (unparked task held found phase).elim
    · exact ⟨task, entry, found, carries, rfl⟩
  have frame := peerContextFrame inv mi step (fun _ _ => idle)
  cases lookup : e.after.external.task? pid1 with
  | none => simp [Control.scrubContext, lookup] at shownCtx
  | some task =>
    cases phase : task.phase with
    | user =>
      by_cases current : e.after.external.current = some pid1
      · have user : (e.after.external.task? pid1).any (fun t => t.phase.isUser) = true := by
          simp [lookup, phase, Task.Phase.isUser]
        have live := Control.activeContext (s := e.after) current user
        obtain rfl : ThreadContext.capture e.after = ctx := Option.some.inj (live.symm.trans shownCtx)
        obtain ⟨held, source, rip', _⟩ := frame.live ⟨current, user⟩
        obtain ⟨t, en, found, carries, r⟩ := measured source
        exact ⟨t, en, found, carries, r.symm.trans (rip'.symm.trans rip)⟩
      · simp [Control.scrubContext, lookup, phase, current, guard, bind, Option.bind] at shownCtx
    | parked saved =>
      have eq : saved = ctx := by
        simpa [Control.scrubContext, lookup, phase, bind, Option.bind, pure] using shownCtx
      subst eq
      obtain ⟨prev, was, kept | ⟨selected, _⟩⟩ := frame.task task lookup
      · rw [phase] at kept
        rcases kept with same | ⟨entry, v, carries, rfl⟩
        · exact (unparked prev _ was same).elim
        · exact ⟨prev, entry, was, carries, rip⟩
      · exact (idle selected).elim
    | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
      simp [Control.scrubContext, lookup, phase, bind, Option.bind] at shownCtx

/-- `Cleanup.reached_fork_test_nonzero` (`Contracts/Cleanup/ForkArrival.lean`, which no longer
builds on the main proof), with its selection step repaired. -/
theorem fork_ret_nonzero {h p resumed middle ret s w answers es i retEvents}
    (inv : Invariant installed (((h ++ [⟨p,.reply answers,resumed,es⟩]) ++ middle) ++ [⟨ret,.run i,s,retEvents⟩]) s w)
    {call : KernelData.PendingSyscall p.external pid1} (pending : p.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (peers : ∀ e ∈ middle, Control.scrubContext e.after = Control.scrubContext e.before)
    (active : Control.selected ret) (atRet : ret.RIP = 0x400216) (atTest : s.RIP = 0x4037aa) :
    s.regValue .rax ≠ 0 := by
  let past := (h ++ [Edge.mk p (.reply answers) resumed es]) ++ middle
  let back := Edge.mk ret (.run i) s retEvents
  have ix : (past ++ [back])[past.length]? = some back := by simp
  obtain ⟨_, prior⟩ := inv.prefix _ _ ix
  have m := prior.endpoint.refined.machine
  have lo : 0x400000 ≤ ret.RIP.toNat := by rw [atRet]; decide
  have hi : ret.RIP.toNat < 0x407000 := by rw [atRet]; decide
  have op : Qemu.image.byte (0x23000 + (ret.RIP.toNat-0x400000)) = 0xc3 := by
    rw [atRet]; decide +kernel
  have ran := Cleanup.reached_member_step inv.reached (List.mem_of_getElem? ix)
  obtain ⟨ip, _, _⟩ := CallSetup.gate_ret_step m active lo hi op ran
  have read := (CallSetup.reached_gate_ret_readable m active lo hi op i).1
  obtain ⟨_, _, n, _, value, range⟩ := Cleanup.reached_parent_fork_return_value inv pending nr peers
    active atRet read (ip.symm.trans atTest)
  intro eq
  rw [eq] at value
  change (0 : Int) = n at value
  omega

/-- PID 1's zero flag, visible on the processor and while parked. -/
def zeroFlag (s : KernelState) : Option Bool :=
  (Control.scrubContext s).map fun c => (StatusFlags.ofRFLAGS c.RFLAGS).ZF

end QuietRest.Uncovered.Guard.ArmSrc

end ProvableZdr.Gate.Proof
