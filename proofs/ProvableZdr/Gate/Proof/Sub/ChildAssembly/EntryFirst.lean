import ProvableZdr.Gate.Proof.Sub.ChildAssembly.PostForkNumbers
import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Contracts.CallSetup.ReverseCensus

/-! # `EntryFirst`: PID 1 is at the ELF entry only before its first header

PID 1's visible context shows `0x400000` only while no edge of the history started at a header.
Nothing transfers to `0x400000`:
* a selected PID-1 instruction lands at a static successor (no instruction precedes `0x400000`,
  no direct branch, repeat string or indirect target names it), at a crypto return
  (`≥ 0x4011a0`), at a RET continuation (no CALL precedes `0x400000`) or issues a syscall
  (no visible context);
* any other edge shows either a context already visible before it or a completed syscall entry,
  whose return point is a syscall PC plus 2.
So a visible `0x400000` after an edge was visible before it (`back`), and at that earlier state
PID 1 was not at a header (`quiet_head`, `0x400000` is no header PC; `enterSite` ignores states
where PID 1 is not selected). By induction no edge of the history starts at a header
(`quiet_all`), so `headerAt` is `none` at a selected `0x400000` (`entryFirst`). -/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Pid1OpenSites.Launch

namespace EntryFirstProof

private theorem switchBounds : Census.SwitchBounds :=
  Census.switchBounds_of_coverage Coverage.gateTransferCoverage_local
    Receive.pid1VisibleKept_closed (fun inv => reached_machineInv inv)

/-- `0x400000` is no header PC. -/
theorem enterSite_entry {u : KernelState} (rip : u.RIP = 0x400000) : enterSite u = none := by
  have n : u.RIP.toNat = 0x400000 := by rw [rip]; rfl
  unfold enterSite
  split
  · rfl
  split
  · rename_i mem
    rw [n] at mem
    exact absurd mem (by decide)
  · split <;> first | rfl | (exfalso; omega)

/-- At a visible `0x400000`, PID 1 is not at a header. -/
theorem quiet_head {t : KernelState} (at0 : parentAt t 0x400000) : enterSite t = none := by
  cases hE : enterSite t with
  | none => rfl
  | some site =>
    have sel := PostFork.selected_of_enterSite (u := t) (by rw [hE]; rfl)
    obtain ⟨ctx, sc, rip⟩ := at0
    rw [Control.activeContext sel.1 sel.2] at sc
    cases sc
    rw [enterSite_entry rip] at hE
    cases hE

private theorem no_prev : previousStart (0x400000 : BitVec 64).toNat = none := by decide +kernel

private theorem no_sources : gateDirectSources (0x400000 : BitVec 64).toNat = [] := by
  decide +kernel

private theorem no_cont : savedContinuation (0x400000 : BitVec 64).toNat = false := by
  decide +kernel

private theorem no_repeat : (0x400000 : BitVec 64).toNat ∉ ReleasePC.repeatString := by
  decide +kernel

private theorem no_indirect : (0x400000 : BitVec 64).toNat ∉ indirectTargets := by
  decide +kernel

private theorem no_direct {pc : Nat} (lo : 0x400000 ≤ pc) (hi : pc < 0x407000)
    (enc : relativeBranchAt pc = some (0x400000 : BitVec 64)) : False := by
  have mem := relative_source_listed lo hi (by decide) (by decide) enc
  rw [no_sources] at mem
  cases mem

private theorem no_syscall_nat : ∀ n ∈ Coverage.syscallRows.map Prod.fst, n + 2 ≠ 0x400000 := by
  decide +kernel

/-- No syscall return point is `0x400000`. -/
private theorem no_syscall_return {q : BitVec 64} (m : q ∈ syscallPCs)
    (rip : BitVec.add q 2 = (0x400000 : BitVec 64)) : False := by
  have t := congrArg BitVec.toNat rip
  change (q + 2).toNat = (0x400000 : BitVec 64).toNat at t
  rw [BitVec.toNat_add] at t
  have lt := q.isLt
  have lit : (0x400000 : BitVec 64).toNat = 0x400000 := rfl
  have two : (2 : BitVec 64).toNat = 2 := rfl
  have pow : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [lit, two, pow] at t
  rw [pow] at lt
  exact no_syscall_nat _ (PostFork.sys_toNat m) (by omega)

/-- An arrival at `0x400000` is idle: the parent was already there. -/
theorem arrival_entry {e : Edge} (arr : GateArrival e 0x400000) : parentAt e.before 0x400000 := by
  cases arr with
  | idle _ same => exact same
  | next src _ _ adjacent _ =>
    rw [no_prev] at adjacent
    cases adjacent
  | direct lo hi enc => exact (no_direct lo hi enc).elim
  | repeated site => exact (no_repeat site).elim
  | indirect linked => exact (no_indirect linked).elim
  | continuation saved =>
    rw [no_cont] at saved
    cases saved

/-- No static successor is `0x400000`. -/
theorem static_entry {t u : KernelState} (st : Census.StrictStaticSuccessor t u)
    (rip : u.RIP = 0x400000) : False := by
  rcases st with a | ⟨lo, hi, enc⟩ | c | d
  · rw [rip, no_prev] at a
    cases a
  · rw [rip] at enc
    exact no_direct lo hi enc
  · rw [rip] at c
    exact no_repeat c
  · rw [rip] at d
    exact no_indirect d

/-- A visible `0x400000` after an accepted edge was visible before it. -/
theorem back {pre t d u es v} (old : Invariant installed pre t v)
    (step : Engine.step P t d = .next u es) (at0 : parentAt u 0x400000) :
    parentAt t 0x400000 := by
  have mi := reached_machineInv old
  by_cases own : ∃ i, d = .run i ∧ Control.selected t
  · obtain ⟨i, rfl, sel⟩ := own
    rcases Census.strict_run_census_of_switch switchBounds old mi sel step with
      ⟨row, next⟩ | ⟨task, entry, found, phase, _⟩
    · have selU : Control.selected u := ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩
      have urip : u.RIP = 0x400000 := by
        obtain ⟨ctx, sc, rip⟩ := at0
        rw [Control.activeContext selU.1 selU.2] at sc
        cases sc
        exact rip
      rcases next with live | st | ret
      · rcases (Census.LiveCryptoDF.liveCrypto_step_stack old live sel step).2.2.2 with
          ⟨_, out, _⟩ | ⟨_, _, _, _, r, _, _, _, _, _, urip', _, _, lo, hi, _⟩
        · have lit : (0x400000 : BitVec 64).toNat = 0x400000 := rfl
          rw [urip, lit] at out
          omega
        · rw [urip] at urip'
          have lit : (0x400000 : BitVec 64).toNat = 0x400000 := rfl
          have small : r < 2 ^ 64 := Nat.lt_trans hi (by decide)
          have val : (BitVec.ofNat 64 r).toNat = r := by
            rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt small
          have := congrArg BitVec.toNat urip'
          rw [val, lit] at this
          omega
      · exact (static_entry st urip).elim
      · exact arrival_entry (e := ⟨t, .run i, u, es⟩)
          (Coverage.retTransfer_of_machineStack (e := ⟨t, .run i, u, es⟩) old mi step rfl sel ret at0)
    · obtain ⟨ctx, sc, _⟩ := at0
      simp [Control.scrubContext, found, phase, bind, Option.bind] at sc
  · have notOwn : ∀ i, d = .run i → ¬ Control.selected t := fun i hd sel => own ⟨i, hd, sel⟩
    obtain ⟨ctx, sc, rip⟩ := at0
    rcases (Census.nonPid1Frame_step Sub.Pid1Stack.handlers old mi step notOwn).1.visible ctx sc with
      was | ⟨o, entry, val, found, carries, rfl⟩
    · exact ⟨ctx, was, rip⟩
    · obtain ⟨pc, ret, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
      rw [Census.syscallComplete_rip, ret] at rip
      exact (no_syscall_return regs.site rip).elim

/-- At a visible `0x400000`, no edge of the history started at a header. -/
theorem quiet_all {h s w} (inv : Invariant installed h s w) :
    parentAt s 0x400000 → ∀ e ∈ h, enterSite e.before = none := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    intro _ e mem
    cases mem
  | @snoc pre t d u es _ step ih =>
    intro at0
    let e : Edge := ⟨t, d, u, es⟩
    obtain ⟨v, archive⟩ := inv.prefix pre.length e (by simp [e])
    have old : Invariant installed pre t v := by simpa using archive
    have atT := back old step at0
    have rest := ih old atT
    intro x mem
    rcases List.mem_append.mp mem with m | m
    · exact rest x m
    · rw [List.mem_singleton] at m
      subst m
      exact quiet_head atT

end EntryFirstProof

open EntryFirstProof in
/-- **`EntryFirst`**, outright: at a selected `0x400000` the history has no header. -/
theorem entryFirst : EntryFirst := by
  intro h s w inv sel rip
  have none_ := quiet_all inv ⟨_, Control.activeContext sel.1 sel.2, rip⟩
  unfold headerAt
  rw [enterSite_entry rip]
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
  change h.foldl PostFork.hdrF none = none
  rcases PostFork.fold_last h none with eq | ⟨x, mem, hx, _⟩
  · exact eq
  · rw [none_ x mem] at hx
    cases hx

/-- `PostForkNumbers` with `EntryFirst` discharged. -/
theorem postForkNumbers' (child : ParentSkipsChildArm) : PostForkNumbers :=
  postForkNumbers child entryFirst

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
