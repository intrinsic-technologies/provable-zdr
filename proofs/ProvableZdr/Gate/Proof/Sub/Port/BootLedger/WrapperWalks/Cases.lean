import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Common

/-! # Boot ledger walk through the wrappers: the three kinds of step as ledger cases

* `ord_case`: an ordinary wrapper instruction keeps PID 1 selected in the same chain; the row at
  the successor follows from a pure context computation (`adv`).
* `sys_case`: the `SYSCALL` issue; the saved context satisfies the row in call mode.
* `ret_case`: the RET's successor facts, for the caller rows. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- A selected PID-1 instruction in the gate text is at a reached PC. -/
theorem reached_of_gate {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    ReleasePC.reached s.RIP.toNat = true := by
  obtain ⟨loc, located, _⟩ := (m.gateAt active lo hi).location
  cases ok : ReleasePC.reached s.RIP.toNat with
  | true => rfl
  | false => simp [Control.locate, ok, guard, bind, Option.bind, failure] at located

/-- The row only reads RIP and eight registers. -/
theorem wrapperRow_ctx {c : List Nat} {mode : Mode} {h : List Edge} {u : KernelState}
    {ctx ctx' : ThreadContext} (rip : ctx'.RIP = ctx.RIP)
    (same : ∀ r, r ≠ .rcx → r ≠ .r11 → ctx'.get r = ctx.get r)
    (row : wrapperRow c mode h u ctx) : wrapperRow c mode h u ctx' := by
  have e0 := same .rax (by decide) (by decide)
  have e1 := same .rbx (by decide) (by decide)
  have e2 := same .rdi (by decide) (by decide)
  have e3 := same .rsi (by decide) (by decide)
  have e4 := same .rdx (by decide) (by decide)
  have e5 := same .rbp (by decide) (by decide)
  have e6 := same .rsp (by decide) (by decide)
  have e7 := same .r14 (by decide) (by decide)
  unfold wrapperRow at row ⊢
  simp only [reg, reg32, rip, e0, e1, e2, e3, e4, e5, e6, e7]
  exact row

/-- A newly issued syscall has the running row until it blocks. -/
theorem wrapperRow_callMode {c : List Nat} {h : List Edge} {u : KernelState} {ctx : ThreadContext}
    (row : wrapperRow c .running h u ctx) : wrapperRow c (.inCall false) h u ctx := by
  unfold wrapperRow at row ⊢
  split at row <;> exact row

/-- An ordinary wrapper instruction. `adv` is the row at the successor context, from the row at
the issuing context, for any ledger state. -/
theorem ord_case {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    {b : Nat × List Census.Prov.Instruction} {op : Census.Prov.Instruction}
    (blk : b ∈ Census.Prov.Wrappers.blocks) (mem : op ∈ b.2)
    (pc : s.RIP.toNat = op.pc) (small : op.pc < 2^64 ∧ op.next < 2^64)
    (ws : WriteCensus.WriteSpec (BitVec.ofNat 64 op.pc) .none)
    (chain : callers h ∈ markerChains ∨ callers h ∈ socketChains)
    (row : wrapperRow (callers h) .running h s (ThreadContext.capture s))
    (adv : ∀ (h' : List Edge) (u' : KernelState) (ctx : ThreadContext), ctx.RIP.toNat = op.next →
      (∀ r, ctx.get r = if r = op.dest then op.source.value s else (ThreadContext.capture s).get r) →
      wrapperRow (callers h) .running h' u' (ThreadContext.capture s) →
      wrapperRow (callers h) .running h' u' ctx) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have pc' : s.RIP = BitVec.ofNat 64 op.pc := by
    apply BitVec.toNat_inj.mp; rw [pc]; simp [Nat.mod_eq_of_lt small.1]
  obtain ⟨sel, cs, rip, regs, mv⟩ := ord_step inv mi active step blk mem pc' small.2 ws
  refine Pid1Positions.of_selected sel ?_
  rw [bootRow_wrap (cs ▸ chain), cs]
  exact adv _ _ _ rip regs (wrapperRow_moved mv row)

/-- The `SYSCALL` issue. -/
theorem sys_case {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (site : s.RIP ∈ syscallPCs)
    (chain : callers h ∈ markerChains ∨ callers h ∈ socketChains)
    (row : wrapperRow (callers h) .running h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  obtain ⟨task, entry, found, phase, rip, regs, cs, mv⟩ := sys_step inv mi active step site
  have saved : bootRow (h ++ [⟨s, .run i, u, es⟩]) u (.inCall false)
      (Pid1Prov.savedIssueContext entry) := by
    rw [bootRow_wrap (cs ▸ chain), cs]
    exact wrapperRow_ctx rip regs (wrapperRow_callMode (wrapperRow_moved mv row))
  refine ⟨fun sel => ?_, fun t found' => ?_⟩
  · have user := sel.2
    rw [found] at user
    simp [phase, Task.Phase.isUser] at user
  · cases Option.some.inj (found.symm.trans found')
    refine ⟨fun ctx ph => ?_, fun e ph => ?_, fun e wt ph => ?_, fun e cd ph => ?_⟩
    · rw [phase] at ph; cases ph
    · rw [phase] at ph; cases ph; exact saved
    · rw [phase] at ph; cases ph
    · rw [phase] at ph; cases ph

end ProvableZdr.Gate.Proof.Boot
