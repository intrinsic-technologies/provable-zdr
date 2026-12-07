import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsPipeRows

/-! # The pipe-close loop of `gate_phase`

After the session teardown `gate_phase` closes the six pipe descriptors `0x451080 .. 0x451094`
and overwrites each word with `-1` (`movl $-1,(%rax)`, `0x403a1a`). The loop (`0x4039e0 ..
0x403a5f`) keeps `r14 = 0x451080`, `rbx = 0x451088 = r14 + 8` (`add $0x3048,%rbx` at `0x4039c7`
from the session `rbx = 0x44e040`), and two cursors `r15 ∈ [0x10, 0x18]`, `r12 ∈ [8, 0x10]`,
multiples of 4. The stored address `rax` comes from one of three arms:
* `rax` at the head, which is `0` or a word `≤ 0x451088` (`A`), when it is neither `0` nor `rbx`;
* `r14 + r15` with `r15 ≠ 0x18`;
* `r14 + r12` with `r12 ≠ 0x10`.
So every store lies in `[0x451080, 0x451098)` (`pipe_within`). `r13` (the next head `rax`) is
always `0` or such a word.

The walk `pipeTable` starts at `test %r15,%r15` (`0x403994`) and at the RET `0x400272` of the
callee of `call 0x400260` (`0x4039c2`), whose continuation `0x4039c7` is in the table; `r14` and
`rbx` there come from `pipeRow`. The `close` continuation `0x403a2d` reads its registers at the
earlier `test %rdi,%rdi` (`closeRow`) and the walk's fact there (`StepOk` sees the invariant at
every earlier edge). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus Census.Prov
open Sub.SealSite (Kept kept_of_effect writesOnly)
open Pid1Entries (Premises Taken intoOk ret_top)
open Pid1Entries.Tail (Ctx ctxOf rv rv_keep mem_of_lookup eq_zero_iff sub_eq_zero_iff taken4
  taken5)

namespace Pipe

/-- `test %r15,%r15` before the `je` to `0x4039c7`: `r14`, `rbx` from `pipeRow`. -/
theorem s_994 : StepOk PG pipeTable 0x403994 := by
  intro h s w i u es inv _ active step pc _
  have eff := fEff F4011a0P10.row403994 inv active step pc
  have k : Kept .rdi s u := kept_of_effect eff rfl
  have regs := pipe_regs inv active ⟨⟨0x40398d, 0x4039c2, []⟩, by simp [pipeRow],
    by show 0x40398d ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x4039c2; omega,
    List.nil_prefix⟩
  refine land (next := 0x403997) (.jcc 4 (some .e0) none) eff.rip (by decide)
    ⟨fun _ => ?_, fun _ => trivial⟩
  show rv (ctxOf u) .r14 = 0x451080 ∧ rv (ctxOf u) .rbx = 0x44e040
  rw [rv_keep k .r14 (by decide), rv_keep k .rbx (by decide)]
  exact regs

/-- The RET of `0x400260`: into the table only at `0x4039c7`, from the CALL `0x4039c2`, under
which `pipeRow` gives `r14` and `rbx`. -/
theorem s_272 : StepOk PG pipeTable 0x400272 := by
  intro h s w i u es inv _ active step pc _
  cases look : pipeTable.lookup u.RIP.toNat with
  | none => exact landNone look
  | some sh =>
    have at_ : s.RIP = 0x400272 := BitVec.eq_of_toNat_eq pc
    obtain ⟨_, _, ret, urip⟩ := F400260.step400272 inv active at_ step
    obtain ⟨f, tail, head, top⟩ := ret_top Pid1Entries.walkPremises inv active ret
    obtain ⟨_, _, _, cont⟩ := frame_fn inv (head ▸ List.mem_cons_self)
    have landed : u.RIP.toNat = Sub.Pid1Stack.callPC f + f.length := by
      rw [urip, top]; exact cont
    have reached : ReleasePC.reached s.RIP.toNat = true := by rw [pc]; decide +kernel
    have callMem := selected_top_frame_flow inv (parts_of_inv inv) (past_of_inv inv) active
      reached head
    have tgt : u.RIP.toNat ∈ pipeTable.map Prod.fst :=
      List.mem_map.mpr ⟨_, mem_of_lookup look, rfl⟩
    have ok := List.all_eq_true.mp pipeCont _ callMem
    simp only [contRow] at ok
    rw [← landed, List.contains_iff_mem.mpr tgt] at ok
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨site, u7⟩ := ok
    have chain : [0x4039c2] <+: callSites h := by
      refine ⟨tail.map fun f => f.edge.before.RIP.toNat, ?_⟩
      simp only [callSites, head, List.map_cons, List.singleton_append]
      exact congrArg (· :: _) site.symm
    have regs := pipe_regs inv active ⟨⟨0x400260, 0x400272, [0x4039c2]⟩, by simp [pipeRow],
      by show 0x400260 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x400272; omega, chain⟩
    have rs := RegRows.R400260.reg400272 inv active pc step
    have r14 : rv (ctxOf u) .r14 = rv (ctxOf s) .r14 :=
      congrArg BitVec.toNat (rs .r14 (by decide))
    have rbx : rv (ctxOf u) .rbx = rv (ctxOf s) .rbx :=
      congrArg BitVec.toNat (rs .rbx (by decide))
    refine land (next := 0x4039c7) (.reg .e0) (BitVec.eq_of_toNat_eq u7) (by decide) ?_
    show rv (ctxOf u) .r14 = 0x451080 ∧ rv (ctxOf u) .rbx = 0x44e040
    rw [r14, rbx]
    exact regs

/-- The `close` continuation: `mov %r13,%rax`, with `r12`–`r15`, `rbx` those at the earlier
`test %rdi,%rdi`, where the walk has `.post`. -/
theorem s_a2d : StepOk PG pipeTable 0x403a2d := by
  intro h s w i u es inv earlier active step pc _
  obtain ⟨h0, e0, rest, eq, sel0, at0, regs⟩ := close_regs inv active pc
  have c0 := clause_at (earlier eq) sel0
  rw [at0] at c0
  have g0 : PG .post (vals (ctxOf e0.before)) := sourceReg (tbl := pipeTable) (by decide) c0
  simp only [PG, Bv, A, vals] at g0
  have eff := fEff F4011a0P10.row403a2d inv active step pc
  have k : Kept .rax s u := kept_of_effect eff rfl
  have v : (ctxOf u).get .rax = (ctxOf s).get .r13 := eff.writes
  have ra := rv_of v
  have k12 := rv_keep k .r12 (by decide)
  have k13 := rv_keep k .r13 (by decide)
  have k14 := rv_keep k .r14 (by decide)
  have k15 := rv_keep k .r15 (by decide)
  have kb := rv_keep k .rbx (by decide)
  have s12 := regs .r12 (by simp [closeRow])
  have s13 := regs .r13 (by simp [closeRow])
  have s14 := regs .r14 (by simp [closeRow])
  have s15 := regs .r15 (by simp [closeRow])
  have sb := regs .rbx (by simp [closeRow])
  refine land (next := 0x403a30) (.reg .head) eff.rip (by decide) ?_
  show PG .head (vals (ctxOf u))
  simp only [PG, Bv, A, vals]
  omega

set_option maxHeartbeats 4000000 in
theorem pipeSteps : ∀ a ∈ pipeSrc, StepOk PG pipeTable a := by
  simp only [pipeSrc, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨s_994, s_272,
    jccStep pipeTable (.jcc8 4 0x2e) 0x403997 4 (some .e0) none,
    s_9c7, s_9ce, s_9d4,
    keepRow F4011a0P10.row4039da 0x4039da 0x4039dd .e3 .rbp,
    s_9dd, s_9e0,
    jccStep pipeTable (.jcc8 4 0x1a) 0x4039e4 4 (some .head) (some .head),
    keepRow F4011a0P10.row4039e6 0x4039e6 0x4039e9 .head .rbp,
    s_9e9,
    jccStep pipeTable (.jcc8 4 0x52) 0x4039ec 4 (some .b) (some .nz),
    s_9ee,
    jccStep pipeTable (.jcc8 4 0x4d) 0x4039f1 4 (some .b) (some .pa),
    s_9f3,
    jmpStep pipeTable (.jmp8 0x1e) 0x4039f7 .st,
    s_a00, s_a03,
    jccStep pipeTable (.jcc32 4 0x1dd0) 0x403a07 4 none (some .ne),
    s_a0d, s_a11,
    keepRow F4011a0P10.row403a15 0x403a15 0x403a17 .st .rbp,
    keepRow F4011a0P10.row403a17 0x403a17 0x403a1a .st .rdi,
    keepRow F4011a0P10.row403a1a 0x403a1a 0x403a20 .st .rdi,
    s_a20, s_a23,
    jccStep pipeTable (.jcc8 8 0xb8) 0x403a26 8 (some .head) none,
    s_a2d,
    jmpStep pipeTable (.jmp8 0xae) 0x403a30 .head,
    s_a40,
    jccStep pipeTable (.jcc8 5 0x0e) 0x403a44 5 (some .r12ne) (some .b),
    s_a46, s_a49,
    jccStep pipeTable (.jcc8 5 0xbe) 0x403a4d 5 (some .ne) none,
    s_a54, s_a58, s_a5c,
    jmpStep pipeTable (.jmp8 0xb6) 0x403a5f .st⟩

theorem pipeInv {h s w} (inv : Invariant installed h s w) : Inv PG pipeTable s :=
  inv_of Pid1Entries.walkPremises pipeTable pipeSrc pipeSteps pipeSweep pipeCalls pipeOk inv

/-! ### The store -/

/-- `movl $-1,(%rax)` at `0x403a1a` writes inside `[0x451080, 0x451098)`. -/
theorem pipe_within : StoreWithin 0x403a1a 0x451080 0x451098 :=
  within_regDisp W4011a0P10.write403a1a (fun {h s w} inv active at_ => by
    have c := clause_at (pipeInv inv) active
    rw [at_] at c
    have g : PG .st (vals (ctxOf s)) := sourceReg (tbl := pipeTable) (by decide) c
    simp only [PG, vals] at g
    have ga : (gpr64 s 0).toNat = rv (ctxOf s) .rax := rfl
    show 0x451080 ≤ (gpr64 s 0).toNat + 0 ∧ (gpr64 s 0).toNat + 0 + 4 ≤ 0x451098
    rw [ga]
    omega) (by decide)

end Pipe
end ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
