import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsWalk

/-! # Two kept-since rows for the pipe-close loop of `gate_phase`

* `pipeRow`: `r14` and `rbx` from `lea 0x3040(%rbx),%r14` (`0x402be7`, `rbx = 0x44e040` there by
  `Session.rbx_session`) to the loop's entry: `0x403994` (`test %r15,%r15`) and the RET
  `0x400272` of the callee `0x400260` that the CALL `0x4039c2` entered. So `r14 = 0x451080` and
  `rbx = 0x44e040` there (`pipe_regs`).
* `closeRow`: `r12`–`r15` and `rbx` across the `close` call `0x403a28`, from `test %rdi,%rdi`
  (`0x403a23`) to the continuation `0x403a2d` (`close_regs`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus Census.Prov
open Sub.SealSite (Kept kept_of_effect writesOnly)
open Pid1Entries.Tail (Ctx ctxOf rv rv_keep)
open Pid1Entries.Phase (here_of anchor_step pc_of_at)

namespace Pipe

theorem pipeRow_holds {h s w} (inv : Invariant installed h s w) : pipeRow.Holds h s :=
  Row.holds_regs pipeRow pipeRow_closed (fun _ mem => by simp [pipeRow] at mem) rfl
    (fun _ mem => by simp [pipeRow] at mem) inv

/-- `r14 = 0x451080`, `rbx = 0x44e040` wherever `pipeRow` is live. -/
theorem pipe_regs {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (on : ∃ p ∈ pipeRow.live, onSpan h (ctxOf s) p) :
    rv (ctxOf s) .r14 = 0x451080 ∧ rv (ctxOf s) .rbx = 0x44e040 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    pipeRow_holds inv (ctxOf s) (here_of active) on
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [pipeRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have rip : e0.before.RIP = 0x402be7 := pc_of_at rfl rfl lo hi
    have n : e0.before.RIP.toNat = 0x402be7 := by rw [rip]; rfl
    have eff := fEff F4011a0P06.row402be7 inv0 sel0 step n
    have k : Kept .r14 e0.before e0.after := kept_of_effect eff rfl
    have r14 : (ctxOf e0.after).get .r14 =
        (ctxOf e0.before).get .rbx + (0x3040 : BitVec 32).signExtend 64 := eff.writes
    have rb := Session.rbx_session inv0 sel0 (lo := 0x402bdf) (hi := 0x4030d6)
      (by decide +kernel) (by omega) (by omega)
    have rb0 : (ctxOf e0.before).get .rbx = 0x44e040 := rb
    have r14' : rv (ctxOf s) .r14 = rv (ctxOf e0.after) .r14 :=
      congrArg BitVec.toNat (regs .r14 (by simp [pipeRow]))
    have rbx' : rv (ctxOf s) .rbx = rv (ctxOf e0.after) .rbx :=
      congrArg BitVec.toNat (regs .rbx (by simp [pipeRow]))
    refine ⟨?_, ?_⟩
    · rw [r14']
      unfold rv
      rw [r14, rb0]
      decide +kernel
    · rw [rbx', rv_keep k .rbx (by decide)]
      unfold rv
      rw [rb0]
      rfl
  · simp [pipeRow] at pmem

theorem closeRow_holds {h s w} (inv : Invariant installed h s w) : closeRow.Holds h s :=
  Row.holds_regs closeRow closeRow_closed (fun _ mem => by simp [closeRow] at mem) rfl
    (fun _ mem => by simp [closeRow] at mem) inv

/-- At the continuation `0x403a2d` of the `close` call, `r12`–`r15` and `rbx` are those at an
earlier `test %rdi,%rdi` (`0x403a23`) of PID 1. -/
theorem close_regs {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP.toNat = 0x403a2d) :
    ∃ h0 e0 rest, h = h0 ++ e0 :: rest ∧ Control.selected e0.before ∧
      e0.before.RIP.toNat = 0x403a23 ∧
      ∀ r ∈ closeRow.regs, rv (ctxOf s) r = rv (ctxOf e0.before) r := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    closeRow_holds inv (ctxOf s) (here_of active)
      ⟨⟨0x403a26, 0x403a2d, []⟩, by simp [closeRow], by show 0x403a26 ≤ s.RIP.toNat; omega,
        by show s.RIP.toNat ≤ 0x403a2d; omega, List.nil_prefix⟩
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [closeRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have rip : e0.before.RIP = 0x403a23 := pc_of_at rfl rfl lo hi
    have n : e0.before.RIP.toNat = 0x403a23 := by rw [rip]; rfl
    have eff := fEff F4011a0P10.row403a23 inv0 sel0 step n
    have k : Kept .rdi e0.before e0.after := kept_of_effect eff rfl
    refine ⟨h0, e0, rest, eq, sel0, n, fun r mem => ?_⟩
    have ne : r ≠ .rdi := by
      simp only [closeRow, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [← rv_keep k r ne]
    exact congrArg BitVec.toNat (regs r mem)
  · simp [closeRow] at pmem

end Pipe
end ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
