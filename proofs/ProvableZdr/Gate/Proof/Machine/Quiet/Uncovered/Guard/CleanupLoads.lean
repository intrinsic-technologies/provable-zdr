import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DecoderRows
import ProvableZdr.Gate.Proof.Sub.Kept.PipeLoopAtSrc

/-! # The loads of `Request::cleanup`

`Request::cleanup` (`0x400400`) gets the pipe pair `0x451080` in `rdi` from its three CALLs
(`Sub.Kept.LibStores.cleanRdiRow`):
* `mov 0x18(%rdi),%r14` (`0x40040e`) follows `mov %rdi,%rbp` (`0x40040b`), on that row;
* `movslq (%rax),%rdi` (`0x400484`) is reached from `0x400480`, `0x4004c2` and `0x4004f4`, steps of
  the fd-loop walk `LibStores.Loop` (`s_480`, two `jmpStep`s), which land on its `.baseA2` entry:
  `0x451080 ≤ rax ≤ 0x451094`. The walk holds at the source from its source facts
  (`loop_inv_src`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess Census
open Sub.Kept

set_option maxRecDepth 65536 in
private theorem rows_40e : All.allEntries.all (notInto [0x40040b] [0x40040e]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_40e : All.allEntries.all (contNotInto [0x40040e]) = true := by
  decide +kernel

/-- `rdi = 0x451080` at `mov 0x18(%rdi),%r14`. -/
theorem RunAfter.rdi_40e {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x40040e) :
    u.regValue .rdi = 0x451080 := by
  have m := r.prev_of_into rows_40e conts_40e (by rw [at_]; exact List.mem_singleton_self _)
  have pc : s.RIP.toNat = 0x40040b := List.mem_singleton.mp m
  rw [keeps_step r.inv r.on r.step (by rw [pc]; decide +kernel), ← capture_get]
  exact LibStores.cleanRdi_at_src r.inv r.src (here_capture r.on)
    ⟨⟨0x400400, 0x40040b, []⟩, by simp [LibStores.cleanRdiRow], onSpan_of (by omega) (by omega)⟩

def into484 : List Nat := [0x400480, 0x4004c2, 0x4004f4]

set_option maxRecDepth 65536 in
private theorem rows_484 : All.allEntries.all (notInto into484 [0x400484]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_484 : All.allEntries.all (contNotInto [0x400484]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- `0x451080 ≤ rax ≤ 0x451094` at `movslq (%rax),%rdi` in the fd loop. -/
theorem RunAfter.rax_484 {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x400484) :
    0x451080 ≤ (u.regValue .rax).toNat ∧ (u.regValue .rax).toNat ≤ 0x451094 := by
  have m := r.prev_of_into rows_484 conts_484 (by rw [at_]; exact List.mem_singleton_self _)
  have c0 := LibStores.loop_inv_src r.inv r.src (PhaseSrc.ctxOf s)
    (Control.activeContext r.on.1 r.on.2)
  have c : LibStores.Loop.Clause u.RIP.toNat (PhaseSrc.ctxOf u) := by
    simp only [into484, List.mem_cons, List.mem_nil_iff, or_false] at m
    rcases m with pc | pc | pc
    · have c1 : LibStores.Loop.Clause 0x400480 (PhaseSrc.ctxOf s) := by
        rwa [show (PhaseSrc.ctxOf s).RIP.toNat = 0x400480 from pc] at c0
      exact LibStores.Loop.s_480 r.inv r.on r.step pc c1
    · have c1 : LibStores.Loop.Clause 0x4004c2 (PhaseSrc.ctxOf s) := by
        rwa [show (PhaseSrc.ctxOf s).RIP.toNat = 0x4004c2 from pc] at c0
      have st : LibStores.Loop.StepOk (0x4004c2 : BitVec 64).toNat :=
        LibStores.Loop.jmpStep (.jmp8 0xc0) 0x4004c2 .baseA2
      exact st r.inv r.on r.step pc c1
    · have c1 : LibStores.Loop.Clause 0x4004f4 (PhaseSrc.ctxOf s) := by
        rwa [show (PhaseSrc.ctxOf s).RIP.toNat = 0x4004f4 from pc] at c0
      have st : LibStores.Loop.StepOk (0x4004f4 : BitVec 64).toNat :=
        LibStores.Loop.jmpStep (.jmp8 0x8e) 0x4004f4 .baseA2
      exact st r.inv r.on r.step pc c1
  rw [at_] at c
  have f : LibStores.Loop.OFact (some .baseA2) (PhaseSrc.ctxOf u) :=
    LibStores.Loop.source (j := .reg .baseA2) (by decide) c
  exact ⟨f.2.2.2.1, f.2.2.2.2.1⟩

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
