import P256.Proofs.Projective.Multiply.Machine.Loop.Round.Steps
import P256.Proofs.Projective.Multiply.Machine.Loop.Round.Stage
import P256.Proofs.Projective.Multiply.Machine.Loop.Round.CopyArguments

set_option autoImplicit false

namespace P256.Proofs.Projective.Multiply.Machine.Loop.Round

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame

theorem stack_sources_disjoint [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {src dst : Nat} (pre : Pre s boundary) (hs : src ≤ 1400) (hd : dst ≤ 1400)
    (source : t.regValue .rsi = stackPtr s-BitVec.ofNat 64 src)
    (destination : t.regValue .rdi = stackPtr s-BitVec.ofNat 64 dst)
    (apart : src+96 ≤ dst ∨ dst+96 ≤ src) :
    (t.regValue .rsi).toNat+96 ≤ (t.regValue .rdi).toNat ∨
      (t.regValue .rdi).toNat+96 ≤ (t.regValue .rsi).toNat := by
  rw [source, destination, stack_sub_toNat pre.stack hs, stack_sub_toNat pre.stack hd]
  have := stack_bounds pre.stack
  omega

theorem prepare_copy_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {n : Nat} {point : Projective}
    {origin : RamState} {atRow : Nat → BitVec 64 → Prop} (steps : RoundSteps s origin boundary atRow) {start : Nat}
    (path : Advances boundary start origin t) (base : atRow start 0x103380)
    (pre : Pre s boundary)
    (state : RoundState s t n 0x103380 336 point)
    (rax : t.regValue .rax = stackPtr s-144) :
    ∃ fuel u, Advances boundary fuel t u ∧ atRow (start+fuel) 0x10338e ∧ RoundState s u n 0x10338e 144 point := by
  obtain ⟨v, run, ready, _, effect⟩ := copyArguments_correct_exact boundary pre.outerBoundary t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x3380 copyArgumentsBytes
      (by decide) (by decide +kernel)) state.rip
  have agrees : AgreesExcept [.reg 1, .reg 7, .reg 6, .rip] t v := effect.agrees
  have sv := state.after_registers ready agrees effect.rip
    (by simp [Component.Covers]) (by simp) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hw : v.regValue .rcx = 12 ∧ v.regValue .rdi = t.regValue .rax ∧
      v.regValue .rsi = t.regValue .r13 := effect.writes
  have dst : v.regValue .rdi = stackPtr s-144 := hw.2.1.trans rax
  have src : v.regValue .rsi = stackPtr s-336 := hw.2.2.trans state.r13
  have input : ProjectiveAt v (v.regValue .rsi) point := by rw [src]; exact sv.value
  have readable : MemReadable v (v.regValue .rsi) 96 := by
    rw [src]
    exact readable_of_grow (stack_sub_readable pre.stack (offset := 336)
      (by decide) (by decide)) sv.allocated
  obtain ⟨rep,u,copied,su,ripU,value,frame,_⟩ := Basepoint.TableSteps.copy_to_stack_ready (frameOffset := 376) pre.toCalleePre sv.toFrameState
    0x338b (by decide) (by decide +kernel) sv.rip 144 (by decide) (by decide)
    dst hw.1 readable (stack_sources_disjoint pre (by decide) (by decide) src dst (by decide)) input
  have p3 := steps.frame (off := 0x103380) (count := 3) (stop := 0x10338b) (by decide) path state.toFrameState base
  have p15 := steps.copy (off := 0x338b) (src := 336) (dst := 144) (by decide) (path.trans run) sv.rip rep src dst p3
  change atRow (start+3+12) 0x10338e at p15
  exact ⟨15,u,run.trans copied,by simpa only [Nat.add_assoc,Nat.reduceAdd] using p15,
    sv.after_copy pre su ripU value frame (by decide) (by decide)⟩

end P256.Proofs.Projective.Multiply.Machine.Loop.Round
