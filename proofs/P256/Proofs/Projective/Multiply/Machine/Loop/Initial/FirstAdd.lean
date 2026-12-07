import P256.Proofs.Projective.Multiply.Machine.Loop.Initial.States
import P256.Proofs.Projective.Multiply.Machine.Loop.Initial.LookupResult
import P256.Proofs.Projective.Multiply.Machine.Loop.Initial.AddArguments
import P256.Proofs.Projective.Multiply.Machine.Loop.Call.Add

set_option autoImplicit false

namespace P256.Proofs.Projective.Multiply.Machine.Loop.Initial

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame

theorem initialize_first_add_tracked [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (track : Nat → BitVec 64 → Prop) {table : Fin 8 → Projective} (pre : Pre s boundary)
    (prior : ∃ n u, Advances boundary n s u ∧ track n 0x1032e4 ∧ AfterLookup s u boundary table)
    (add : ∀ {n u v left right}, Advances boundary n s u → track n 0x1032e4 → Advances boundary 2 u v →
      FrameState s v 96 1400 376 → v.RIP = 0x1032ea → v.regValue .rdi = stackPtr s-144 →
      v.regValue .rsi = stackPtr s-240 → ProjectiveAt v (stackPtr s-144) left →
      ProjectiveAt v (stackPtr s-240) right →
      ∃ k t, Advances boundary k v t ∧ PointCallResult s v t boundary 0x1032ef 144 (left.add right) ∧
        track (n+2+k) 0x1032ef) :
    ∃ fuel t, Advances boundary fuel s t ∧ track fuel 0x1032ef ∧ AfterAdd s t boundary table := by
  obtain ⟨n, u, run, active, state, rip, point, copy, selected,
    bx, bp, r12, r13, r14, r15, counter, output⟩ := prior
  obtain ⟨v, prepare, ready, _, effect⟩ := addArguments_correct_exact boundary pre.outerBoundary u
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x32e4 addArgumentsBytes
      (by decide) (by decide +kernel)) rip
  have agrees : AgreesExcept [.reg 7, .reg 6, .rip] u v := effect.agrees
  have memory := agrees.external (by simp [Component.Covers])
  have frame := state.after_registers ready agrees (by simp [Component.Covers]) (by simp)
  have values := effect.writes
  change v.regValue .rdi = u.regValue .r14 ∧ v.regValue .rsi = u.regValue .r12 at values
  obtain ⟨k,t,step,addition,tracked⟩ := add run active prepare frame effect.rip
    (values.1.trans r14) (values.2.trans r12)
    (copy.of_bytes_eq (by intro i hi; rw [memory]))
    (selected.of_bytes_eq (by intro i hi; rw [memory]))
  have regs (r : Syntax.Reg) (hr : r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15]) :
      t.regValue r = u.regValue r := by
    apply (addition.registers r hr).trans
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact agrees.read (n := 64) (r := 3) (by simp)
    · exact agrees.read (n := 64) (r := 5) (by simp)
    · exact agrees.read (n := 64) (r := 12) (by simp)
    · exact agrees.read (n := 64) (r := 13) (by simp)
    · exact agrees.read (n := 64) (r := 14) (by simp)
    · exact agrees.read (n := 64) (r := 15) (by simp)
  refine ⟨n+2+k, t, (run.trans prepare).trans step, tracked, addition.toFrameState,
    addition.rip, ?_, addition.value, (regs .rbx (by simp)).trans bx,
    (regs .rbp (by simp)).trans bp, (regs .r12 (by simp)).trans r12,
    (regs .r13 (by simp)).trans r13, (regs .r14 (by simp)).trans r14,
    (regs .r15 (by simp)).trans r15, ?_, ?_⟩
  · apply point.of_bytes_eq
    intro i hi
    have h := addition.bytes 336 96 (by decide) (by decide) (Or.inr (by decide)) i hi
    rw [memory] at h
    exact h
  · have h := addition.read (offset := 376) (n := 64)
      (by decide) (by decide) (Or.inr (by decide))
    change memLoad t.external _ 64 = memLoad v.external _ 64 at h
    rw [memory] at h
    exact h.trans counter
  · have h := addition.read (offset := 360) (n := 64)
      (by decide) (by decide) (Or.inr (by decide))
    change memLoad t.external _ 64 = memLoad v.external _ 64 at h
    rw [memory] at h
    exact h.trans output

theorem initialize_first_add [Bindings] {s : RamState} {boundary : ReturnBoundary}
    {table : Fin 8 → Projective} (pre : Pre s boundary)
    (input : Lookup.TableAt s (s.regValue .rsi) table) :
    ∃ fuel t, Advances boundary fuel s t ∧ FrameState s t 96 1400 376 ∧
      t.RIP = 0x1032ef ∧ ProjectiveAt t (stackPtr s - (336 : BitVec 64)) Projective.identity ∧
      ProjectiveAt t (stackPtr s - (144 : BitVec 64)) (Projective.identity.add
        (ProjectiveLookup.signedLookup table (memLoad s.external (s.regValue .rcx + 64) 8))) ∧
      t.regValue .rbx = s.regValue .rsi ∧ t.regValue .rbp = s.regValue .rcx ∧
      t.regValue .r12 = stackPtr s - (240 : BitVec 64) ∧ t.regValue .r13 = 0 ∧
      t.regValue .r14 = stackPtr s - (144 : BitVec 64) ∧ t.regValue .r15 = s.regValue .rsi ∧
      memLoad t.external (stackPtr s - (376 : BitVec 64)) 64 = 65 ∧
      memLoad t.external (stackPtr s - (360 : BitVec 64)) 64 = s.regValue .rdi := by
  obtain ⟨n,u,run,post⟩ := initialize_lookup_result pre input
  obtain ⟨fuel,t,steps,_,rest⟩ := initialize_first_add_tracked (fun _ _ => True) pre ⟨n,u,run,trivial,post⟩ (by
    intro n u v left right _ _ _ frame rip dst src lhs rhs
    obtain ⟨t,result⟩ := add_call pre frame initialAdd rip dst src lhs rhs
    obtain ⟨k,run⟩ := result.execution
    exact ⟨k,t,run,result,trivial⟩)
  exact ⟨fuel,t,steps,rest⟩

end P256.Proofs.Projective.Multiply.Machine.Loop.Initial
