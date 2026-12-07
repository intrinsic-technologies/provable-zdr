import P256.Proofs.Projective.Multiply.Machine.Loop.Round.Steps
import P256.Proofs.Projective.Multiply.Machine.Loop.Round.State
import P256.Proofs.Projective.Multiply.Machine.Loop.Call.Result
import P256.Proofs.Projective.Multiply.Machine.Loop.Call.Double
import P256.Proofs.Projective.Multiply.Machine.Loop.Round.Memory
import P256.Proofs.Projective.Copy
import P256.Proofs.Program.WrapperMemory

set_option autoImplicit false
set_option maxRecDepth 32768

namespace P256.Proofs.Projective.Multiply.Machine.Loop.Round

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame

theorem double_step_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    {origin : RamState} {atRow : Nat → BitVec 64 → Prop} (steps : RoundSteps s origin boundary atRow) {start : Nat}
    (path : Advances boundary start origin t)
    (pre : Pre s boundary) (state : FrameState s t 96 1400 376)
    (index : Fin 3) (rip : t.RIP = (0x103350 : BitVec 64) + BitVec.ofNat 64 (8*index.val))
    (base : atRow start ((0x103350 : BitVec 64)+BitVec.ofNat 64 (8*index.val)))
    (r13 : t.regValue .r13 = stackPtr s - 336)
    (input : ProjectiveAt t (stackPtr s - 336) point) :
    ∃ n u, Advances boundary n t u ∧ atRow (start+n) ((0x103358 : BitVec 64)+BitVec.ofNat 64 (8*index.val)) ∧
      PointCallResult s t u boundary ((0x103358 : BitVec 64) + BitVec.ofNat 64 (8*index.val))
      336 point.double := by
  have code : Extracted.textBytes.toListFrom (0x3350 + 8*index.val) 3 = [0x4c,0x89,0xef] := by
    rcases index with ⟨index, bound⟩
    have cases : index = 0 ∨ index = 1 ∨ index = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> dsimp only [Fin.val_mk] <;> decide +kernel
  have startEq : (0x103350 : BitVec 64) + BitVec.ofNat 64 (8*index.val) =
      Extracted.textAddress + BitVec.ofNat 64 (0x3350 + 8*index.val) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  obtain ⟨v, run, ready, effect⟩ :=
    (mov_r64_r64_effect_step _ 0x4c 0xef (by simp [RexWPrefix]) rfl).advances
      (readyToStep state.machine state.bindingsSupported)
      (programText_slice (programLoaded_codeIn state.loaded) (0x3350 + 8*index.val)
        [0x4c,0x89,0xef] (by have := index.isLt; change 0x3350 + 8*index.val + 3 ≤ 118431; omega) code)
      (rip.trans startEq)
      (by
        change Extracted.textAddress + BitVec.ofNat 64 (0x3350 + 8*index.val) + 3#64 ≠ boundary.rip
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact boundary_ne_program pre.outerBoundary
          (inProgram_of_textOffset _ (by have := index.isLt; omega)))
  have frame : AgreesExcept [.reg 7, .rip] t v := effect.agrees
  have memory : v.external = t.external := frame.external (by simp [Component.Covers])
  have stateV := state.after_registers ready frame (by simp [Component.Covers]) (by simp)
  have ripV : v.RIP = Extracted.textAddress + BitVec.ofNat 64 (nextDouble index).offset := by
    have h := effect.rip
    change v.RIP = Extracted.textAddress + BitVec.ofNat 64 (0x3350 + 8*index.val) + 3#64 at h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    simpa only [nextDouble, show 0x3350 + 8*index.val + 3 = 0x3353 + 8*index.val by omega] using h
  have dstV : v.regValue .rdi = stackPtr s - 336 := effect.writes.trans r13
  have inputV : ProjectiveAt v (stackPtr s - 336) point :=
    input.of_bytes_eq (fun i hi => by rw [memory])
  have atCall : atRow (start+1) (Extracted.textAddress+BitVec.ofNat 64 (nextDouble index).offset) := by
    rcases index with ⟨i,hi⟩
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact steps.frame (off := 0x103350) (count := 1) (stop := 0x103353) (by decide) path state base
    · exact steps.frame (off := 0x103358) (count := 1) (stop := 0x10335b) (by decide) path state base
    · exact steps.frame (off := 0x103360) (count := 1) (stop := 0x103363) (by decide) path state base
  obtain ⟨fuel,u,run',atRet,result⟩ := steps.double (nextDouble index) (.inr ⟨index,rfl⟩)
    (path.trans run) stateV atCall ripV dstV inputV
  have ret : (nextDouble index).returnRip = (0x103358 : BitVec 64) + BitVec.ofNat 64 (8*index.val) := by
    simp only [CallSite.returnRip, nextDouble, BitVec.ofNat_add]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm (BitVec.ofNat 64 (8*index.val)) (5 : BitVec 64), ← BitVec.add_assoc,
      ← BitVec.add_assoc]
    rfl
  refine ⟨1+fuel,u,run.trans run',by simpa only [ret,Nat.add_assoc] using atRet,result.toFrameState, ?_, result.rip.trans ret, result.value, ?_, ?_⟩
  · exact ⟨1+fuel, run.trans run'⟩
  · intro r hr
    apply (result.registers r hr).trans
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame.read (n := 64) (r := 3) (by simp)
    · exact frame.read (n := 64) (r := 5) (by simp)
    · exact frame.read (n := 64) (r := 12) (by simp)
    · exact frame.read (n := 64) (r := 13) (by simp)
    · exact frame.read (n := 64) (r := 14) (by simp)
    · exact frame.read (n := 64) (r := 15) (by simp)
  · intro offset len ho hl apart i hi
    rw [result.bytes offset len ho hl apart i hi, memory]

theorem double_four_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    {origin : RamState} {atRow : Nat → BitVec 64 → Prop} (steps : RoundSteps s origin boundary atRow) {start : Nat}
    (path : Advances boundary start origin t)
    (pre : Pre s boundary) (state : FrameState s t 96 1400 376)
    (base : atRow start 0x10334b)
    (rip : t.RIP = 0x10334b) (dst : t.regValue .rdi = stackPtr s - 336)
    (r13 : t.regValue .r13 = stackPtr s - 336)
    (input : ProjectiveAt t (stackPtr s - 336) point) :
    ∃ n u, Advances boundary n t u ∧ atRow (start+n) 0x103368 ∧ PointCallResult s t u boundary 0x103368 336 (ProjectiveLoop.double4 point) := by
  obtain ⟨a,u₁,ra,pa,result₁⟩ := steps.double firstDouble (.inl rfl) path state base rip dst input
  obtain ⟨b,u₂,rb,pb,result₂⟩ := double_step_tracked steps (path.trans ra) pre result₁.toFrameState ⟨0, by decide⟩
    (by exact result₁.rip) (by exact pa)
    ((result₁.registers .r13 (by simp)).trans r13) result₁.value
  obtain ⟨c,u₃,rc,pc,result₃⟩ := double_step_tracked steps ((path.trans ra).trans rb) pre result₂.toFrameState ⟨1, by decide⟩
    (by simpa using result₂.rip) (by exact pb)
    ((result₂.registers .r13 (by simp)).trans ((result₁.registers .r13 (by simp)).trans r13)) result₂.value
  obtain ⟨d,u₄,rd,pd,result₄⟩ := double_step_tracked steps (((path.trans ra).trans rb).trans rc) pre result₃.toFrameState ⟨2, by decide⟩
    (by simpa using result₃.rip) (by exact pc)
    ((result₃.registers .r13 (by simp)).trans ((result₂.registers .r13 (by simp)).trans
      ((result₁.registers .r13 (by simp)).trans r13))) result₃.value
  change atRow (start+a+b+c+d) 0x103368 at pd
  exact ⟨a+b+c+d,u₄,((ra.trans rb).trans rc).trans rd,by simpa only [Nat.add_assoc] using pd,PointCallResult.trans (PointCallResult.trans (PointCallResult.trans result₁ result₂) result₃) result₄⟩

end P256.Proofs.Projective.Multiply.Machine.Loop.Round
