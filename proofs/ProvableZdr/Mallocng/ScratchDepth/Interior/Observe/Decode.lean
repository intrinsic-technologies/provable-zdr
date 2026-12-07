import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Sites

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open X86 X86Proofs LinuxUser LinuxUserProofs ProvableZdr.Spec ProvableZdr.Spec.Llama2c

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def Decoded (s : KernelState) := ∃ f, X86.Decode.selectForm features64 (fetchBytes s) = .ok f ∧ AllowedIn s f

private theorem locked {s : KernelState} {pc : BitVec 64} {f n off}
    (rip : s.RIP = pc) (bytes : fetchBytes s = window pc)
    (decode : X86.Decode.selectForm features64 (window pc) = .ok f)
    (address : ∀ regs, lockedAccess? f (window pc) regs pc = some (regs n + BitVec.ofNat 64 off,4))
    (line : InLine (gprOf s n + BitVec.ofNat 64 off) 4) : Decoded s := by
  refine ⟨f,bytes ▸ decode,?_⟩
  unfold AllowedIn allowedAt lockRuleAllows
  rw [bytes,show (Machine.ThreadContext.capture s).RIP = pc from rip,address]
  simp only [inCacheLine,cacheLineBytes,beq_iff_eq.mpr line,Bool.or_true]

private theorem ordinary {pc s} (bytes : fetchBytes s = window pc)
    (normal : clean (X86.Decode.selectForm features64 (window pc)) = true) : Decoded s := by
  cases eq : X86.Decode.selectForm features64 (window pc) with
  | error _ => rw [eq] at normal; contradiction
  | ok f =>
    rw [eq] at normal
    exact ⟨f,bytes ▸ eq,by simp only [AllowedIn,allowedAt,show (!Forbidden f) = true from normal,Bool.true_or]⟩

private inductive LockKind where
  | orMem | cmpxchg | xadd
  deriving DecidableEq

private def LockKind.form : LockKind → X86.Syntax.Form
  | .orMem => .OR_LOCK_MEMv_GPRv
  | .cmpxchg => .CMPXCHG_LOCK_MEMv_GPRv
  | .xadd => .XADD_LOCK_MEMv_GPRv

private def lockKind : Except String X86.Syntax.Form → Option LockKind
  | .ok .OR_LOCK_MEMv_GPRv => some .orMem
  | .ok .CMPXCHG_LOCK_MEMv_GPRv => some .cmpxchg
  | .ok .XADD_LOCK_MEMv_GPRv => some .xadd
  | _ => none

private theorem form_of_kind {d k} (h : lockKind d = some k) : d = .ok k.form := by
  unfold lockKind at h
  split at h <;> cases h <;> rfl

local macro "lock_decode" k:term : tactic => `(tactic|
  (apply form_of_kind (k := $k)
   delta X86.Decode.selectForm X86.Syntax.Form.ofNames
   simp only [←Array.findSome?_toList]
   decide +kernel))

local macro "resolve_lock" pc:ident rip:ident bytes:ident valid:ident
    address:num base:num disp:num kind:term : tactic => `(tactic|
  (by_cases here : $pc = $address
   case pos =>
     rw [here] at $rip $bytes $valid
     apply locked (pc := $address) (f := LockKind.form $kind) (n := $base) (off := $disp)
       $rip $bytes (by lock_decode $kind) _ $valid
     intro regs
     change some (regs $base + 0 + BitVec.ofNat 64 $disp,4) = _
     have zero : regs $base + 0 = regs $base := BitVec.add_zero _
     exact congrArg (fun v => some (v + BitVec.ofNat 64 $disp,4)) zero))

/-- Resolve the nine linked locked encodings into their exact physical register and displacement. -/
theorem decoded {pc : BitVec 64} {s : KernelState} (rip : s.RIP = pc) (bytes : fetchBytes s = window pc)
    (checked : checkedPC pc = true) (valid : (requirement pc).holds s) : Decoded s := by
  resolve_lock pc rip bytes valid 0x406542 3 28 .orMem
  resolve_lock pc rip bytes valid 0x406797 9 0 .cmpxchg
  resolve_lock pc rip bytes valid 0x406916 3 28 .cmpxchg
  resolve_lock pc rip bytes valid 0x406dc7 9 0 .cmpxchg
  resolve_lock pc rip bytes valid 0x40c5a2 7 0 .cmpxchg
  resolve_lock pc rip bytes valid 0x40c5ca 7 0 .cmpxchg
  resolve_lock pc rip bytes valid 0x40c5ef 7 0 .xadd
  resolve_lock pc rip bytes valid 0x40c610 7 0 .cmpxchg
  resolve_lock pc rip bytes valid 0x40c64f 7 0 .xadd
  have cases_ : requirement pc = .ordinary ∨ requirement pc = .halt := by
    unfold requirement
    split <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; solve_by_elim [BitVec.eq_of_toNat_eq])
  rcases cases_ with cleanPC | halted
  · have h := (Bool.and_eq_true_iff.mp checked).2
    rw [cleanPC] at h
    exact ordinary bytes (by simpa using h)
  · rw [halted] at valid; exact False.elim valid

end ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
