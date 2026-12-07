import ProvableZdr.Llama2c.Img.Evals402
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Toread

/-! # `__shlim(f, lim)` on vsscanf's string FILE, with DF kept

`shlim = lim`, `shcnt = buf - rpos`, `shend = rpos + lim` if `lim ≠ 0` and
`rend - rpos > lim` (signed), else `rend`. B's `Stdio.Shlim.within` gives the
same stores but states only the ABI registers; the sscanf path needs DF. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore

set_option maxRecDepth 8192 in
theorem lookupShlimS : image.func "__shlim" = some (Fn.__shlim.ir place___shlim) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__shlim.fn, place___shlim⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__shlim")) rfl

/-- The FILE after `__shlim(f, lim)`. -/
def SF.shlimTo (s : SF) (src lim : BitVec 64) : SF :=
  { s with shlim := lim, shcnt := src - s.rpos,
           shend := if lim ≠ 0#64 ∧ lim.toInt < (s.rend - s.rpos).toInt then s.rpos + lim else s.rend }

def shlimSpecS : FnSpec KernelData where
  Ctx := FileCall
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Sep m (word v 7) 232 c.rsp 8 ∧ Live m (word v 7) c.src c.s
  post c o := c.Returns o ∧ o.values[22] = c.args[22] ∧
    Live o.store (word c.args 7) c.src (c.s.shlimTo c.src (word c.args 6)) ∧
    KeptBytes c.mem o.store [(word c.args 7, 232)]

private theorem signedGt' (a b : BitVec 64) :
    (!((cmpSpec a b).ZF || (cmpSpec a b).SF != (cmpSpec a b).OF)) = decide (b.toInt < a.toInt) := by
  rw [cmpSpec_ZF, Refine.cmpSpec_lt, Refine.beq_or_toInt_lt, Bool.eq_iff_iff]
  simp

private theorem signedGt'' (a b : BitVec 64) :
    (!((a == b) || (cmpSpec a b).SF != (cmpSpec a b).OF)) = decide (b.toInt < a.toInt) := by
  rw [Refine.cmpSpec_lt, Refine.beq_or_toInt_lt, Bool.eq_iff_iff]
  simp

set_option maxHeartbeats 4000000 in
theorem shlimS_within : SatisfiesWithin image "__shlim" shlimSpecS (fun _ => 15) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, sep, live⟩
  change FileCall at c
  generalize hp : word c.args 7 = p at sep live
  generalize hl : word c.args 6 = lim
  have entry : Thread.enterFn image "__shlim" c.args c.mem [] =
      some ⟨"__shlim", 0, 0, ⟨c.args, Fn.__shlim.b0 place___shlim, c.mem⟩, []⟩ := by
    rw [Thread.enterFn_of_func lookupShlimS]; rfl
  have g4 : Value.get 64 c.args[4] = c.rsp := rfl
  have g6 : Value.get 64 c.args[6] = lim := hl
  have g7 : Value.get 64 c.args[7] = p := hp
  have rr : Readable c.mem c.rsp 8 := ret.1
  have rret : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit := ret.2
  have hret : c.ret = memLoad c.mem c.rsp 64 := rfl
  have fr : Region c.mem (c.rsp + 0#64) 8 := by simpa using sep.right
  have sep0 : Sep c.mem p 232 c.rsp 8 := sep
  refine within_of_runs entry ?_
  by_cases h0 : lim = 0#64
  · apply Runs.mono
    apply Runs.stepK lookupShlimS 8
    · rw [Thread.blockStep_enter lookupShlimS, Fn.__shlim.b0_eval]
      scan_simp [g6, g7, h0, sep.left.rdL, sep.left.wrL, sep.left.skipL, live.rpos, live.buf, live.rend,
        Thread.enter_of_func lookupShlimS, Fn.__shlim.ir]
      rfl
    apply Runs.doneK lookupShlimS 2
    · rw [Thread.blockStep_enter lookupShlimS, Fn.__shlim.b2_eval]
      scan_simp [g4, g7, sep.left.wrL, sep.right.rd0L, sep.symm.outA0, sep.outB0, rret, rr]
      rfl
    · refine ⟨⟨rfl, rfl, ?qc⟩, rfl, ?ql, ?qk⟩
      case qc =>
        call_norm; simp only [savedControls]
        try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl⟩
      case ql =>
        rw [hp, hl]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals scan_simp [SF.shlimTo, h0, g6, signedGt'', decide_eq_true_eq, sep.left.skipL, sep.left.hitL, sep.left.skipA0L, live.flags, live.rpos,
          live.rend, live.wpos, live.wbase, live.read, live.buf, live.size, live.mode, live.lock, live.cookie,
          live.shend, live.shlim, live.shcnt]
      case qk => rw [hp]; kept_chain sep.left
    all_goals first | decide | (dsimp only; omega)
  · apply Runs.mono
    apply Runs.stepK lookupShlimS 8
    · rw [Thread.blockStep_enter lookupShlimS, Fn.__shlim.b0_eval]
      scan_simp [g6, g7, h0, sep.left.rdL, sep.left.wrL, sep.left.skipL, live.rpos, live.buf, live.rend,
        Thread.enter_of_func lookupShlimS, Fn.__shlim.ir]
      rfl
    apply Runs.stepK lookupShlimS 5
    · rw [Thread.blockStep_enter lookupShlimS, Fn.__shlim.b1_eval]
      scan_simp [signedGt'', g6, Thread.enter_of_func lookupShlimS, Fn.__shlim.ir]
      rfl
    apply Runs.doneK lookupShlimS 2
    · rw [Thread.blockStep_enter lookupShlimS, Fn.__shlim.b2_eval]
      scan_simp [g4, g7, sep.left.wrL, sep.right.rd0L, sep.symm.outA0, sep.outB0, rret, rr]
      rfl
    · refine ⟨⟨rfl, rfl, ?qc⟩, rfl, ?ql, ?qk⟩
      case qc =>
        call_norm; simp only [savedControls]
        try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl⟩
      case ql =>
        rw [hp, hl]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals scan_simp [SF.shlimTo, h0, g6, signedGt'', decide_eq_true_eq, sep.left.skipL, sep.left.hitL, sep.left.skipA0L, live.flags, live.rpos,
          live.rend, live.wpos, live.wbase, live.read, live.buf, live.size, live.mode, live.lock, live.cookie,
          live.shend, live.shlim, live.shcnt]
      case qk => rw [hp]; kept_chain sep.left
    all_goals first | decide | (dsimp only; omega)

end ProvableZdr.Llama2c.Musl.Fmt.Scan
