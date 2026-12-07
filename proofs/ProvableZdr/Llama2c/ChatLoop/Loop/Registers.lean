import ProvableZdr.Llama2c.ChatLoop.Output.SampledPosition
import ProvableZdr.Llama2c.ChatLoop.Output.DecodedGame

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs
open Compute.Greedy (Site)
open Output

/-- Register facts at blocks 22 and 45, common to the skipped, printed and EOS paths. -/
structure AtLimit (s : Site) (v w : Regs) : Prop where
  stack : word w 4 = word v 4
  bx : Assistant.index w = Assistant.index v
  bp : word w 5 = word v 5
  count : Assistant.length w = Assistant.length v
  sampler : word w 13 = word v 13
  turn : word w 14 = word v 14
  next : word w 15 = s.index v
  controls : savedControls w = savedControls v
  df : w[22] = v[22]

private theorem widenIndex {x : BitVec 64} (small : x.toNat < 32000) :
    (x.setWidth 32).setWidth 64 = x := by
  apply BitVec.toNat_inj.mp
  simp only [BitVec.toNat_setWidth]
  omega

theorem afterFlush {s v w} (h : AfterFlush s v w) (small : (s.index v).toNat < 32000) :
    AtLimit s v w := by
  refine ⟨h.stack, congrArg (BitVec.setWidth 32) h.bx, h.bp, congrArg (BitVec.setWidth 32) h.count,
    h.sampler, h.r14, ?_, h.controls, h.df⟩
  cases s with
  | initial => exact h.sample
  | subsequent => exact h.sample.trans (widenIndex small)

theorem afterSkip {s v w} (h : Passed s true v w) (small : (s.index v).toNat < 32000) :
    AtLimit s v w := by
  refine afterFlush ?_ small
  exact ⟨congrArg (Value.get 64) h.kept.stack, congrArg (Value.get 64) h.bx, congrArg (Value.get 64) h.bp,
    congrArg (Value.get 64) h.count, congrArg (Value.get 64) h.kept.sampler, congrArg (Value.get 64) h.kept.r14,
    by cases s <;> exact congrArg (Value.get 64) h.previous, h.kept.controls, h.kept.df⟩

theorem afterNewline {s v w m c o} (h : Passed s (pending v) v w) (a : Newline.Args (.eos s) w m c)
    (abi : c.Returns o) (sp : word o.values 4 = word v 4) (df : o.values[22] = v[22])
    (stop : eos s v = true) (small : (s.index v).toNat < 32000) : AtLimit s v o.values := by
  obtain ⟨bx, bp, count, sampler, turn, token, ctrl⟩ := abi.2.2
  have chosen : s.index v = 2 := by
    have eos32 : (s.index v).setWidth 32 = 2 := beq_iff_eq.mp stop
    rw [← widenIndex small, eos32]
    rfl
  exact ⟨sp, congrArg (BitVec.setWidth 32) (bx.trans (congrArg (Value.get 64) (a.bx.trans h.bx))),
    bp.trans (congrArg (Value.get 64) (a.bp.trans h.bp)),
    congrArg (BitVec.setWidth 32) (count.trans (congrArg (Value.get 64) (a.count.trans h.count))),
    sampler.trans (congrArg (Value.get 64) (a.sampler.trans h.kept.sampler)),
    turn.trans (congrArg (Value.get 64) (a.eot.trans h.kept.r14)), token.trans (a.token.trans chosen.symm),
    ctrl.trans (a.controls.trans h.kept.controls), df⟩

/-- EBP names the completed position on the second copy. The first copy tests
    the immediate one. R14B was set before forward, using the token fed to it. -/
theorem progress {s v out w m} (sample : ForwardSite.Sampled s v out m) (limit : AtLimit s out w)
    (fit : (ForwardSite.position s v).toNat < 512) :
    (Limit.position s w).toNat = (ForwardSite.position s v).toNat + 1 ∧
    Limit.wantsUser w = (ForwardSite.token s v == 2) ∧ (word w 15).toNat < 32000 := by
  have turn : (word w 14).setWidth 8 =
      (if (ForwardSite.token s v == 2) then (1 : BitVec 8) else 0) := by
    rw [limit.turn, sample.eot]
    change (mergeGPR 8 (if (cmpSpec (ForwardSite.token s v) 2).ZF then 1 else 0) (word v 14)).setWidth 8 = _
    rw [cmpSpec_ZF]
    have low (old : BitVec 64) (b : BitVec 8) : (mergeGPR 8 b old).setWidth 8 = b := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      change ((X86.Runtime.setSlice old 0 8 b).setWidth 8).getLsbD j = b.getLsbD j
      simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
      rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
      simp [hj]
    exact low ..
  refine ⟨?_, ?_, limit.next ▸ sample.token⟩
  · cases s with
    | initial => rfl
    | subsequent =>
      change ((word w 5).setWidth 32).toNat = _
      rw [limit.bp, sample.position]
      change ((((ForwardSite.position .subsequent v + 1).setWidth 64).setWidth 32).toNat) = _
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
      omega
  · unfold Limit.wantsUser
    rw [turn]
    cases (ForwardSite.token s v == 2) <;> decide

end ProvableZdr.Llama2c.ChatLoop.Loop
