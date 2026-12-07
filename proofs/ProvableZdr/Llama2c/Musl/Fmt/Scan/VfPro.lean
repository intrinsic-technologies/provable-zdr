import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfState
import ProvableZdr.Llama2c.Img.Evals437

/-! # `vfscanf`: entry to the first loop head

The six pushes, the lock test (`lock = -1`: no `__lockfile`), `rpos = 0` so
`__toread`, then `rpos = buf ≠ 0`, the lock flag cleared, and `pos = matches = 0`. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

theorem pcProToread : place_vfscanf.pc Fn.vfscanf.code 18 = 4256634#64 := by decide +kernel

/-- The FILE as `vsscanf` builds it. -/
def SF.fresh (src : BitVec 64) : SF := ⟨0#64, 0#64, 0#32, src, 0#64, 0#64, 0#64⟩

set_option maxHeartbeats 8000000 in
theorem vfPrologue {c : VfCall} {B p : BitVec 64} {Bk : Nat} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (pre : VfPre c B p) (live0 : Live c.mem p c.src (SF.fresh c.src))
    (k : ∀ v m s, VfAt c B p 0 0 0 0 16#32 (memLoad c.mem c.dst 8) s v m → Runs Bk (vfHead v m) Q) :
    Runs (300 + Bk) ⟨"vfscanf", 0, 0, ⟨c.args, Fn.vfscanf.b0 place_vfscanf, c.mem⟩, []⟩ Q := by
  have fr := pre.frame
  have sep := pre.sep
  have fl := pre.low
  have g4 : Value.get 64 c.args[4] = B + 632#64 := pre.rsp
  have g7 : Value.get 64 c.args[7] = p := pre.hp
  have rret : (memLoad c.mem (B + 632#64) 64).toNat < Memory.userLimit := by
    have := pre.ret.2; unfold Call.ret at this; rw [pre.rsp] at this; exact this
  have src0 : (c.src = 0#64) = False := by
    apply eq_false; intro e; have := pre.piece.nonnull; rw [e] at this; exact absurd this (by decide)
  have hs0 : Memory.space c.mem = Memory.space c.mem := rfl
  apply Runs.mono
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b0_eval]
    scan_simp [g4, g7, fr.wrL, sep.out, sep.outA0, sep.left.rdL, live0.lock, Thread.enter_of_func lookupVf,
      Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b1_eval]
    scan_simp [g7, sep.out, sep.outA0, sep.left.rdL, live0.rpos, SF.fresh, Thread.enter_of_func lookupVf,
      Fn.vfscanf.ir]
    rfl
  have hsM : Memory.space (memStore (memStore (memStore (memStore (memStore (memStore (memStore c.mem (B + 624#64) (Value.get 64 c.args[15])) (B + 616#64) (Value.get 64 c.args[14])) (B + 608#64) (Value.get 64 c.args[13])) (B + 600#64) (Value.get 64 c.args[12])) (B + 592#64) (Value.get 64 c.args[5])) (B + 584#64) (Value.get 64 c.args[3])) (B + 216#64) 4256634#64) = Memory.space c.mem := by simp only [space_memStore]
  have f632 : Region c.mem B 632 := by simpa using fr.sub 0 632 (by decide) (by decide)
  apply Runs.callK toread_within (c := ⟨⟨_, (memStore (memStore (memStore (memStore (memStore (memStore (memStore c.mem (B + 624#64) (Value.get 64 c.args[15])) (B + 616#64) (Value.get 64 c.args[14])) (B + 608#64) (Value.get 64 c.args[13])) (B + 600#64) (Value.get 64 c.args[12])) (B + 592#64) (Value.get 64 c.args[5])) (B + 584#64) (Value.get 64 c.args[3])) (B + 216#64) 4256634#64)⟩, c.src, SF.fresh c.src⟩) lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b3_eval]
    scan_simp [g4, g7, fr.wrL, pcProToread]
    rfl
  · refine ⟨⟨rfl, rfl⟩, ?r, ?s, ?l⟩
    case r => call_norm; exact ⟨fr.rdL hsM (by decide), by scan_simp [fr.hitL]; decide⟩
    case s => call_norm; rw [g7]; exact (sep.subR 208 16 (by decide) (by decide)).ofSpace hsM
    case l =>
      call_norm; rw [g7]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals scan_simp [sep.out, sep.outA0, live0.flags, live0.rpos, live0.rend, live0.wpos, live0.wbase,
        live0.read, live0.buf, live0.size, live0.mode, live0.lock, live0.cookie, live0.shend, live0.shlim,
        live0.shcnt]
  · intro o1 post1
    obtain ⟨⟨tag1, rsp1, keep1⟩, df1, ax1, live1, kept1⟩ := post1
    call_norm at tag1 rsp1 keep1 df1 ax1 live1 kept1
    try simp only [g7] at live1 kept1
    obtain ⟨w3, w5, w12, w13, w14, w15, wctl⟩ := keep1
    have hs1 : Memory.space o1.store = Memory.space c.mem := by rw [kept1.space]; exact hsM
    have hs9 : Memory.space (memStore o1.store (B + 232#64) 0#32) = Memory.space c.mem := by
      simp only [space_memStore]; exact hs1
    have hW : ∀ a : BitVec 64, 224 ≤ a.toNat → ∀ w ∈ [(B + 208#64, 8), (p, 232)], w = (p, 232) ∨
        ∃ o : BitVec 64, w.1 = B + o ∧ o.toNat + w.2 ≤ 640 ∧ (a.toNat + 64 / 8 ≤ o.toNat ∨ o.toNat + w.2 ≤ a.toNat) := by
      intro a ha w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · refine Or.inr ⟨208#64, rfl, ?_, Or.inr ?_⟩ <;> dsimp only <;> simp only [BitVec.toNat_ofNat] <;> omega
      · exact Or.inl rfl
    have slot : ∀ a : BitVec 64, 584 ≤ a.toNat → a.toNat + 8 ≤ 632 →
        memLoad (memStore o1.store (B + 232#64) 0#32) (B + a) 64 = memLoad (memStore (memStore (memStore (memStore (memStore (memStore (memStore c.mem (B + 624#64) (Value.get 64 c.args[15])) (B + 616#64) (Value.get 64 c.args[14])) (B + 608#64) (Value.get 64 c.args[13])) (B + 600#64) (Value.get 64 c.args[12])) (B + 592#64) (Value.get 64 c.args[5])) (B + 584#64) (Value.get 64 c.args[3])) (B + 216#64) 4256634#64) (B + a) 64 := by
      intro a ha hb
      rw [show memLoad (memStore o1.store (B + 232#64) 0#32) (B + a) 64 = memLoad o1.store (B + a) 64 from
        fr.skipL (a := a) (b := 232#64) 0#32 hs1 (by simp only [BitVec.toNat_ofNat]; omega)]
      exact kept1.loadFrame (sep.ofSpace hsM) ⟨by omega, by decide⟩ (hW a (by omega))
    have al := pre.apReg.low
    have dl := pre.dstW.1
    have fr9 : VfFrame c B p 16#32 (memLoad c.mem c.dst 8) (memStore o1.store (B + 232#64) 0#32) := by
      refine ⟨?_, by scan_simp [fr.hitL], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine Region.keptStore f632 ?_ (by simp [VfCall.foot]) (a := 232#64) _ (by decide)
        refine KeptBytes.absorb ?_ kept1 (fun w hw => ?_)
        · kept_chain f632
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          have e208 := toNat_add_ofNat fr.read.1 (show 208 < 640 by omega)
          rcases hw with rfl | rfl
          · exact ⟨(B, 632), by simp [VfCall.foot], by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
          · exact ⟨(p, 232), by simp [VfCall.foot], Nat.le_refl _, Nat.le_refl _, sep.left.low⟩
      · rw [slot 584#64 (by decide) (by decide)]; scan_simp [fr.hitL, fr.skipL]; rfl
      · rw [slot 592#64 (by decide) (by decide)]; scan_simp [fr.hitL, fr.skipL]; rfl
      · rw [slot 600#64 (by decide) (by decide)]; scan_simp [fr.hitL, fr.skipL]; rfl
      · rw [slot 608#64 (by decide) (by decide)]; scan_simp [fr.hitL, fr.skipL]; rfl
      · rw [slot 616#64 (by decide) (by decide)]; scan_simp [fr.hitL, fr.skipL]; rfl
      · rw [slot 624#64 (by decide) (by decide)]; scan_simp [fr.hitL, fr.skipL]; rfl
      · have xl : c.ap.toNat + 4 ≤ Memory.userLimit := by omega
        have a4F : Apart c.mem c.ap 4 B 640 :=
          Apart.within pre.apFrame al fl (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)
        have a4P : Apart c.mem c.ap 4 p 232 :=
          Apart.within pre.apFile al sep.left.low (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)
        refine Eq.trans ?_ pre.gp
        rw [fr.outRead a4F xl (b := 232#64) 0#32 hs1 ⟨by decide, by decide, by decide⟩]
        rw [kept1.load (by omega) (fun w hw => ?_)]
        · scan_simp [fr.outRead a4F xl]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          have e208 := toNat_add_ofNat fr.read.1 (show 208 < 640 by omega)
          rcases hw with rfl | rfl
          · exact Apart.of_space' hsM (Apart.within a4F xl fl (Nat.le_refl _) (by omega) (by dsimp only; omega)
              (by dsimp only; omega))
          · exact Apart.of_space' hsM (Apart.within a4P xl sep.left.low (Nat.le_refl _) (by omega) (Nat.le_refl _)
              (Nat.le_refl _))
      · have xl : c.dst.toNat + 1 ≤ Memory.userLimit := dl
        rw [fr.outRead pre.dstFrame xl (b := 232#64) 0#32 hs1 ⟨by decide, by decide, by decide⟩]
        rw [kept1.load (by omega) (fun w hw => ?_)]
        · scan_simp [fr.outRead pre.dstFrame xl]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          have e208 := toNat_add_ofNat fr.read.1 (show 208 < 640 by omega)
          rcases hw with rfl | rfl
          · exact Apart.of_space' hsM (Apart.within pre.dstFrame xl fl (Nat.le_refl _) (by omega) (by dsimp only; omega)
              (by dsimp only; omega))
          · exact Apart.of_space' hsM (Apart.within pre.dstFile xl sep.left.low (Nat.le_refl _) (by omega) (Nat.le_refl _)
              (Nat.le_refl _))

    refine ⟨by rw [tag1]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq], _,
      by simp only [Thread.enter_of_func lookupVf, Fn.vfscanf.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
    apply Runs.mono (B' := 100 + Bk)
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b4_eval]
      scan_simp [w15, g7, hs1, sep.left.rdL, live1.rpos, src0, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b5_eval]
      scan_simp [Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b2_eval]
      scan_simp [rsp1, fr.wrL, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b8_eval]
      scan_simp [Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    refine k _ _ { SF.fresh c.src with rpos := c.src, rend := c.src, mode := 4294967295#32 } ⟨?r3, ?r4, ?r5, ?r12, ?r15, ?df, ?ctl, fr9, ?live, ?st, Nat.le_refl _, Nat.zero_le _⟩
    case r3 => call_norm; rw [w3]
    case r4 => call_norm; rw [rsp1]
    case r5 => call_norm
    case r12 => call_norm; rw [w12]; simpa only [word, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using pre.fmtArg
    case r15 => call_norm; rw [w15]
    case df => call_norm; rw [df1]
    case ctl =>
      simp only [savedControls] at wctl ⊢
      try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at wctl ⊢
      rw [wctl]
    case live =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals scan_simp [hs1, sep.out, sep.outA0, live1.flags, live1.rpos, live1.rend, live1.wpos, live1.wbase,
        live1.read, live1.buf, live1.size, live1.mode, live1.lock, live1.cookie, live1.shend, live1.shlim,
        live1.shcnt, SF.fresh]
    case st => exact ⟨by simp, by simp, by simp [SF.fresh], rfl⟩
    all_goals first | decide | omega
  all_goals first | decide | omega

end ProvableZdr.Llama2c.Musl.Fmt.Scan
