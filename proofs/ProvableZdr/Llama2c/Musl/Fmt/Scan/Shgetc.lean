import ProvableZdr.Llama2c.Img.Evals403
import ProvableZdr.Llama2c.Img.Evals404
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Uflow

/-! # `__shgetc` on vsscanf's string FILE

The two ways the release path reaches it: with `shlim = 0` (literal matching;
`__uflow`, then the byte or EOF), and at a width limit already reached (EOF
without a call). -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

set_option maxRecDepth 8192 in
theorem lookupShgetc : image.func "__shgetc" = some (Fn.__shgetc.ir place___shgetc) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__shgetc.fn, place___shgetc⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__shgetc")) rfl

theorem byte_msb (b : BitVec 8) : ((b.setWidth 64).setWidth 32).msb = false := by
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_setWidth, decide_eq_false_iff_not, Nat.not_le]
  have := b.isLt
  omega

theorem pcUflowRet : place___shgetc.pc Fn.__shgetc.code 16 = 4252552#64 := by decide +kernel

/-- `shcnt(f)` at entry: characters consumed since the last `shlim`. -/
def ReadCall.cnt (c : ReadCall) : BitVec 64 := c.s.rpos - c.src + c.s.shcnt
/-- The FILE after `__uflow`. -/
def ReadCall.uf (c : ReadCall) : SF := { c.after with mode := (c.s.mode - 1) ||| c.s.mode }

def shgetcSpec : FnSpec KernelData where
  Ctx := ReadCall
  pre c v m := c.Holds v m ∧ c.Returnable ∧ v[22].get 1 = 0 ∧
    Sep m (word v 7) 232 (c.rsp - 136) 144 ∧ Live m (word v 7) c.src c.s ∧
    c.s.cookie = c.src + BitVec.ofNat 64 c.pos ∧ c.pos ≤ c.bs.length ∧
    Piece m c.src c.bs ∧ Apart m c.src (c.bs.length + 1) (c.rsp - 136) 144 ∧
    Apart m c.src (c.bs.length + 1) (word v 7) 232 ∧
    (c.s.shlim = 0#64 ∨ (c.s.shlim ≠ 0#64 ∧ c.s.shlim.toInt ≤ c.cnt.toInt))
  post c o := c.Returns o ∧ o.values[22] = c.args[22] ∧
    KeptBytes c.mem o.store [(c.rsp - 136, 136), (word c.args 7, 232)] ∧
    (if c.s.shlim = 0#64 then
      (if c.n = 1 then
        word o.values 0 = (memLoad c.mem (c.src + BitVec.ofNat 64 c.pos) 8).setWidth 64 ∧
        Live o.store (word c.args 7) c.src
          { c.uf with shend := c.uf.rend, shcnt := c.src - c.uf.rpos + (c.cnt + 1#64) }
       else
        word o.values 0 = 4294967295#64 ∧
        Live o.store (word c.args 7) c.src
          { c.uf with shend := c.uf.rpos, shlim := 18446744073709551615#64, shcnt := c.src - c.uf.rpos + c.cnt })
     else
      word o.values 0 = 4294967295#64 ∧
      Live o.store (word c.args 7) c.src
        { c.s with shend := c.s.rpos, shlim := 18446744073709551615#64, shcnt := c.src - c.s.rpos + c.cnt })

set_option maxHeartbeats 20000000 in
theorem shgetc_within : SatisfiesWithin image "__shgetc" shgetcSpec (fun c => 9 * c.k + 220) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, df, sep, live, cookie, posLe, piece, srcApart, srcFile, lim⟩
  change ReadCall at c
  have fr := sep.right
  obtain ⟨-, -⟩ := (fr.base_toNat (by decide) : 136 ≤ c.rsp.toNat ∧ _)
  have rsp : c.rsp = (c.rsp - 136) + 136#64 := by bv_omega
  generalize hB : c.rsp - 136 = B at fr sep srcApart rsp
  generalize hp : word c.args 7 = p at sep live srcFile
  have entry : Thread.enterFn image "__shgetc" c.args c.mem [] =
      some ⟨"__shgetc", 0, 0, ⟨c.args, Fn.__shgetc.b0 place___shgetc, c.mem⟩, []⟩ := by
    rw [Thread.enterFn_of_func lookupShgetc]; rfl
  have g4 : Value.get 64 c.args[4] = B + 136#64 := rsp
  have g7 : Value.get 64 c.args[7] = p := hp
  have rret : (memLoad c.mem (B + 136#64) 64).toNat < Memory.userLimit := by
    have := ret.2; unfold Call.ret at this; rw [rsp] at this; exact this
  have hret : c.ret = memLoad c.mem (B + 136#64) 64 := by unfold Call.ret; rw [rsp]
  have klist : [(c.rsp - 136, 136), (word c.args 7, 232)] = [(B, 136), (p, 232)] := by rw [hB, hp]
  have plow := piece.low
  rcases lim with lim | ⟨lim0, limle⟩
  · -- shlim = 0: __uflow
    refine within_of_runs entry ?_
    apply Runs.mono
    have fr136 : Region c.mem B 136 := by simpa using fr.sub 0 136 (by decide) (by decide)
    have k0 : KeptBytes c.mem (memStore (memStore (memStore c.mem (B + 128#64) (Value.get 64 c.args[5]))
        (B + 120#64) (Value.get 64 c.args[3])) (B + 104#64) 4252552#64) [(B, 136), (p, 232)] := by
      kept_chain fr136
    apply Runs.stepK lookupShgetc 12
    · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b0_eval]
      scan_simp [g4, g7, fr.wrL, sep.left.rdL, sep.out, live.shlim, live.rpos, live.buf, live.shcnt, lim,
        Thread.enter_of_func lookupShgetc, Fn.__shgetc.ir]
      rfl
    apply Runs.mono (B' := 9 * c.k + 208)
    apply Runs.callK uflow_within (c := ⟨⟨_, memStore (memStore (memStore c.mem (B + 128#64) (Value.get 64 c.args[5]))
        (B + 120#64) (Value.get 64 c.args[3])) (B + 104#64) 4252552#64⟩, c.src, c.bs, c.s, c.pos⟩) lookupShgetc 2
    · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b2_eval]
      scan_simp [fr.wrL, pcUflowRet]
      rfl
    · have hs : Memory.space (memStore (memStore (memStore c.mem (B + 128#64) (Value.get 64 c.args[5]))
          (B + 120#64) (Value.get 64 c.args[3])) (B + 104#64) 4252552#64) = Memory.space c.mem := by
        simp only [space_memStore]
      refine ⟨⟨rfl, rfl⟩, ?r, df, ?s, ?l, cookie, posLe, ?pc, ?pa, ?pf⟩
      all_goals call_norm
      case r => exact ⟨fr.rdL hs (by decide), by scan_simp [fr.hitL]; decide⟩
      case s => exact (sep.subR0 112 (by decide) (by decide)).ofSpace hs
      case l =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals scan_simp [g7, sep.out, sep.outA0, live.flags, live.rpos, live.rend, live.wpos, live.wbase,
          live.read, live.buf, live.size, live.mode, live.lock, live.cookie, live.shend, live.shlim, live.shcnt]
      case pc =>
        refine piece.kept k0 (fun w hw => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact Apart.within srcApart plow fr.low (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            (by dsimp only; omega)
        · exact srcFile
      case pa =>
        exact Apart.of_space' hs (Apart.within srcApart plow fr.low (Nat.le_refl _) (Nat.le_refl _)
          (Nat.le_refl _) (by omega))
      case pf => exact Apart.of_space' hs srcFile
    · intro o1 post1
      obtain ⟨⟨tag1, rsp1, keep1⟩, df1, ax1, live1, kept1⟩ := post1
      call_norm at tag1 rsp1 keep1 df1 ax1 live1 kept1
      obtain ⟨w3, w5, w12, w13, w14, w15, wctl⟩ := keep1
      simp only [savedControls] at wctl
      try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at wctl
      have hs1 : Memory.space o1.store = Memory.space c.mem := by rw [kept1.space]; simp only [space_memStore]
      have hn1 : c.n ≤ 1 := by unfold ReadCall.n; omega
      have hW : ∀ a : BitVec 64, 112 ≤ a.toNat → ∀ w ∈ [(B, 104), (p, 232)], w = (p, 232) ∨
          ∃ o : BitVec 64, w.1 = B + o ∧ o.toNat + w.2 ≤ 144 ∧ (a.toNat + 64 / 8 ≤ o.toNat ∨ o.toNat + w.2 ≤ a.toNat) := by
        intro a ha w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · refine Or.inr ⟨0#64, by simp, ?_, Or.inr ?_⟩ <;> dsimp only <;> simp only [BitVec.toNat_ofNat] <;> omega
        · exact Or.inl rfl
      have hs0 : Memory.space (memStore (memStore (memStore c.mem (B + 128#64) (Value.get 64 c.args[5]))
          (B + 120#64) (Value.get 64 c.args[3])) (B + 104#64) 4252552#64) = Memory.space c.mem := by
        simp only [space_memStore]
      have l120 : memLoad o1.store (B + 120#64) 64 = Value.get 64 c.args[3] := by
        rw [kept1.loadFrame (sep.ofSpace hs0) (by decide) (hW _ (by decide))]; scan_simp [fr.skipL, fr.hitL]
      have l128 : memLoad o1.store (B + 128#64) 64 = Value.get 64 c.args[5] := by
        rw [kept1.loadFrame (sep.ofSpace hs0) (by decide) (hW _ (by decide))]; scan_simp [fr.skipL, fr.hitL]
      have l136 : memLoad o1.store (B + 136#64) 64 = memLoad c.mem (B + 136#64) 64 := by
        rw [kept1.loadFrame (sep.ofSpace hs0) (by decide) (hW _ (by decide))]; scan_simp [fr.skipL, fr.hitL]
      have kfin : KeptBytes c.mem o1.store [(B, 136), (p, 232)] := by
        refine KeptBytes.absorb k0 kept1 (fun w hw => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ⟨_, List.mem_cons_self, Nat.le_refl _, by dsimp only; omega, by have := fr.low; dsimp only; omega⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _, Nat.le_refl _, sep.left.low⟩
      refine ⟨by rw [tag1]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq], _,
        by simp only [Thread.enter_of_func lookupShgetc, Fn.__shgetc.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
      show Runs 20 _ _
      have lim' : (c.s.shlim = 0#64) = True := eq_true lim
      rcases (show c.n = 1 ∨ c.n = 0 by omega) with hn | hn
      · have hn' : min (min (c.bs.length - c.pos) 257) 1 = 1 := hn
        have ax : Value.get 64 o1.values[0] = (memLoad c.mem (c.src + BitVec.ofNat 64 c.pos) 8).setWidth 64 := by
          have e0 := toNat_add_ofNat plow (show c.pos < c.bs.length + 1 by omega)
          have pa : Apart c.mem (c.src + BitVec.ofNat 64 c.pos) 1 B 144 :=
            Apart.within srcApart plow fr.low (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
          have pl : (c.src + BitVec.ofNat 64 c.pos).toNat + 1 ≤ Memory.userLimit := by rw [e0]; omega
          rw [ax1]; split
          · scan_simp [fr.outRead pa pl]
          · exact absurd hn ‹_›
        have e1 := toNat_add_ofNat plow (show c.pos + 1 < c.bs.length + 1 by unfold ReadCall.n ReadCall.k at hn; omega)
        have hlt : c.src.toNat < (c.src + BitVec.ofNat 64 (c.pos + 1)).toNat := by rw [e1]; omega
        apply Runs.mono (B' := 20)
        apply Runs.stepK lookupShgetc 4
        · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b3_eval]
          scan_simp [ax, byte_msb, w3, hs1, live1.rpos, live1.buf, ReadCall.after, ReadCall.n, ReadCall.k, hn', fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, sep.out,
          sep.outA0, sep.symm.out,
            Thread.enter_of_func lookupShgetc, Fn.__shgetc.ir]
          rfl
        apply Runs.stepK lookupShgetc 5
        · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b4_eval]
          scan_simp [w3, w5, hs1, live1.shlim, live1.rend, ReadCall.after, ReadCall.n, ReadCall.k, hn', lim, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, sep.out,
          sep.outA0, sep.symm.out,
            Thread.enter_of_func lookupShgetc, Fn.__shgetc.ir]
          rfl
        apply Runs.stepK lookupShgetc 7
        · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b6_eval]
          scan_simp [w3, hs1, hlt, Refine.cmpSpec_CF, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, sep.out,
          sep.outA0, sep.symm.out, Thread.enter_of_func lookupShgetc, Fn.__shgetc.ir]
          rfl
        apply Runs.doneK lookupShgetc 4
        · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b8_eval]
          scan_simp [rsp1, hs1, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, sep.out,
          sep.outA0, sep.symm.out, l120, l128, l136, rret]
          rfl
        · refine ⟨⟨?qt, ?qr, ?qc⟩, ?qd, ?qk, ?qv⟩
          case qt => rw [hret]
          case qr => call_norm; rw [g4]; bv_omega
          case qc =>
            call_norm; simp only [savedControls, w12, w13, w14, w15, true_and]
            try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
            exact wctl
          case qd =>
            try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
            exact df1
          case qk =>
            rw [klist]
            refine Region.keptStore sep.left ?_ (by simp) _ (by decide)
            refine Region.keptStore sep.left ?_ (by simp) _ (by decide)
            exact kfin
          case qv =>
            rw [ite_eq_left lim, ite_eq_left hn]
            refine ⟨by call_norm; try exact ax, ?_⟩
            rw [hp]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            all_goals scan_simp [ReadCall.uf, ReadCall.after, ReadCall.cnt, ReadCall.n, ReadCall.k, hn', hs1,
              BitVec.ofNat_add, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, sep.out,
          sep.outA0, sep.symm.out, live1.flags, live1.rpos, live1.rend, live1.wpos, live1.wbase,
            live1.read, live1.buf, live1.size, live1.mode, live1.lock, live1.cookie, live1.shend, live1.shlim, live1.shcnt]
        all_goals first | decide | (dsimp only; omega)
      · have hn' : min (min (c.bs.length - c.pos) 257) 1 = 0 := hn
        have ax : Value.get 64 o1.values[0] = 4294967295#64 := by
          rw [ax1]; split
          · exact absurd (show c.n = 1 from ‹_›) (by omega)
          · rfl
        apply Runs.mono (B' := 20)
        apply Runs.stepK lookupShgetc 4
        · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b3_eval]
          scan_simp [ax, w3, hs1, live1.rpos, live1.buf, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, sep.out,
          sep.outA0, sep.symm.out, Thread.enter_of_func lookupShgetc, Fn.__shgetc.ir]
          rfl
        apply Runs.stepK lookupShgetc 7
        · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b9_eval]
          scan_simp [w3, w5, hs1, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, sep.out,
          sep.outA0, sep.symm.out, Thread.enter_of_func lookupShgetc, Fn.__shgetc.ir]
          rfl
        apply Runs.doneK lookupShgetc 4
        · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b8_eval]
          scan_simp [rsp1, hs1, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, sep.out,
          sep.outA0, sep.symm.out, l120, l128, l136, rret]
          rfl
        · refine ⟨⟨?qt, ?qr, ?qc⟩, ?qd, ?qk, ?qv⟩
          case qt => rw [hret]
          case qr => call_norm; rw [g4]; bv_omega
          case qc =>
            call_norm; simp only [savedControls, w12, w13, w14, w15, true_and]
            try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
            exact wctl
          case qd =>
            try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
            exact df1
          case qk =>
            rw [klist]
            refine Region.keptStore sep.left ?_ (by simp) _ (by decide)
            refine Region.keptStore sep.left ?_ (by simp) _ (by decide)
            refine Region.keptStore sep.left ?_ (by simp) _ (by decide)
            exact kfin
          case qv =>
            rw [ite_eq_left lim, ite_eq_right (by omega)]
            refine ⟨by call_norm; try rfl, ?_⟩
            rw [hp]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            all_goals scan_simp [ReadCall.uf, ReadCall.after, ReadCall.cnt, ReadCall.n, ReadCall.k, hn', hs1,
              BitVec.ofNat_add, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, sep.out,
          sep.outA0, sep.symm.out, live1.flags, live1.rpos, live1.rend, live1.wpos, live1.wbase,
            live1.read, live1.buf, live1.size, live1.mode, live1.lock, live1.cookie, live1.shend, live1.shlim, live1.shcnt]
        all_goals first | decide | (dsimp only; omega)
    all_goals first | decide | (dsimp only; omega) | (simp only [ReadCall.k]; omega)
  · -- the width limit is reached: EOF without a call
    refine within_of_runs entry ?_
    apply Runs.mono
    apply Runs.stepK lookupShgetc 12
    · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b0_eval]
      scan_simp [g4, g7, fr.wrL, sep.left.rdL, sep.out, live.shlim, live.rpos, live.buf, live.shcnt, lim0,
        Thread.enter_of_func lookupShgetc, Fn.__shgetc.ir]
      rfl
    have limle' : c.s.shlim.toInt ≤ (c.s.rpos - c.src + c.s.shcnt).toInt := limle
    apply Runs.stepK lookupShgetc 2
    · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b1_eval]
      scan_simp [Refine.cmpSpec_lt, Refine.beq_or_toInt_lt, limle', Thread.enter_of_func lookupShgetc,
        Fn.__shgetc.ir]
      rfl
    apply Runs.stepK lookupShgetc 7
    · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b9_eval]
      scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, sep.out,
        sep.outA0, sep.symm.out, Thread.enter_of_func lookupShgetc, Fn.__shgetc.ir]
      rfl
    apply Runs.doneK lookupShgetc 4
    · rw [Thread.blockStep_enter lookupShgetc, Fn.__shgetc.b8_eval]
      scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, sep.out,
        sep.outA0, sep.symm.out, rret]
      rfl
    · have lim1 : ¬ c.s.shlim = 0#64 := lim0
      refine ⟨⟨?qt, ?qr, ?qc⟩, ?qd, ?qk, ?qv⟩
      case qt => rw [hret]
      case qr => call_norm; rw [g4]; bv_omega
      case qc =>
        call_norm; simp only [savedControls]
        try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl⟩
      case qd => rfl
      case qk =>
        rw [klist]
        have fr136 : Region c.mem B 136 := by simpa using fr.sub 0 136 (by decide) (by decide)
        kept_chain2 fr136, sep.left
      case qv =>
        rw [if_neg lim1]
        refine ⟨by call_norm, ?_⟩
        rw [hp]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals try scan_simp [ReadCall.cnt, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, sep.out,
        sep.outA0, sep.symm.out, live.flags, live.rpos, live.rend, live.wpos, live.wbase,
          live.read, live.buf, live.size, live.mode, live.lock, live.cookie, live.shend, live.shlim, live.shcnt]
    all_goals first | decide | (dsimp only; omega) | (simp only [ReadCall.k]; omega)
  all_goals first | decide | (dsimp only; omega) | (simp only [ReadCall.k]; omega)

end ProvableZdr.Llama2c.Musl.Fmt.Scan
