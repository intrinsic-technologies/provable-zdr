import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfLit
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Shgetc

/-! # `vfscanf`: a literal byte read through `__shgetc`

At the loop head with the buffer used up (`i = e`), the literal's read calls
`__shgetc`, which refills through `__uflow` and `string_read`. Before the end of
the piece it returns the next byte and buffers `min (len − i) 257` bytes; at the
end it returns EOF, and `vfscanf` returns −1 if nothing was matched yet. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

theorem pcRefillShgetc : place_vfscanf.pc Fn.vfscanf.code 140 = 4257147#64 := by decide +kernel

theorem eof_ne : ∀ b : UInt8, (BitVec.setWidth 32 b.toBitVec = 4294967295#32) = False := by decide +kernel

/-- The `-1` result when nothing was matched. -/
def eofResult (mt : Nat) : BitVec 32 := if BitVec.ofNat 32 mt = 0#32 then 4294967295#32 else BitVec.ofNat 32 mt

set_option maxHeartbeats 8000000 in
theorem litCall {c : VfCall} {B p : BitVec 64} {j i mt : Nat} {gp : BitVec 32} {d : BitVec 8} {s : SF}
    {v : Regs} {m : KernelData} {Bk : Nat} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (pre : VfPre c B p) (h : VfAt c B p j i i mt gp d s v m)
    {ch : UInt8} (hj : j < 11) (fb : memLoad c.mem (4272247#64 + BitVec.ofNat 64 j) 8 = ch.toBitVec)
    (lit : isLit ch = true)
    (hit : ∀ (_ : i < c.bs.length), ch = c.bs[i]! → ∀ v' m' s',
      VfAt c B p (j + 1) (i + 1) (i + min (c.bs.length - i) 257) mt gp d s' v' m' → Runs Bk (vfHead v' m') Q)
    (miss : i < c.bs.length → ch ≠ c.bs[i]! → ∀ v' m', VfOut c B p (BitVec.ofNat 32 mt) gp d v' m' →
      Runs Bk (vfExit v' m') Q)
    (eof : i = c.bs.length → ∀ v' m', VfOut c B p (eofResult mt) gp d v' m' → Runs Bk (vfExit v' m') Q) :
    Runs (3200 + Bk) (vfHead v m) Q := by
  have ilen : i ≤ c.bs.length := h.elen
  have hs := h.fr.space
  have fr := pre.frame
  have sep := pre.sep
  have fl := pre.low
  have plow := pre.piece.low
  have ej := toNat_add_ofNat (show (4272247#64 : BitVec 64).toNat + 11 ≤ Memory.userLimit by decide) hj
  have fmtB : ∀ {k : KernelData} {gp' : BitVec 32} {d' : BitVec 8}, VfFrame c B p gp' d' k →
      memLoad k (4272247#64 + BitVec.ofNat 64 j) 8 = ch.toBitVec := fun fk => by
    rw [fk.loadIn pre (y := 4272247#64) (n := 11) (by decide) pre.fmtFrame pre.fmtFile pre.fmtAp pre.fmtDst
      (by rw [ej]; omega) (by rw [ej]; omega)]
    exact fb
  have fmtR : ∀ {k : KernelData}, Memory.space k = Memory.space c.mem →
      Readable k (4272247#64 + BitVec.ofNat 64 j) 1 := fun hk =>
    readOfSpace hk (pre.fmt.2.1.sub (by rw [ej]; omega) (by rw [ej, scanFormat_length]; omega))
  have srcB : i < c.bs.length → ∀ {k : KernelData} {gp' : BitVec 32} {d' : BitVec 8}, VfFrame c B p gp' d' k →
      memLoad k (c.src + BitVec.ofNat 64 i) 8 = (c.bs[i]!).toBitVec := fun hi => fun fk => by
    have ei := toNat_add_ofNat plow (show i < c.bs.length + 1 by omega)
    rw [fk.loadIn pre (y := c.src) (n := c.bs.length + 1) plow pre.pieceFrame pre.pieceFile pre.pieceAp
      pre.pieceDst (by rw [ei]; omega) (by rw [ei]; omega)]
    have := pre.piece.byte i (by omega)
    simp only [List.getElem_append_left hi] at this
    rw [this]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have pieceIn : ∀ {k : KernelData} {gp' : BitVec 32} {d' : BitVec 8}, VfFrame c B p gp' d' k →
      Piece k c.src c.bs := fun fk => by
    have al := pre.apReg.low
    refine pre.piece.kept fk.kept (fun w hw => ?_)
    simp only [VfCall.foot, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact Apart.within pre.pieceFrame plow fl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by dsimp only; omega)
    · exact pre.pieceFile
    · exact Apart.within pre.pieceAp plow al (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by dsimp only; omega)
    · exact pre.pieceDst
  apply Runs.mono
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b9_eval]
    scan_simp [h.r12, fmtB h.fr, fmtR hs, lit_nz _ lit, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b10_eval]
    scan_simp [sw_8_64_8, sw_32_64, sw_8_64_32, lit_ns1 _ lit, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b11_eval]
    scan_simp [sw_8_64_8, sw_32_64, sw_8_64_32, lit_ns2 _ lit, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b12_eval]
    scan_simp [sw_8_64_8, sw_32_64, sw_8_64_32, lit_pct _ lit, lit_pctB _ lit, Thread.enter_of_func lookupVf,
      Fn.vfscanf.ir]
    rfl
  apply Runs.callK shlimS_within (c := ⟨⟨_, memStore m (B + 216#64) 4256737#64⟩, c.src, s⟩) lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b14_eval]
    scan_simp [h.r4, h.r15, fr.wrL, pcLitShlim]
    rfl
  · have hs' : Memory.space (memStore m (B + 216#64) 4256737#64) = Memory.space c.mem := by
      simp only [space_memStore]; exact hs
    refine ⟨⟨rfl, rfl⟩, ?r, ?s, ?l⟩
    all_goals call_norm
    case r => exact ⟨fr.rdL hs' (by decide), by scan_simp [fr.hitL]; decide⟩
    case s => exact (sep.subR 216 8 (by decide) (by decide)).ofSpace hs'
    case l =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals scan_simp [sep.out, sep.outA0, h.live.flags, h.live.rpos, h.live.rend, h.live.wpos, h.live.wbase,
        h.live.read, h.live.buf, h.live.size, h.live.mode, h.live.lock, h.live.cookie, h.live.shend, h.live.shlim,
        h.live.shcnt]
  · intro o1 post1
    obtain ⟨⟨tag1, rsp1, keep1⟩, df1, live1, kept1⟩ := post1
    call_norm at tag1 rsp1 keep1 df1 live1 kept1
    try simp only [h.r15] at live1 kept1
    simp only [SF.shlimTo, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at live1
    obtain ⟨w3, w5, w12, w13, w14, w15, wctl⟩ := keep1
    have hs1 : Memory.space o1.store = Memory.space c.mem := by
      rw [kept1.space]; simp only [space_memStore]; exact hs
    have k1 : KeptBytes m o1.store (vfInner B p) := by
      have f224 : Region m B 224 := by simpa using (fr.sub 0 224 (by decide) (by decide)).ofSpace hs
      refine KeptBytes.absorb ?_ kept1 (fun w hw => ?_)
      · exact Region.keptStore f224 (KeptBytes.refl m _) (by simp) (a := 216#64) _ (by decide)
      · simp only [List.mem_singleton] at hw; subst hw
        exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _, sep.left.low⟩
    have fr1 := h.fr.transfer pre k1
    refine ⟨by rw [tag1]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq], _,
      by simp only [Thread.enter_of_func lookupVf, Fn.vfscanf.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
    apply Runs.mono (B' := 2900 + Bk)
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b15_eval]
      scan_simp [w12, h.r12, w15, h.r15, fmtB fr1, fmtR hs1, live1.rpos, live1.shend, h.st.rpos, h.st.rend,
        sw_8_64_8, sw_32_64, sw_8_64_32, lit_pct _ lit, lit_pctB _ lit, sep.left.rdL, Thread.enter_of_func lookupVf,
        Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b16_eval]
      scan_simp [Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    have hs2 : Memory.space (memStore o1.store (B + 216#64) 4257147#64) = Memory.space c.mem := by
      simp only [space_memStore]; exact hs1
    have k2 : KeptBytes o1.store (memStore o1.store (B + 216#64) 4257147#64) (vfInner B p) := by
      have f224 : Region o1.store B 224 := by simpa using (fr.sub 0 224 (by decide) (by decide)).ofSpace hs1
      exact Region.keptStore f224 (KeptBytes.refl _ _) (by simp) (a := 216#64) _ (by decide)
    have fr2 := fr1.transfer pre k2
    apply Runs.callK shgetc_within (c := ⟨⟨_, memStore o1.store (B + 216#64) 4257147#64⟩, c.src, c.bs,
      { s with shlim := 0#64, shcnt := c.src - s.rpos, shend := s.rend }, i⟩) lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b50_eval]
      scan_simp [rsp1, w15, h.r15, fr.wrL, pcRefillShgetc]
      rfl
    · refine ⟨⟨rfl, rfl⟩, ?r, ?d, ?s, ?l, ?ck, ilen, pieceIn fr2, ?pa, ?pf, Or.inl rfl⟩
      all_goals call_norm
      case r => exact ⟨fr.rdL hs2 (by decide), by scan_simp [fr.hitL]; decide⟩
      case d => rw [df1, h.df]; exact pre.df
      case s => exact (sep.subR 80 144 (by decide) (by decide)).ofSpace hs2
      case l =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals scan_simp [hs1, sep.out, sep.outA0, live1.flags, live1.rpos, live1.rend, live1.wpos, live1.wbase,
          live1.read, live1.buf, live1.size, live1.mode, live1.lock, live1.cookie, live1.shend, live1.shlim,
          live1.shcnt]
      case ck => exact h.st.cookie
      case pa =>
        exact Apart.of_space' hs2 (Apart.within pre.pieceFrame plow fl (Nat.le_refl _) (Nat.le_refl _)
          (by have := toNat_add_ofNat fr.read.1 (show 80 < 640 by omega); omega)
          (by have := toNat_add_ofNat fr.read.1 (show 80 < 640 by omega); omega))
      case pf => exact Apart.of_space' hs2 pre.pieceFile
    · intro o2 post2
      obtain ⟨⟨tag2, rsp2, keep2⟩, df2, kept2, res2⟩ := post2
      call_norm at tag2 rsp2 keep2 df2 kept2 res2
      obtain ⟨x3, x5, x12, x13, x14, x15, xctl⟩ := keep2
      have hs3 : Memory.space o2.store = Memory.space c.mem := by rw [kept2.space]; exact hs2
      have k3 : KeptBytes (memStore o1.store (B + 216#64) 4257147#64) o2.store (vfInner B p) :=
        kept2.widen (fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact ⟨(B, 224), by simp, by dsimp only; have := toNat_add_ofNat fr.read.1 (show 80 < 640 by omega); omega,
              by dsimp only; have := toNat_add_ofNat fr.read.1 (show 80 < 640 by omega); omega,
              by dsimp only; omega⟩
          · exact ⟨(p, 232), by simp, Nat.le_refl _, Nat.le_refl _, sep.left.low⟩)
      have fr3 := fr2.transfer pre k3
      refine ⟨by rw [tag2]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq], _,
        by simp only [Thread.enter_of_func lookupVf, Fn.vfscanf.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
      apply Runs.mono (B' := 200 + Bk)
      by_cases hi : i < c.bs.length
      · have hn : min (min (c.bs.length - i) 257) 1 = 1 := by omega
        simp only [ReadCall.n, ReadCall.k, hn, ReadCall.uf, ReadCall.after, ReadCall.cnt, ↓reduceIte] at res2
        obtain ⟨ax2, live2⟩ := res2
        rw [srcB hi fr2] at ax2
        apply Runs.stepK lookupVf 20
        · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b51_eval]
          scan_simp [x12, w12, h.r12, fmtB fr3, fmtR hs3, sw_8_64_8, sw_32_64, sw_8_64_32,
            Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
          rfl
        show Runs (180 + Bk) _ _
        by_cases heq : ch = c.bs[i]!
        · apply Runs.mono
          apply Runs.stepK lookupVf 20
          · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b18_eval]
            scan_simp [ax2, heq, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
            rfl
          apply Runs.stepK lookupVf 20
          · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b52_eval]
            scan_simp [x15, w15, h.r15, hs3, sep.left.rdL, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
            rfl
          apply Runs.stepK lookupVf 20
          · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b38_eval]
            scan_simp [ofNat_add1, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
            rfl
          refine hit hi heq _ _ _ ⟨?r3, ?r4, ?r5, ?r12, ?r15, ?df, ?ctl, fr3, live2, ?st, by omega, by omega⟩
          case r3 => call_norm; rw [x3, w3, h.r3]; rfl
          case r4 => call_norm; rw [rsp2]
          case r5 => call_norm; rw [x5, w5, h.r5]
          case r12 => call_norm; rw [x12, w12, h.r12, BitVec.add_assoc, ofNat_add1]
          case r15 => call_norm; rw [x15, w15, h.r15]
          case df => call_norm; rw [df2, df1, h.df]
          case ctl =>
            have hc := h.ctl
            simp only [savedControls] at hc wctl xctl ⊢
            try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at wctl xctl ⊢
            rw [xctl, wctl]; exact hc
          case st => exact ⟨rfl, rfl, rfl, by simp only [h.st.mode]; decide⟩
          all_goals first | decide | omega
        · apply Runs.mono
          apply Runs.stepK lookupVf 20
          · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b18_eval]
            scan_simp [ax2, eq_false (zext32_ne heq), eq_false (zext32_ne (Ne.symm heq)), sw_8_64_8, sw_32_64,
              sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
            rfl
          apply Runs.stepK lookupVf 20
          · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b19_eval]
            scan_simp [x15, w15, h.r15, hs3, sep.left.rdL, live2.shlim, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
            rfl
          apply Runs.stepK lookupVf 20
          · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b20_eval]
            scan_simp [x15, w15, h.r15, hs3, sep.left.rdL, sep.left.wrL, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
            rfl
          apply Runs.stepK lookupVf 20
          · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b21_eval]
            scan_simp [ax2, zext_msb, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
            rfl
          refine miss hi heq _ _ ⟨?r4, ?r5, ?df, ?ctl, ?fr⟩
          case r4 => call_norm; rw [rsp2]
          case r5 => call_norm; rw [x5, w5, h.r5, sw_ofNat]
          case df => call_norm; rw [df2, df1, h.df]
          case ctl =>
            have hc := h.ctl
            simp only [savedControls] at hc wctl xctl ⊢
            try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at wctl xctl ⊢
            rw [xctl, wctl]; exact hc
          case fr =>
            refine fr3.transfer pre ?_
            exact Region.keptStore (sep.left.ofSpace hs3) (KeptBytes.refl _ _) (by simp) (a := 8#64) _ (by decide)
          all_goals first | decide | omega
        all_goals first | decide | omega
      · have hn : min (min (c.bs.length - i) 257) 1 = 0 := by omega
        simp only [ReadCall.n, ReadCall.k, hn, ReadCall.uf, ReadCall.after, ReadCall.cnt] at res2
        obtain ⟨ax2, live2⟩ := res2
        have ieq : i = c.bs.length := by omega
        apply Runs.mono
        apply Runs.stepK lookupVf 20
        · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b51_eval]
          scan_simp [x12, w12, h.r12, fmtB fr3, fmtR hs3, sw_8_64_8, sw_32_64, sw_8_64_32,
            Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
          rfl
        apply Runs.stepK lookupVf 20
        · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b18_eval]
          scan_simp [ax2, eof_ne, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
          rfl
        apply Runs.stepK lookupVf 20
        · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b19_eval]
          scan_simp [x15, w15, h.r15, hs3, sep.left.rdL, live2.shlim, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
          rfl
        apply Runs.stepK lookupVf 20
        · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b21_eval]
          scan_simp [ax2, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
          rfl
        apply Runs.stepK lookupVf 20
        · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b271_eval]
          scan_simp [x5, w5, h.r5, sw_ofNat, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
          rfl
        refine eof ieq _ _ ⟨?r4, ?r5, ?df, ?ctl, fr3⟩
        case r4 => call_norm; rw [rsp2]
        case r5 =>
          call_norm
          unfold eofResult
          split <;> simp
        case df => call_norm; rw [df2, df1, h.df]
        case ctl =>
          have hc := h.ctl
          simp only [savedControls] at hc wctl xctl ⊢
          try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at wctl xctl ⊢
          rw [xctl, wctl]; exact hc
        all_goals first | decide | omega
      all_goals first | decide | omega
    all_goals first | decide | omega | (simp only [ReadCall.k]; omega)
  all_goals first | decide | omega | (simp only [ReadCall.k]; omega)

end ProvableZdr.Llama2c.Musl.Fmt.Scan
