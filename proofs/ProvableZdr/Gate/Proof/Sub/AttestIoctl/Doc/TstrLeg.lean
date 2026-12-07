import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrFrames
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrResult
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrControl

/-! Recover the two matching calls, apply the header contract and walk the suffix to the text RET. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup X86Proofs AttestEnc
open MapMaxDraft (HeadLegP)

private theorem before_edge {pre e rest t w} (inv : Invariant installed (pre ++ e :: rest) t w) :
    ∃ v, Invariant installed pre e.before v := by
  obtain ⟨v, snap⟩ := inv.prefix pre.length e (by simp)
  exact ⟨v, by simpa only [List.take_left] using snap⟩

/-- Assembly with the non-return instruction obligations exposed. -/
theorem leg_of_steps (retAligned : Receive.Pid1RetAlignedOwn) (liveFrames : Coverage.Pid1LiveFramesOwn)
    (head : HeadLegP) (steps : PostSteps) : TstrLegP := by
  intro h0 e w i site inv sel ret _ run sites chain
  have pcRet : e.before.RIP.toNat = 0x4060bd := by simpa using ret
  have gateRet : GateRet e.before.RIP.toNat := by
    rw [pcRet]; exact ⟨by decide, by decide, by decide +kernel⟩
  obtain ⟨pre, f, body, c, j, eq, stack, siteEq, arch, on, pc, _, len, call, iv, path, ext, _, rsp⟩ :=
    ret_split retAligned liveFrames inv sel gateRet run chain
  have choice : site = 0x402f84 ∨ site = 0x403005 := by simpa using sites
  have siteOuter : f.edge.before.RIP.toNat = 0x402f84 ∨ f.edge.before.RIP.toNat = 0x403005 := pc ▸ choice
  have five : f.length = 5 := Option.some.inj (len.symm.trans (by rcases choice with rfl | rfl <;> decide +kernel))
  have fEq : f = ⟨f.edge, 5⟩ := by cases f; simp only at five; rw [five]
  obtain ⟨ent, ipA, spA, selA⟩ := entry arch on siteOuter call
  let B := pre ++ [f.edge]
  have invB : Invariant installed (B ++ body) e.before w := by simpa [eq, B] using inv
  obtain ⟨vA, invA⟩ := Receive.attest_after_edge (eq ▸ inv)
  have soloA := dec_solo invA selA (by rw [ipA]; decide)
  obtain ⟨front, g, back, k, split, dg, pro, sg, keeps, selects, _, runG, _⟩ :=
    tstr_prologue path invB soloA ipA spA (by
      rw [show e.before.RIP = 0x4060bd from BitVec.eq_of_toNat_eq pcRet]; decide)
  let G := B ++ front
  have fullG : Invariant installed (G ++ g :: back) e.before w := by simpa [G, split] using invB
  obtain ⟨vg, invG⟩ := before_edge fullG
  have selG := solo_selected sg
  have ipG : g.before.RIP = 0x406073 := pro.1
  have push : stackChange g = .push ⟨g, 5⟩ := by
    obtain ⟨x, d, y, es⟩ := g
    cases dg
    exact (Census.F406060.step406073 invG selG ipG runG).2.1.2
  have ivPush := FrameInterval.push (fi_keeps keeps) push
  obtain ⟨mid, r, rest, splitR, ivHead, openHead, pop⟩ :=
    fi_first_pop ivPush (B := back) (by simpa [split] using iv)
  let R := G ++ g :: mid
  have fullR : Invariant installed (R ++ r :: rest) e.before w := by
    simpa [R, splitR] using fullG
  obtain ⟨vr, invR⟩ := before_edge fullR
  obtain ⟨rr, tail⟩ := last_segment (e := r) fullR.reached
  obtain ⟨hr, selHead, landing, selH⟩ := MapMaxDraft.cross_leg retAligned liveFrames head
    (callPC := 0x406073) (callee := 0x405e70) (by decide) (by decide +kernel)
    MapMaxDraft.head_rets MapMaxDraft.head_text (by decide +kernel) invR push ivHead pop rr
    (by rw [ipG]; rfl)
  have balanced := FrameInterval.pop openHead pop
  have ivRest := fi_suffix balanced rest (a := []) (by simpa [split, splitR] using iv)
  have invRest : Invariant installed ((R ++ [r]) ++ rest) e.before w := by simpa using fullR
  obtain ⟨selRest, finish⟩ := post_walk steps (by rw [landing, ipG]; rfl) selH ivRest tail invRest pcRet
  refine ⟨pre, f.edge, body, c, eq, fEq ▸ stack, siteEq, arch, on, pc, ?_, ?_⟩
  · intro o d b raw pos args
    obtain ⟨F, frame, initial⟩ := afterHead invG selG ent pro hr landing args
    exact atRet inv sel run ext rsp ent F frame (finish _ F initial)
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact on
    · rw [split, splitR] at hy
      rcases List.mem_append.mp hy with preY | past
      · exact solo_selected (selects y preY)
      · rcases List.mem_cons.mp past with rfl | younger
        · exact selG
        · rcases List.mem_append.mp younger with middle | finalPart
          · exact selHead y (List.mem_cons_of_mem _ middle)
          · rcases List.mem_cons.mp finalPart with rfl | endY
            · exact (MapMaxDraft.pop_run pop).choose_spec.2
            · exact selRest y endY

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
