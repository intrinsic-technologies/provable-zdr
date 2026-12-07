import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RetryCrypto

/-! # The result and length of the scalar call at its caller's comparison -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser CallSetup Receive Sub.Kept Pid1Entries.Phase

private def scalarRow : Row where
  anchors := []
  returns := [Span.at 0x401547]
  live := [Span.at 0x40154c]
  regs := [.rax]
  bytes := [(0x447bb0, 0x447bb8)]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem scalar_closed : scalarRow.closed = true := by kept_closed scalarRow

/-- A successful decode returns zero in EAX and 32 in the length word. A
rejected decode returns a nonzero EAX. The decoder and head span share a seed. -/
def ScalarResult (h : List Edge) (t : KernelState) : Prop :=
  ∃ b, b.size = 32 ∧ HeadDraw h b ∧
    (match Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b with
     | none => ¬ success t
     | some _ => success t ∧ wordAt t 0x447bb0 32)

theorem scalar_result_at_comparison (cov : GateTransferCoverage)
    (atScalar : ∀ {g t v}, Invariant installed g t v → Control.selected t →
      t.RIP = 0x401547 → SeedReady g t)
    (image : ImageCertificate .p256) (auth : Crypto.AtCall Crypto.secretOp)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x40154c) :
    ScalarResult h s := by
  have held := Row.holds scalarRow scalar_closed (by simp [scalarRow])
    (fun p m => by
      obtain rfl := List.mem_singleton.mp m
      exact PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)) (by simp [scalarRow]) inv
  have onS : ∃ p ∈ scalarRow.live, onSpan h (ctxOf s) p :=
    ⟨_, List.mem_singleton_self _, by change 0x40154c ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x40154c; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨g, e, v, rest, i, eq, src, dec, selE, anchor, regs, keep, stay, _⟩ :=
    held _ (here_of sel) onS
  rcases anchor with ⟨_, p, mem, _⟩ |
    ⟨p, mem, prev, old, body, im, ret, _, oldCall, _, onCall, live, ipAfter⟩
  · cases mem
  obtain rfl := List.mem_singleton.mp mem
  have atOld : old.before.RIP = 0x401547 := pc_of_at rfl rfl onCall.1 onCall.2.1
  have rows : ∀ r ∈ ReleasePC.cryptoCalls, r.1 = 0x401547 → r.2.2 = 0x40154c := by decide +kernel
  have retEq : ret = 0x40154c := rows _ oldCall.call (by rw [atOld]; rfl)
  have pcA : e.after.RIP.toNat = 0x40154c := by rw [ipAfter, retEq]; rfl
  obtain ⟨wA, after⟩ := attest_after_edge (e := e) (eq ▸ inv)
  have shape : (⟨e.before,.run i,e.after,e.events⟩ : Edge) = e := by cases e; simp_all
  have run := anchor_step inv eq dec
  obtain ⟨pre, call, mid, split, site, issued, entry, _, inside, returned⟩ :=
    validatorFirstReturn .scalar cov live selE.1 run (shape.symm ▸ after) pcA
  rw [shape] at split
  obtain ⟨b, size, origin, status⟩ := scalar_return_result atScalar image auth (split ▸ after)
    site issued entry inside returned
  rw [← split] at origin
  have clear := selected_outside_no_child after returned.1 (by rw [pcA]; decide)
  have quiet := quiet_since_anchor (r := scalarRow) inv eq clear (by decide +kernel) stay
  have endEq : h = (g ++ [e]) ++ rest := by simp [eq]
  have final := endEq ▸ origin.extend quiet.1 quiet.2
  have eax : s.regValue .rax = e.after.regValue .rax := regs _ (by decide)
  refine ⟨b, size, final, ?_⟩
  cases db : Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b with
  | none =>
    rw [db] at status
    simpa only [success, eax] using status
  | some scalar =>
    rw [db] at status
    refine ⟨by simpa only [success, eax] using status.1, ?_⟩
    obtain ⟨_, found, _⟩ := inv.endpoint.pid1Process.task
    apply bytesAt_of_gateByte inv.endpoint.refined.machine found status.2
    intro j bound
    rw [Crypto.littleBytes_size] at bound
    exact keep _ ⟨(0x447bb0,0x447bb8), List.mem_singleton_self _, by dsimp; omega, by dsimp; omega⟩

end ProvableZdr.Gate.Proof.Pid1Crypto
