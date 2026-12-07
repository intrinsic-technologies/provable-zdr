import ProvableZdr.Gate.Proof.Sub.SealSite.PlainScratch
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputWalk

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census WriteCensus Sub.Kept Launch CryptoBridge X86Proofs.Lift
open Pid1OpenSites.Launch

/-- The three saved words shared by the two output paths. -/
structure SplitWords (s : KernelState) (st : BitVec 32) (c : BitVec 64) : Prop where
  pointer : Word s 0x447b98 (0x5510f1 : BitVec 64)
  status : Word s 0x447ac4 st
  count : Word s 0x447ba8 c

theorem SplitWords.keep {s u st c} (x : SplitWords s st c)
    (same : ∀ a, 0x447ac4 ≤ a → a < 0x447bb0 → Control.gateByte u a = Control.gateByte s a) :
    SplitWords u st c :=
  ⟨x.pointer.of_bytes (fun k hk => same _ (by omega) (by change k < 8 at hk; omega)),
    x.status.of_bytes (fun k hk => same _ (by omega) (by change k < 4 at hk; omega)),
    x.count.of_bytes (fun k hk => same _ (by omega) (by change k < 8 at hk; omega))⟩

private inductive SplitStage (c : BitVec 64) (pc : BitVec 64) (zf : Bool) : Bool → Prop where
  | cmp (ip : pc = 0x403917) : SplitStage c pc zf false
  | spill (ip : pc = 0x403920) (flag : zf = (c == 1)) : SplitStage c pc zf false
  | branch (ip : pc = 0x403928) (flag : zf = (c == 1)) : SplitStage c pc zf true
  | marker (ip : pc = 0x40392e) (one : c = 1) : SplitStage c pc zf true
  | output (ip : pc = 0x405734) (zero : c ≠ 1) : SplitStage c pc zf true

private theorem SplitStage.chosen {c pc z b} (stage : SplitStage c pc z b)
    (ip : pc = 0x40392e ∨ pc = 0x405734) : b = true ∧ (pc = 0x40392e ↔ c = 1) := by
  rcases ip with rfl | rfl <;> cases stage <;> simp_all

private def SplitMem (s : KernelState) (saved : Bool) := saved = true → Word s 0x447fb0 (0x44e040 : BitVec 64)

private theorem SplitMem.keep {s u saved} (old : SplitMem s saved)
    (same : ∀ k < 8, Control.gateByte u (0x447fb0+k) = Control.gateByte s (0x447fb0+k)) :
    SplitMem u saved := fun eq => (old eq).of_bytes same

private theorem split_own (source : ReachedSource) (bx : RowHolds Bx) {h s w i u es w' c st saved}
    (inv : Invariant installed h s w) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (next : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (stage : SplitStage c s.RIP (StatusFlags.ofRFLAGS s.RFLAGS).ZF saved)
    (words : SplitWords s st c) (base : SplitMem s saved) :
    ∀ v, Here u v → (∃ p ∈ Split.live ++ Split.anchors, onSpan (h ++ [⟨s, .run i, u, es⟩]) v p) →
      ∃ b, SplitStage c v.RIP (fl v).ZF b ∧ SplitWords u st c ∧ SplitMem u b := by
  cases stage with
  | cmp ip =>
    obtain ⟨eff, su, _, same⟩ := reg_step F4011a0P10.row403917 (d := .r8) (fun _ => rfl)
      W4011a0P10.write403917 inv sel ip run
    have load := Word.load (a := 0x447ba8) inv.endpoint.refined.machine sel (by decide) words.count (by decide) (by decide)
    have flags := eff.flags
    have flag := zf_cmp (a := memLoad s.external (s.regValue .rsp + 0x1d8) 64) (b := 1) flags
    rw [phaseRsp_eq inv.endpoint.refined.machine sel ip (.inl (by decide)),
      show (0x4479d0 : BitVec 64) + 0x1d8 = 0x447ba8 by decide, load] at flag
    intro v hv _; cases here_selected su hv
    exact ⟨false, .spill eff.rip flag, words.keep (fun a _ _ => same a), by simp [SplitMem]⟩
  | spill ip flag =>
    obtain ⟨eff, _⟩ := F4011a0P10.row403920.step inv.endpoint.refined.machine sel ip run
    have selected := (fall_at F4011a0P10.step403920 (regs := []) (by decide) inv sel ip run).1
    have stored : memLoad u.external (s.regValue .rsp + 0x5e0) 64 = s.regValue .rbx := eff.writes
    have rb := rbx_on source bx inv sel ⟨⟨0x4036a8, 0x403928, []⟩, by simp [Bx],
      by change 0x4036a8 ≤ s.RIP.toNat; rw [ip]; decide, by change s.RIP.toNat ≤ 0x403928; rw [ip]; decide,
      List.nil_prefix⟩
    rw [phaseRsp_eq inv.endpoint.refined.machine sel ip (.inl (by decide)), rb] at stored
    have keep := const_frame W4011a0P10.write403920 (by decide) inv sel ip run
    intro v hv _; cases here_selected selected hv
    exact ⟨true, .branch eff.rip (by change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = _; rw [flags_of_effect eff rfl]; exact flag),
      words.keep (fun a _ hi => keep a (.inl (by change a < 0x447fb0; omega))),
      fun _ => Word.stored next.endpoint.refined.machine selected stored (by decide) (by decide)⟩
  | branch ip flag =>
    obtain ⟨ext, gpr, fs, _, _, br⟩ := jcc32_exact_step 5 0x1e06 inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
    have su := (jump_view sel ext gpr fs).1
    have same := none_frame W4011a0P10.write403928 inv sel ip run
    intro v hv _; cases here_selected su hv
    refine ⟨true, ?_, words.keep (fun a _ _ => same a), base.keep (fun k _ => same _)⟩
    rcases br with ⟨take, nxt⟩ | ⟨fall, nxt⟩
    · have z : (c == 1) = false := by
        change (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = true at take; simpa [flag] using take
      exact .output nxt (beq_eq_false_iff_ne.mp z)
    · have z : (c == 1) = true := by
        change (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = false at fall; simpa [flag] using fall
      exact .marker nxt (beq_iff_eq.mp z)
  | marker ip _ =>
    obtain ⟨su, nxt, _⟩ := fall_at F4011a0P10.step40392e (regs := []) (by decide) inv sel ip run
    intro v hv on; cases here_selected su hv
    exact (not_on (n := 0x40393a) (by decide +kernel) (congrArg BitVec.toNat nxt) on).elim
  | output ip _ =>
    obtain ⟨su, nxt, _⟩ := fall_at F4011a0P17.step405734 (regs := []) (by decide) inv sel ip run
    intro v hv on; cases here_selected su hv
    exact (not_on (n := 0x405736) (by decide +kernel) (congrArg BitVec.toNat nxt) on).elim

/-- The split loads the saved marker count, spills the session pointer and chooses exactly
the corresponding drain loop. -/
theorem markerSplit_at_of_readPipe (source : ReachedSource) (returns : CallReturns) (phase : KillPhase)
    (post : PostForkSilent) (waitSite : WaitSite) (markerPipe : ReadPipeAt false)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = 0x40392e ∨ s.RIP = 0x405734) :
    ∃ st mb c, KMon st mb h .m5 ∧ SplitWords s st c ∧ Word s 0x447fb0 (0x44e040 : BitVec 64) ∧
      c.toNat = mb.size ∧ mb.size ≤ 1 ∧ (s.RIP = 0x40392e ↔ c = 1) := by
  have bx : RowHolds Bx := fun i => Row.holds_regs_src Bx Bx_closed (by simp [Bx]) rfl (by simp [Bx]) i (source i)
  have r15 : RowHolds R15 := fun i => Row.holds_regs_src R15 R15_closed (by simp [R15]) rfl (by simp [R15]) i (source i)
  have start := @mem2_after source (mem2_holds source) (killW_at_of_readPipe source returns phase post waitSite markerPipe bx r15)
  have holds := Row.holds_regs_src Split Split_closed (by simp [Split]) rfl (by simp [Split]) inv (source inv)
  have on : ∃ p ∈ Split.live, onSpan h (ThreadContext.capture s) p := by
    rcases ip with a | b
    · exact ⟨.at 0x40392e, by simp [Split], by change 0x40392e ≤ s.RIP.toNat; rw [a]; decide,
        by change s.RIP.toNat ≤ 0x40392e; rw [a]; decide, List.nil_prefix⟩
    · exact ⟨.at 0x405734, by simp [Split], by change 0x405734 ≤ s.RIP.toNat; rw [b]; decide,
        by change s.RIP.toNat ≤ 0x405734; rw [b]; decide, List.nil_prefix⟩
  let J (hh : List Edge) (u : KernelState) (v : ThreadContext) :=
    (∃ p ∈ Split.live ++ Split.anchors, onSpan hh v p) → ReleasePC.reached v.RIP.toNat = true →
      ∃ st mb c b, KMon st mb hh .m5 ∧ SplitWords u st c ∧ c.toNat = mb.size ∧ mb.size ≤ 1 ∧
        SplitStage c v.RIP (fl v).ZF b ∧ SplitMem u b
  have walk : ∀ v, Here s v → J h s v := by
    refine since_hist (r := Split) rfl (J := fun hh s => ∀ v, Here s v → J hh s v) inv (holds _ (here_capture sel) on) ?_ ?_
    · rintro h0 t u i es wa wb ia active ⟨p, mem, lo, hi, _⟩ run ib v hv _ _
      cases (List.mem_singleton.mp mem : p = Span.at 0x403910)
      have pc : t.RIP = 0x403910 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
      obtain ⟨st, mb, c, mon, words, count, size, small⟩ := start ia active pc
      obtain ⟨su, nxt, _, same⟩ := plain_step F4011a0P10.step403910 W4011a0P10.write403910 (regs := [])
        (by decide) ia active pc run
      cases here_selected su hv
      exact ⟨st, mb, c, false, mon.peer (by simp [Edge.call]),
        (SplitWords.mk words.1 words.2 count).keep (fun a _ _ => same a),
        size, small, .cmp nxt.1, by simp [SplitMem]⟩
    · rintro pre ⟨t, d, u, ev⟩ wa wb ia ib stay prev
      have step := reached_edge ib.reached (⟨t, d, u, ev⟩ : Edge) (by simp)
      apply walk_edge (Φ := J) source ia ib _ _ _ prev
      · rintro i rfl active old v hv onU _
        have reach := own_gate_before (by decide +kernel) ia active step hv onU
        obtain ⟨st, mb, c, b, mon, words, size, small, stage, base⟩ := old (stay _ (here_capture active) reach) reach
        obtain ⟨b', stage', words', base'⟩ := split_own source bx ia active step ib stage words base v hv onU
        exact ⟨st, mb, c, b', mon.peer (by simp [Edge.call]), words', size, small, stage', base'⟩
      · intro v hs _ same quiet old _ reach
        obtain ⟨st, mb, c, b, mon, words, size, small, stage, base⟩ := old (stay _ (.inl hs) reach) reach
        exact ⟨st, mb, c, b, mon.peer quiet, words.keep (fun a lo hi => same a (by omega) (by omega)),
          size, small, stage, base.keep (fun k hk => same _ (by omega) (by omega))⟩
      · intro task entry found carries
        exact (free_of_stay source (by decide +kernel) ia stay task entry found carries).elim
  obtain ⟨p, mem, yes⟩ := on
  obtain ⟨st, mb, c, b, mon, words, size, small, stage, base⟩ := walk _ (here_capture sel)
    ⟨p, List.mem_append_left _ mem, yes⟩ (by change ReleasePC.reached s.RIP.toNat = true; rcases ip with a | a <;> rw [a] <;> decide +kernel)
  change SplitStage c s.RIP _ b at stage
  have path := stage.chosen ip
  exact ⟨st, mb, c, mon, words, base path.1, size, small, path.2⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
