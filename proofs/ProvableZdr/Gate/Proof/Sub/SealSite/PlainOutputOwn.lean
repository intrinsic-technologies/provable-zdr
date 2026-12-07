import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputState

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86Proofs.Lift
open CallSetup Census WriteCensus Sub.Kept Launch Pid1Entries.Phase

private theorem OutputResponse.intr {old n h s} (rep : OutputResponse old n h s) (eq : n = eintr) : OutputLive h s old := by
  subst n; cases rep with
  | retry _ live => exact live
  | grow pos _ _ => exact (show ¬0 < eintr.toInt by decide) pos |>.elim
  | eof z _ => exact (show eintr ≠ 0 by decide) z |>.elim
  | error _ no => exact (no rfl).elim

private theorem OutputResponse.positive {old n h s} (rep : OutputResponse old n h s) (pos : 0 < n.toInt) :
    (old < 0x3618 → old+n.toNat ≤ 0x3618) ∧ OutputLive h s (old+n.toNat) := by
  cases rep with
  | retry intr _ => rw [intr] at pos; exact (show ¬0 < eintr.toInt by decide) pos |>.elim
  | grow _ room live => exact ⟨room,live⟩
  | eof zero _ => rw [zero] at pos; contradiction
  | error neg _ => omega

private theorem OutputResponse.zero {old n h s} (rep : OutputResponse old n h s) (eq : n = 0) : OutputSealed h s old := by
  subst n; cases rep with
  | retry intr _ => exact (show (0 : BitVec 64) ≠ eintr by decide) intr |>.elim
  | grow pos _ _ => contradiction
  | eof _ sealed => exact sealed
  | error neg _ => contradiction

private abbrev OnDrain (h : List Edge) (v : ThreadContext) := ∃ p ∈ PathB.live ++ PathB.anchors, onSpan h v p

/-- Each measured instruction preserves the combined machine and monitor state of Path B. -/
theorem drainState_own (source : ReachedSource) {h s w i u es w'}
    (inv : Invariant installed h s w) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (next : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w')
    (onRow : OnDrain h (ThreadContext.capture s)) (state : DrainState h s (ThreadContext.capture s)) :
    ∀ v, Here u v → OnDrain (h ++ [⟨s,.run i,u,es⟩]) v → DrainState (h ++ [⟨s,.run i,u,es⟩]) u v := by
  let e : Edge := ⟨s,.run i,u,es⟩
  have quiet : ∀ c, e.call = some c → c.tid ≠ pid1 := by simp [e,Edge.call]
  have machine : Receive.ReachedMachineInv := fun i => (source i).machine
  have keepLive {n} (live : OutputLive h s n) (same : OutputFrame s u) := live.peer machine inv run quiet same
  have keepWord {n} (word : OverflowWord s n) (same : ∀ a, 0x447a98 ≤ a → Control.gateByte u a = Control.gateByte s a) :=
    word.frame (fun a lo _ => same a lo)
  intro v hv onU
  cases state with
  | init ip si live =>
    obtain ⟨su,nxt,regs⟩ := fall_at F4011a0P17.step405736 (regs := [.rsi]) (by decide) inv sel ip run
    cases here_selected su hv
    have eff := (F4011a0P17.row405736.step inv.endpoint.refined.machine sel ip run).1
    have store : memLoad u.external (s.regValue .rsp+0xc8) 64 = 0 := eff.writes
    rw [phaseRsp_eq inv.endpoint.refined.machine sel ip (.inl (by decide))] at store
    have written := Word.stored next.endpoint.refined.machine su store (by decide) (by decide)
    have frame := const_frame W4011a0P17.write405736 (by decide) inv sel ip run
    exact .setup (size := 0) (.beginSetup nxt ((regs .rsi (by simp)).trans si))
      (keepLive live (fun a lo _ => frame _ (.inr (by change 0x447a98+8 ≤ a; omega)))) ⟨0,written,by decide⟩
  | setup st l w =>
    obtain ⟨su,same,st' | ⟨pc,regs⟩⟩ := outputSetup_step source inv sel run (Nat.min_le_right ..) st
    · cases here_selected su hv
      exact .setup st' (keepLive l (fun a _ _ => same a)) (keepWord w (fun a _ => same a))
    · cases here_selected su hv
      exact .issue ⟨regs,.fd pc⟩ (keepLive l (fun a _ _ => same a)) (keepWord w (fun a _ => same a))
  | issue st l w =>
    obtain ⟨same,atV⟩ := outputIssue_step inv sel run st
    exact .issue (atV _ hv) (keepLive l (fun a lo _ => same a (by omega))) (keepWord w same)
  | result st reply w =>
    have chain : s.RIP = 0x4000d0 → [0x405781] <+: callSites h := fun ip =>
      chain_of_on (by decide +kernel) (congrArg BitVec.toNat ip) onRow
    obtain ⟨su,same,nxt⟩ := outputResult_step source inv sel run chain st
    cases here_selected su hv
    have rep := reply.peer machine inv run quiet (fun a _ _ => same a)
    have word := keepWord w (fun a _ => same a)
    cases nxt with
    | testing x => exact .result x rep word
    | retry intr issue => exact .issue issue (rep.intr intr) word
    | grow pos control =>
      obtain ⟨room,live⟩ := rep.positive pos
      exact .grow control live pos room word
    | eof z pc si => exact .done pc si (rep.zero z) word
    | fatal pc => exact (not_on (n := 0x4057d3) (by decide +kernel) (congrArg BitVec.toNat pc) onU).elim
  | grow st l pos room w =>
    have posNat {n : BitVec 64} (p : 0 < n.toInt) : 0 < n.toNat := by
      apply Nat.pos_of_ne_zero; intro z; have eq : n = 0 := BitVec.toNat_inj.mp z; rw [eq] at p; contradiction
    obtain ⟨su,same,⟨word,control⟩ | ⟨word,back⟩⟩ := outputGrow_step inv sel run next (posNat pos) room w st
    · cases here_selected su hv
      exact .grow control (keepLive l (fun a lo _ => same a lo)) pos room word
    · cases here_selected su hv
      exact .back back (keepLive l (fun a lo _ => same a lo)) word
  | back st l w =>
    cases st with
    | fill ip si =>
      obtain ⟨ext,gpr,flags,_,_,rip⟩ := jmp32_exact_step 0xffffff6f inv.endpoint.refined.machine sel ip
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
      obtain ⟨su,regs,_⟩ := jump_view sel ext gpr flags
      cases here_selected su hv
      have same := none_frame W4011a0P18.write4057ce inv sel ip run
      exact .setup (.beginSetup rip ((regs .rsi).trans si)) (keepLive l (fun a _ _ => same a)) (keepWord w (fun a _ => same a))
    | discard ip regs =>
      obtain ⟨ext,gpr,flags,_,_,rip⟩ := jmp8_exact_step 0xad inv.endpoint.refined.machine sel ip
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
      obtain ⟨su,gprs,_⟩ := jump_view sel ext gpr flags
      cases here_selected su hv
      have same := none_frame W4011a0P18.write4057c9 inv sel ip run
      exact .issue ⟨regs.keep (fun r _ => gprs r),.fd rip⟩ (keepLive l (fun a _ _ => same a)) (keepWord w (fun a _ => same a))
  | done ip _ _ _ =>
    obtain ⟨su,nxt,_⟩ := fall_at F4011a0P19.step405cee (regs := []) (by decide) inv sel ip run
    cases here_selected su hv
    exact (not_on (n := 0x405cf0) (by decide +kernel) (congrArg BitVec.toNat nxt) onU).elim

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
