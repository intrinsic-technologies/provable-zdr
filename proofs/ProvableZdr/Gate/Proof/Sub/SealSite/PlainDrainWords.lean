import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRecordOperands
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainMarkerSplit
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census Census.Prov WriteCensus
open Pid1Prov Sub.Kept Pid1Entries.Phase Pid1OpenSites.Launch

/-- The local words shared by both drain loops. The stack read buffer starts
at the end of the count slot and ends at the start of the saved session pointer. -/
private def drainBytes := [(0x447ac4,0x447ac8),(0x447b98,0x447ba0),(0x447ba8,0x447bb0),(0x447fb0,0x447fb8)]
private def wordRow (r : Row) : Row := {r with bytes := drainBytes}

private theorem extent_at_saved {h s w en task p} (srcs : ReachedSource)
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some task) (saved : Saved task.phase en)
    (pMem : p ∈ PathA.live ++ PathB.live) (on : onSpan h (savedIssueContext en) p) :
    (Engine.syscallNumber en.context).toNat = 0 ∧
      OutputExtent (Engine.syscallArguments en.context).arg2 (Engine.syscallArguments en.context).arg3 := by
  have src := srcs inv
  have carries : Coverage.Carries task.phase en := saved.elim Or.inl (fun b => .inr (.inl b))
  have row := saved_row src.machine found carries
  have table : ∀ p ∈ PathA.live ++ PathB.live, ∀ pair ∈ Coverage.syscallRows, p.has pair.1 = true →
      pair = (0x4000ce,0) ∧ (p.chain = [0x403954] ∨ p.chain = [0x405781]) := by decide +kernel
  have inside : p.has (savedIssueContext en).RIP.toNat = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true on.1,decide_eq_true on.2.1⟩
  obtain ⟨pair,choice⟩ := table _ pMem _ row inside
  obtain ⟨site,nr⟩ := Prod.mk.inj pair
  refine ⟨nr,?_⟩
  obtain ⟨pre,t,v,ia,sel,pc,stack,args⟩ := savedIssueForRow inv src ⟨_,found,saved⟩
  have ip : t.RIP = 0x4000ce := pc.trans (BitVec.eq_of_toNat_eq site)
  have facts := srcs ia
  obtain ⟨f,head,_,ptr,len⟩ := readArguments_at_issue ia facts.extra.transfers facts.prefixMachine sel ip
  have chain : p.chain <+: callSites pre := stack ▸ on.2.2
  rw [args]
  rcases choice with discard | output
  · have atDiscard := (privconst% ProvableZdr.Gate.Proof.Sub.SealSite.PlainRecordOperands
        ProvableZdr.Gate.Proof.Sub.SealSite.Plain.top_at) head (discard ▸ chain)
    have address := (scratchReadOperands ia facts sel ip (.inr (discard ▸ chain))).1
    exact .inl ⟨address, by rw [len,atDiscard]; rfl⟩
  · have atOut := (privconst% ProvableZdr.Gate.Proof.Sub.SealSite.PlainRecordOperands
        ProvableZdr.Gate.Proof.Sub.SealSite.Plain.top_at) head (output ▸ chain)
    obtain ⟨_,_,prior,before,active⟩ := atTopCaller ia facts head
    have bounds := outputReadExtent_of_spill Pid1Prov.outputSpill prior before
      (Control.activeContext active.1 active.2) atOut
    rw [ptr,len,atOut]
    exact bounds

private theorem word_calls {r : Row} (srcs : ReachedSource) (allLive : ∀ p ∈ r.live, p ∈ PathA.live ++ PathB.live)
    (safe : r.live.all noCrypto = true) : ∀ p ∈ (wordRow r).live, CallMisses (wordRow r) p := by
  intro p member
  have bound {h s w t en} (inv : Invariant installed h s w) (found : s.external.task? pid1 = some t)
      (saved : Saved t.phase en) (on : onSpan h (savedIssueContext en) p) :
      Extra.CallWriteBounds (wordRow r).Q s en := by
    obtain ⟨nr,extent⟩ := extent_at_saved srcs inv found saved (allLive _ member) on
    unfold Extra.CallWriteBounds AvoidRel.SyscallWriteDisjoint
    rw [nr]
    rcases extent with ⟨ptr,len⟩ | ⟨lo,hi⟩
    · rw [ptr,len]
      refine ⟨by decide,?_⟩
      intro i small ⟨range,mem,a,b⟩
      change i < 1024 at small
      change range.1 ≤ 0x447bb0+i at a
      change 0x447bb0+i < range.2 at b
      simp only [wordRow,drainBytes,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> dsimp at a b <;> omega
    · have := Nat.min_le_left (Engine.syscallArguments en.context).arg3.toNat Syscalls.Files.maxRwCount
      refine ⟨by omega,?_⟩
      intro i small ⟨range,mem,a,b⟩
      simp only [wordRow,drainBytes,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> dsimp only at b <;> omega
  refine ⟨?_,?_,fun _ _ c pos => (crypto_off (List.all_eq_true.mp safe p member) c pos).elim⟩
  · intro h s w inv parts call pos
    obtain ⟨_,found,ph⟩ := pendingSyscall_lookup call
    exact bound inv found (.inl ph) pos
  · intro h s w inv parts task en wait found ph pos
    exact parts.stop.pid1_blocked_write_disjoint found ph (bound inv found (.inr ⟨_,ph⟩) pos)

private theorem markerWords_holds (srcs : ReachedSource) : RowHolds (wordRow PathA) := fun inv =>
  Row.holds_src _ (by decide +kernel) (by simp [wordRow,PathA])
    (word_calls srcs (fun _ hp => List.mem_append_left _ hp) (by decide +kernel)) (by simp [wordRow,PathA]) inv (srcs inv)

private theorem outputWords_holds (srcs : ReachedSource) : RowHolds (wordRow PathB) := fun inv =>
  Row.holds_src _ (by decide +kernel) (by simp [wordRow,PathB])
    (word_calls srcs (fun _ hp => List.mem_append_right _ hp) (by decide +kernel)) (by simp [wordRow,PathB]) inv (srcs inv)

private theorem words_on_drain {r : Row} {pc : Nat} (anchors : r.anchors = [.at pc])
    (noReturns : r.returns = []) (holds : RowHolds (wordRow r)) {h s w v} (inv : Invariant installed h s w) (here : Here s v)
    (on : ∃ p ∈ r.live, onSpan h v p) {c : BitVec 64}
    (start : ∀ {h t w i u es}, Invariant installed h t w → Control.selected t → t.RIP.toNat = pc →
      Engine.step P t (.run i) = .next u es →
      ∃ st, SplitWords u st c ∧ Word u 0x447fb0 (0x44e040 : BitVec 64)) :
    ∃ st, SplitWords s st c ∧ Word s 0x447fb0 (0x44e040 : BitVec 64) := by
  obtain ⟨_,t,u,_,_,_,_,_,_,ia,sel,ip,run,_,_,bytes⟩ :=
    since_at (r := wordRow r) anchors noReturns inv (holds inv _ here on)
  obtain ⟨st,words,base⟩ := start ia sel ip run
  have saved {a n} {val : BitVec n} (word : Word u a val) (mem : (a,a+n/8) ∈ drainBytes) : Word s a val :=
    word.of_bytes fun k hk => bytes _ ⟨(a,a+n/8),mem,by change a ≤ a+k; omega,by change a+k < a+n/8; omega⟩
  exact ⟨st,⟨saved words.pointer (by decide),saved words.status (by decide),saved words.count (by decide)⟩,
    saved base (by decide)⟩

/-- The marker drain carries the one-byte marker count, status, and both pointers to its exit. -/
theorem markerDrainWords_of_readPipe (source : ReachedSource) (returns : CallReturns) (phase : KillPhase)
    (post : PostForkSilent) (waitSite : WaitSite) (markerPipe : ReadPipeAt false)
    {h s w v} (inv : Invariant installed h s w) (here : Here s v) (on : ∃ p ∈ PathA.live, onSpan h v p) :
    ∃ st, SplitWords s st 1 ∧ Word s 0x447fb0 (0x44e040 : BitVec 64) := by
  apply words_on_drain (r := PathA) rfl rfl (markerWords_holds source) inv here on
  intro h t w i u es ia sel pc run
  have ip : t.RIP = 0x40392e := BitVec.toNat_inj.mp pc
  obtain ⟨st,mb,c,_,words,base,_,_,which⟩ := markerSplit_at_of_readPipe source returns phase post waitSite markerPipe ia sel (.inl ip)
  cases which.mp ip
  have keep := const_frame W4011a0P10.write40392e (by decide) ia sel ip run
  exact ⟨st,words.keep (fun a lo _ => keep a (.inr (by change 0x447a98+8 ≤ a; omega))),
    base.of_bytes (fun k hk => keep _ (.inr (by change 0x447a98+8 ≤ 0x447fb0+k; omega)))⟩

/-- The output drain carries the zero marker count, status, and both pointers to its exit. -/
theorem outputDrainWords_of_readPipe (source : ReachedSource) (returns : CallReturns) (phase : KillPhase)
    (post : PostForkSilent) (waitSite : WaitSite) (markerPipe : ReadPipeAt false)
    {h s w v} (inv : Invariant installed h s w) (here : Here s v) (on : ∃ p ∈ PathB.live, onSpan h v p) :
    ∃ st, SplitWords s st 0 ∧ Word s 0x447fb0 (0x44e040 : BitVec 64) := by
  apply words_on_drain (r := PathB) rfl rfl (outputWords_holds source) inv here on
  intro h t w i u es ia sel pc run
  have ip : t.RIP = 0x405734 := BitVec.toNat_inj.mp pc
  obtain ⟨st,mb,c,_,words,base,size,limit,which⟩ := markerSplit_at_of_readPipe source returns phase post waitSite markerPipe ia sel (.inr ip)
  have no : c ≠ 1 := fun one => absurd (ip.symm.trans (which.mpr one)) (by decide)
  have z : c = 0 := BitVec.toNat_inj.mp (show c.toNat = 0 by
    have neq : c.toNat ≠ 1 := fun one => no (BitVec.eq_of_toNat_eq one)
    omega)
  cases z
  have keep (a : Nat) := (W4011a0P17.write405734 ia sel ip run).1 a (fun h => h)
  exact ⟨st,words.keep (fun a _ _ => keep a),base.of_bytes (fun k _ => keep _)⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
