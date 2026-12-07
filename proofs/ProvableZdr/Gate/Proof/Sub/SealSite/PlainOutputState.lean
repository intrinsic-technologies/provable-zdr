import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputData
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainDrainWords
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRecordChild

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86Proofs.Lift
open CallSetup Census WriteCensus Sub.Kept Launch Pid1OpenSites.Launch Pid1Entries.Phase

/-- The output drain's machine and monitor observations at the same instruction. -/
inductive DrainState (h : List Edge) (s : KernelState) (v : ThreadContext) : Prop where
  | init (ip : v.RIP = 0x405736) (si : v.get .rsi = 0) (live : OutputLive h s 0)
  | setup {size} (stage : OutputSetup (min size 0x3618) v.RIP v.get (fl v).CF) (live : OutputLive h s size) (word : OverflowWord s size)
  | issue {size} (stage : OutputIssue (min size 0x3618) v) (live : OutputLive h s size) (word : OverflowWord s size)
  | result {old n} (stage : OutputResult old n v) (reply : OutputResponse old n h s) (word : OverflowWord s old)
  | grow {old n} (stage : GrowControl old n v) (live : OutputLive h s (old+n.toNat))
      (positive : 0 < n.toInt) (room : old < 0x3618 → old+n.toNat ≤ 0x3618) (word : OverflowWord s old)
  | back {size} (stage : GrowBack (min size 0x3618) v) (live : OutputLive h s size) (word : OverflowWord s size)
  | done {size} (ip : v.RIP = 0x405cee) (si : v.get .rsi = BitVec.ofNat 64 (min size 0x3618))
      (sealed : OutputSealed h s size) (word : OverflowWord s size)

theorem DrainState.peer (machine : Receive.ReachedMachineInv) {h s w d u es v}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (quiet : ∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1)
    (same : ∀ a, 0x447a98 ≤ a → a < 0x554712 → Control.gateByte u a = Control.gateByte s a)
    (state : DrainState h s v) : DrainState (h ++ [⟨s,d,u,es⟩]) u v := by
  have frame : OutputFrame s u := fun a lo hi => same a (by omega) hi
  have slot := fun {size} (w : OverflowWord s size) => w.frame (fun a lo hi => same a lo (by omega))
  cases state with
  | init ip si l => exact .init ip si (l.peer machine inv step quiet frame)
  | setup st l w => exact .setup st (l.peer machine inv step quiet frame) (slot w)
  | issue st l w => exact .issue st (l.peer machine inv step quiet frame) (slot w)
  | result st rep w => exact .result st (rep.peer machine inv step quiet frame) (slot w)
  | grow st l pos room w => exact .grow st (l.peer machine inv step quiet frame) pos room (slot w)
  | back st l w => exact .back st (l.peer machine inv step quiet frame) (slot w)
  | done ip si sealed w => exact .done ip si (sealed.peer quiet frame) (slot w)

/-- The stack-status observation is synchronized with the wait value at entry to the output drain. -/
theorem drainState_start_of_readPipe (source : ReachedSource) (returns : CallReturns) (phase : KillPhase)
    (post : PostForkSilent) (waitSite : WaitSite) (markerPipe : ReadPipeAt false)
    (zero : Zeroed) (prep : RowHolds Prep) {h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = 0x405734)
    (run : Engine.step P s (.run i) = .next u es) : ∀ v, Here u v → DrainState (h ++ [⟨s,.run i,u,es⟩]) u v := by
  obtain ⟨st,mb,c,mon,words,_,size,limit,which⟩ := markerSplit_at_of_readPipe source returns phase post waitSite markerPipe inv sel (.inr ip)
  have no : c ≠ 1 := fun z => absurd (ip.symm.trans (which.mpr z)) (by decide)
  have sz : mb.size = 0 := by
    have neq : c.toNat ≠ 1 := fun z => no (BitVec.eq_of_toNat_eq z)
    omega
  have empty : mb = .empty := by apply ByteArray.ext; exact Array.eq_empty_of_size_eq_zero sz
  obtain ⟨keys,j,r,t,q,coll,waited,marked,out⟩ := mon
  have initial := rec_on source zero prep (recA_holds source) inv sel ⟨Span.at 0x405734,by simp [RecA],
    Nat.le_of_eq (congrArg BitVec.toNat ip).symm,Nat.le_of_eq (congrArg BitVec.toNat ip),List.nil_prefix⟩
  obtain ⟨eff,su,_,same⟩ := reg_step F4011a0P17.row405734 (d := .rsi) (fun _ => rfl)
    W4011a0P17.write405734 inv sel ip run
  have si : u.regValue .rsi = 0 := by
    have wr : u.regValue .rsi = (((s.regValue .rsi).setWidth 32 ^^^ (s.regValue .rsi).setWidth 32).setWidth 64) := eff.writes
    simp [wr]
  intro v here; cases here_selected su here
  refine .init eff.rip si ⟨keys,j,r,t,q,st,coll.peer (by simp [Edge.call]),waited,empty ▸ marked,by rw [out]; rfl,
    words.status.of_bytes (fun k _ => same _),?_⟩
  intro id ix; rw [out]
  exact OutputPayload.start (fun k hk => (same _).trans (initial k hk))

theorem DrainState.at_issue {h s v} (state : DrainState h s v) (ip : v.RIP = 0x4000ce) :
    ∃ size, OutputIssue (min size 0x3618) v ∧ OutputLive h s size ∧ OverflowWord s size := by
  cases state with
  | issue st l w => exact ⟨_,st,l,w⟩
  | init p _ _ | done p _ _ _ => simp_all
  | setup st _ _ => cases st <;> simp_all
  | result st _ _ => cases st.tests <;> simp_all
  | grow st _ _ _ _ => cases st <;> simp_all
  | back st _ _ => cases st <;> simp_all

theorem DrainState.at_eof {h s v} (state : DrainState h s v) (ip : v.RIP = 0x405cee) :
    ∃ size, v.get .rsi = BitVec.ofNat 64 (min size 0x3618) ∧ OutputSealed h s size ∧ OverflowWord s size := by
  cases state with
  | done _ si sealed w => exact ⟨_,si,sealed,w⟩
  | init p _ _ => simp_all
  | issue st _ _ => cases st.args <;> simp_all
  | setup st _ _ => cases st <;> simp_all
  | result st _ _ => cases st.tests <;> simp_all
  | grow st _ _ _ _ => cases st <;> simp_all
  | back st _ _ => cases st <;> simp_all

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
