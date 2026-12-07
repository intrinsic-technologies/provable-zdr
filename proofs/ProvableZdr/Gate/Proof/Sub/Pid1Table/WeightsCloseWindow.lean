import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Boot
import ProvableZdr.Gate.Proof.Files.CloseHistory
import ProvableZdr.Gate.Proof.Files.WeightsResultHistory

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude
open Sub.Pid1OpenSites Sub.Pid1FdSources

def ClosedSlot (n : Nat) (e : Edge) : Prop :=
  ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 3 ∧
    (c.args.arg1.setWidth 32).toNat = n ∧ c.result = some 0

private theorem missing_of_same {L L' : Pid1FdSources.Ledger} {S : Nat → Prop} {n}
    (same : Same S L L') (old : (L n).isSome = true) (gone : L' n = none) : S n := by
  apply Classical.byContradiction
  intro apart
  obtain ⟨f, hit⟩ := Option.isSome_iff_exists.mp old
  obtain ⟨_, next, _⟩ := (same n apart).2 f hit
  rw [gone] at next
  contradiction

private theorem cannot_lose_allocation {L L' : Pid1FdSources.Ledger} {p v n}
    (alloc : Allocated p v L L') (old : (L n).isSome = true) (gone : L' n = none) : False := by
  rcases alloc with ⟨_, _, same⟩ | ⟨fd, _, _, empty, _, _, _, same⟩
  · exact missing_of_same same old gone
  · obtain rfl := missing_of_same same old gone
    simp [empty] at old

private theorem lost_on_close {L L' : Pid1FdSources.Ledger} {nr raw v n}
    (eff : Pid1FdSources.Effect nr raw v L L') (num : nr ∈ [2,3,41,293])
    (old : (L n).isSome = true) (gone : L' n = none) :
    nr = 3 ∧ (raw.arg1.setWidth 32).toNat = n ∧ v = 0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at num
  rcases num with rfl | rfl | rfl | rfl
  · exact (cannot_lose_allocation (eff.opened rfl) old gone).elim
  · rcases eff.closed rfl with ⟨_,_,same⟩ | ⟨value,_,same⟩
    · exact (missing_of_same same old gone).elim
    · exact ⟨rfl, (missing_of_same same old gone).symm, value⟩
  · exact (cannot_lose_allocation (eff.socketed rfl) old gone).elim
  · rcases eff.piped rfl with ⟨_,same⟩ | ⟨_,rd,wr,_,_,_,_,r,_,w,_,_,_,_,_,_,_,same⟩
    · exact (missing_of_same same old gone).elim
    · rcases missing_of_same same old gone with rfl | rfl <;> simp_all

private theorem closed_of_lost_of_agreement (agree : SourceAgreement) {h s w d u es n}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (old : (pid1FdLedger h n).isSome = true)
    (gone : pid1FdLedger (h ++ [⟨s,d,u,es⟩]) n = none) : ClosedSlot n ⟨s,d,u,es⟩ := by
  cases hit : fdReply ⟨s,d,u,es⟩ with
  | none =>
    rw [pid1FdLedger_snoc_other hit] at gone
    simp [gone] at old
  | some pair =>
    obtain ⟨⟨ans,rfl⟩,_⟩ := fdReply_facts inv src.machine step hit
    obtain ⟨ref,_,_,_,_,_,_,_,eff⟩ := fdReply_effect inv src.machine step hit (agree inv src)
    simp only [fdReply] at hit
    split at hit <;> try contradiction
    obtain ⟨call,pending,listed⟩ := Option.bind_eq_some_iff.mp hit
    split at listed <;> try contradiction
    have eq := Task.Phase.syscall.inj ((Cleanup.phase_of_pending ref).symm.trans (Cleanup.phase_of_pending call))
    obtain ⟨num, fd, _⟩ := lost_on_close eff (by rw [eq]; assumption) old gone
    rw [eq] at num fd
    obtain ⟨c, seen, pid, nr, args⟩ : ∃ c, (Edge.mk s (.reply ans) u es).call = some c ∧
        c.tid = pid1 ∧ c.nr = 3 ∧ c.args = Engine.syscallArguments call.entry.context := by
      simp [Edge.call,call.selected,pending,num]
    obtain ⟨r',dispatch,finish⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
    rw [nr,args] at dispatch
    have number := BitVec.eq_of_toNat_eq (y := (3 : BitVec 64)) num
    obtain ⟨r,v,ran,out,closed⟩ := ledger_close inv src.machine step pending number (agree inv src)
    have zero : v = 0 := by
      rcases closed with ⟨_,empty,_⟩ | ⟨z,_⟩
      · rw [fd] at empty
        simp [empty] at old
      · exact z
    obtain rfl := Except.ok.inj (dispatch.symm.trans ran)
    have tasks := (Files.close_dispatch_tables src.machine.sockets ran).2.1
    have result := Files.quiet_reply_result seen pid out
      (fun _ got => inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?,tasks] using got)) finish
    exact ⟨c,seen,pid,nr,args ▸ fd,by simpa [zero] using result⟩

theorem held_without_close_of_agreement (agree : SourceAgreement) {base tail : List Edge} {s w n}
    (inv : Invariant installed (base ++ tail) s w) (src : SourceFacts (base ++ tail) s)
    (initial : (pid1FdLedger base n).isSome = true) (window : ∀ x ∈ tail, ¬ ClosedSlot n x) :
    (pid1FdLedger (base ++ tail) n).isSome = true := by
  induction tail generalizing base with
  | nil => simpa using initial
  | cons x tail ih =>
    obtain ⟨_,prior⟩ := inv_at inv (pre := base) (x := x) (tail := tail) rfl
    have earlier := src_at src (pre := base) (x := x) (tail := tail) rfl
    have step := step_at inv (pre := base) (x := x) (tail := tail) rfl
    have next : (pid1FdLedger (base ++ [x]) n).isSome = true := by
      cases slot : pid1FdLedger (base ++ [x]) n with
      | some _ => rfl
      | none => exact (window x List.mem_cons_self (closed_of_lost_of_agreement agree prior earlier step initial slot)).elim
    have cut : base ++ x :: tail = (base ++ [x]) ++ tail := by simp
    rw [cut] at inv src ⊢
    exact ih inv src next (fun y mem => window y (List.mem_cons_of_mem _ mem))

end ProvableZdr.Gate.Proof.Sub.Pid1Table
