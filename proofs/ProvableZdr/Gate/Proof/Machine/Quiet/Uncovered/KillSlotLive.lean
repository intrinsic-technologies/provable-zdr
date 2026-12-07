import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillSlotFrame
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillSlotBoot
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillLifetime
import ProvableZdr.Gate.Proof.Machine.Quiet.RestBeforeWait
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P0
import ProvableZdr.Gate.Contracts.Cleanup.TerminalScrub
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources Sub.MTruncate Sub.ChildReadEnds

theorem ForkResultAt.live {h s w word numbers} (r : ForkResultAt h word numbers)
    (inv : Invariant installed h s w) (noFork : 57 ∉ numbers) (noWait : 61 ∉ numbers) :
    Live h ⟨word.toInt.toNat⟩ := by
  refine ⟨r.tracked noFork noWait,?_⟩
  rintro ⟨k,e,c,n,found,call,who,nr,res,neg,_⟩
  exact (Int.not_lt.mpr (r.no_failed_wait inv noWait e (List.mem_of_getElem? found) c n call who nr res)) neg

private theorem live_step {h s w d u es tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : Live h tid) (noWait : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 61) :
    Live (h ++ [⟨s,d,u,es⟩]) tid := by
  let e : Edge := ⟨s,d,u,es⟩
  have quiet : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 57 ∧ c.nr ≠ 61 := by
    intro c call who
    obtain ⟨ctx,here,row⟩ := saved_pc (e := e) src.machine call who
    obtain ⟨p,mem,lo,hi,_⟩ := region_before_failed_wait inv src old ctx here
    have checked : ∀ p ∈ forkWaitSpans, ∀ r ∈ Coverage.syscallRows, p.lo ≤ r.1 → r.1 ≤ p.hi → r.2 ≠ 57 := by decide
    exact ⟨checked _ mem _ row lo hi,noWait c call who⟩
  refine ⟨by rw [outstandingChild_snoc,childAfter_quiet quiet]; exact old.1,?_⟩
  rintro ⟨k,y,c,n,atY,call,who,nr,res,neg,arg⟩
  by_cases early : k < h.length
  · rw [List.getElem?_append_left early] at atY
    exact old.2 ⟨k,y,c,n,atY,call,who,nr,res,neg,arg⟩
  have bound := (List.getElem?_eq_some_iff.mp atY).1
  simp only [List.length_append,List.length_singleton] at bound
  obtain rfl : k = h.length := by omega
  have eq : e = y := Option.some.inj ((show (h ++ [e])[h.length]? = some e by simp).symm.trans atY)
  exact noWait c (show e.call = some c by rw [eq]; exact call) who nr

private theorem scrub_zero {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x4000a7) (step : Engine.step P s (.run i) = .next u es) (zero : SlotZero s) : SlotZero u := by
  intro j lt
  let addr := 0x451098 + j
  have keep := (WriteCensus.SpecialRows.w4000a7 inv on pc step).1 addr
  by_cases may : (WriteCensus.WriteKind.rep 1).MayWrite s addr
  · obtain ⟨n, v, _, dst, run, _, _, _, _, _, _, _, filled⟩ := Cleanup.terminal_scrub_iteration inv on pc i
    obtain ⟨rfl,-⟩ := Step.Result.next.inj (run.symm.trans step)
    obtain ⟨_,k,limit,atByte⟩ := may
    obtain rfl : k = 0 := by omega
    have r : (s.regValue .rdi).toNat = addr := by simpa using atByte.symm
    rw [show rdi.read s = s.regValue .rdi from rfl,r] at dst
    have b := filled n (by omega)
    rw [← dst] at b
    exact Contracts.Wire.gateByte_of_bytesAt b ⟨0,Nat.one_pos⟩
  · exact (keep may).trans (zero j lt)

/-- A nonzero byte of the saved child PID belongs to the interval from a positive fork
to its first wait. Each wait already has a cleared slot, including a failed wait. -/
theorem zero_or_live_of_wait (waitClears : ∀ {g v} {x : Edge} {c : Call},
    Invariant installed g x.before v → SourceFacts g x.before →
    Engine.step P x.before x.decision = .next x.after x.events →
    x.call = some c → c.tid = pid1 → c.nr = 61 → SlotZero x.after) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SlotZero s ∨ ∃ tid, Live h tid := by
  suffices ∀ {g z}, Reached installed g z → ∀ {v}, Invariant installed g z v → SourceFacts g z →
      SlotZero z ∨ ∃ tid, Live g tid from this inv.reached inv src
  intro g z reach
  induction reach with
  | boot _ loaded => intro _ _ _; exact .inl (boot_slot_zero loaded)
  | @snoc pre state d u es _ step ih =>
    intro v after facts
    let e : Edge := ⟨state,d,u,es⟩
    obtain ⟨_,prior⟩ := inv_at after (pre := pre) (x := e) (tail := []) rfl
    have src0 := SourceFacts.last (e := e) facts
    by_cases waited : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 61
    · obtain ⟨c,call,pid,nr⟩ := waited
      exact .inl (waitClears prior src0 step call pid nr)
    have noWait c (call : e.call = some c) (who : c.tid = pid1) : c.nr ≠ 61 :=
      fun number => waited ⟨c,call,who,number⟩
    rcases ih prior src0 with zero | ⟨tid,live⟩
    · by_cases writer : ∃ i, d = .run i ∧ Control.selected state ∧ state.RIP ∈ childSlotWriterPCs
      · obtain ⟨i,rfl,on,ip⟩ := writer
        by_cases clear : state.RIP ∈ clearPCs
        · exact .inl (clear_slot prior src0 after.endpoint.refined.machine on clear step)
        simp only [childSlotWriterPCs,List.mem_cons,List.not_mem_nil,or_false] at ip
        simp only [clearPCs,List.mem_cons,List.not_mem_nil,or_false] at clear
        rcases ip with scrub | clr | clr | clr | active | store | clr | clr
        · exact .inl (scrub_zero prior on scrub step zero)
        · exact (clear (.inl clr)).elim
        · exact (clear (.inr (.inl clr))).elim
        · exact (clear (.inr (.inr (.inl clr)))).elim
        · left
          intro j lt
          have keep := (WriteCensus.W400980P0.write400b56 prior on active step).1 (0x451098+j)
          apply Eq.trans (keep _) (zero j lt)
          rintro ⟨k,hk,eq⟩
          obtain rfl : k = 0 := by omega
          change 0x451098+j = 0x44e001 at eq
          omega
        · have r := arm_origin prior src0 on (by rw [store]; decide) (by rw [store]; decide)
          exact .inr ⟨_,live_step prior src0 (r.live prior (by decide) (by decide)) noWait⟩
        · exact (clear (.inr (.inr (.inr (.inl clr))))).elim
        · exact (clear (.inr (.inr (.inr (.inr clr))))).elim
      · exact .inl fun j lt => (slot_frame prior src0 step (fun i run on ip => writer ⟨i,run,on,ip⟩) j lt).trans (zero j lt)
    · exact .inr ⟨tid,live_step prior src0 live noWait⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
