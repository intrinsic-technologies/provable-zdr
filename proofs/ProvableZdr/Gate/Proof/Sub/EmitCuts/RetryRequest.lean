import ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryBranch
import ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryBuffers
import ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryPacket
import ProvableZdr.Gate.Contracts.Cleanup.RetryData
import ProvableZdr.Gate.Proof.ReceiveWeightsWord

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs Census Kept

private def initPc (nanos : Bool) : Nat := if nanos then 0x40092e else 0x400925
private def addr (nanos : Bool) : Nat := if nanos then 0x44dfc0 else 0x44dfb8
private def value (nanos : Bool) : BitVec 64 := if nanos then 0 else 1
private def sleepSpan : Span := ⟨0x400330,0x400349,[0x400951]⟩

private def wordRow (nanos : Bool) : Row where
  anchors := [.at (initPc nanos), .at 0x40096b]
  live := [⟨if nanos then 0x400937 else 0x40092e,0x400951,[]⟩, sleepSpan, .at 0x400970]
  bytes := [(addr nanos,addr nanos + 8)]

set_option maxRecDepth 100000 in
private theorem closed (ns : Bool) : (wordRow ns).closed = true := by
  cases ns <;> decide +kernel

private theorem calls (ns : Bool) : ∀ p ∈ (wordRow ns).live, CallMissesP (wordRow ns) p := by
  intro p member
  simp only [wordRow,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · cases ns <;> exact (PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)).toP
  · apply retry_calls_miss
    rintro a ⟨b,m,_,hi⟩
    cases List.mem_singleton.mp m
    cases ns <;> simp [addr] at hi <;> omega
  · exact (PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)).toP

/-- Contents of the stored word at the measured store's successor, before any other edge. -/
private theorem init_word {g t v i u es} (ns : Bool) (inv : Invariant installed g t v)
    (parts : Parts g t) (sel : Control.selected t) (pc : t.RIP.toNat = initPc ns)
    (step : Engine.step P t (.run i) = .next u es) :
    Control.selected u ∧ memLoad u.external (BitVec.ofNat 64 (addr ns)) 64 = value ns := by
  have sp := PhaseSrc.rsp_in parts.frames.2.1 sel
  have atPc : Pid1Stack.rspIn (initPc ns) = (0x44dfb0,0x44dfb0) := by cases ns <;> decide +kernel
  rw [pc,atPc] at sp
  have fixed : t.regValue .rsp = 0x44dfb0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm sp.2 sp.1)
  cases ns with
  | false =>
    have ip : t.RIP = 0x400925 := BitVec.eq_of_toNat_eq pc
    refine ⟨PhaseSrc.selected_after F4005f0.row400925 inv sel step ip,?_⟩
    have w := (PhaseSrc.effectAt F4005f0.row400925 inv sel step ip).writes
    change memLoad u.external (t.regValue .rsp + 8) 64 = 1 at w
    rw [fixed] at w
    exact w
  | true =>
    have ip : t.RIP = 0x40092e := BitVec.eq_of_toNat_eq pc
    refine ⟨PhaseSrc.selected_after F4005f0.row40092e inv sel step ip,?_⟩
    have w := (PhaseSrc.effectAt F4005f0.row40092e inv sel step ip).writes
    change memLoad u.external (t.regValue .rsp + 16) 64 = 0 at w
    rw [fixed] at w
    exact w

private theorem word_byte {h s w ctx} (ns : Bool) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (on : onSpan h ctx sleepSpan) (j : Fin 8) :
    Control.gateByte s (addr ns + j.val) = some (storedByte (value ns) j.val) := by
  obtain ⟨g,e,_,rest,i,cut,old,dec,sel,anchor,_,kept,_⟩ :=
    Row.holds_srcP (wordRow ns) (closed ns) (by simp [wordRow]) (calls ns) (by simp [wordRow])
      inv src _ here ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,on⟩
  rw [kept _ ⟨_,List.mem_cons_self,Nat.le_add_right _ _,Nat.add_lt_add_left j.isLt _⟩]
  obtain ⟨_,p,member,lo,hi,_⟩ | ⟨p,member,_⟩ := anchor
  · simp only [wordRow,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · obtain ⟨onA,word⟩ := init_word ns old (parts_of_src (src_prefix src cut)) sel (Nat.le_antisymm hi lo)
        (PhaseSrc.anchor_step inv cut dec)
      obtain ⟨_,after⟩ := PhaseSrc.after_inv inv cut
      have fit : (BitVec.ofNat 64 (addr ns)).toNat = addr ns := by cases ns <;> decide
      have minAddr : 0x408000 ≤ addr ns := by cases ns <;> decide
      have maxAddr : addr ns + 8 ≤ 0x554728 := by cases ns <;> decide
      simpa only [fit] using Receive.weights_bss_word_byte after.endpoint.refined.machine onA
        (BitVec.ofNat 64 (addr ns)) (value ns) word j.val j.isLt (by rw [fit]; omega) (by rw [fit]; omega)
    · have pc : e.before.RIP.toNat = 0x40096b := Nat.le_antisymm hi lo
      exact (no_remainder_copy old (src_prefix src cut) sel (by omega) (by omega)).elim
  · simp [wordRow] at member

/-- At every saved cleanup sleep, the request still contains one second and zero nanoseconds. -/
theorem sleep_request_at {h s w task entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (pc : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400349) (chain : [0x400951] <+: callSites h) :
    timespec s 0x44dfb8 = some 1000000000 := by
  let ctx := Pid1Prov.savedIssueContext entry
  have here : Here s ctx := .inr ⟨_,_,found,carries,rfl⟩
  have on : onSpan h ctx sleepSpan :=
    ⟨(by change 0x400330 ≤ ctx.RIP.toNat; change ctx.RIP.toNat = _ at pc; omega),
      (by change ctx.RIP.toNat ≤ 0x400349; change ctx.RIP.toNat = _ at pc; omega),chain⟩
  apply Cleanup.retry_request_time
  intro k
  by_cases sec : k.val < 8
  · have v := word_byte false inv src here on ⟨k.val,sec⟩
    apply v.trans
    exact congrArg some ((by decide +kernel : ∀ k : Fin 16, k.val < 8 →
      storedByte (value false) k.val = ((1 : UInt8) :: List.replicate 15 0)[k.val]'k.isLt) k sec)
  · have idx : k.val - 8 < 8 := by omega
    have v := word_byte true inv src here on ⟨k.val-8,idx⟩
    have same : addr true + (k.val-8) = 0x44dfb8 + k.val := by change 0x44dfc0 + _ = _; omega
    rw [same] at v
    apply v.trans
    exact congrArg some ((by decide +kernel : ∀ k : Fin 16, ¬ k.val < 8 →
      storedByte (value true) (k.val-8) = ((1 : UInt8) :: List.replicate 15 0)[k.val]'k.isLt) k sec)

theorem timerRequest : TimerRequest := by
  intro h s w task entry inv src site found carries nr
  obtain ⟨pc,stack⟩ := cleanup_sleep_position inv src site found carries nr
  exact sleep_request_at inv src found carries pc stack

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
