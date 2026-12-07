import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots

/-! # PID 1's descriptor ledger at the first record header and on record reentry -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude
open CallSetup Census Sub.Kept Sub.Pid1OpenSites PipeSlots

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-- Only the return from the second connect enters the initialization block. -/
private def sessionInit : Row where
  anchors := [Span.at 0x400552 [0x400ac9]]
  live := [⟨0x400555, 0x40055b, [0x400ac9]⟩, ⟨0x400ace, 0x400b56, []⟩]

private theorem sessionInit_closed : sessionInit.closed = true := by kept_closed sessionInit

/-- On entry to the record loop, slot zero still contains the NSM device and all
slots above one are free. This part survives either outcome of a socket call. -/
theorem sessionInit_block_slots_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (lo : 0x400ace ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x400b56) :
    NsmSock (pid1FdLedger h) := by
  have live : ∃ p ∈ sessionInit.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400ace, 0x400b56, []⟩, by decide, lo, hi, List.nil_prefix⟩
  obtain ⟨g,t,v,before,held,on,ip,_,eq⟩ :=
    ledger_at_anchor
      (pc := 0x400552) (chain := [0x400ac9]) sessionInit_closed (by decide +kernel) rfl rfl rfl rfl rfl inv src (here_capture sel) live
  have sock := boot_claim_of_agreement agree before held .e1 (ctx := ThreadContext.capture t) (here_capture on)
      ⟨⟨0x400520,0x400552,[]⟩, by decide +kernel, by change 0x400520 ≤ t.RIP.toNat; omega,
        Nat.le_of_eq ip,List.nil_prefix⟩
  change Sock (t.regValue .rbx) (pid1FdLedger g) at sock
  rw [eq]
  rcases sock with ⟨_,_,nsm,free⟩ | ⟨_,both⟩
  · exact ⟨nsm,fun n ne _ => free n ne⟩
  · exact both

theorem sessionInit_block_slots (frame : Pid1FdsFrame) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (lo : 0x400ace ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x400b56) :
    NsmSock (pid1FdLedger h) :=
  sessionInit_block_slots_of_agreement (agreesAt frame) inv src sel lo hi

theorem sessionInit_slots_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP.toNat = 0x400b56) :
    NsmSock (pid1FdLedger h) :=
  sessionInit_block_slots_of_agreement agree inv src sel (by omega) (Nat.le_of_eq pc)

private theorem room_of_session {L s ch} (agrees : Agrees L s) (old : NsmSock L)
    (session : SessionFd.live ch installed s) : Room 2 L := by
  obtain ⟨⟨g,slot,nsm⟩,free⟩ := old
  obtain ⟨desc,f,opened,sock,_⟩ := session
  simp only [descriptorId,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at desc
  obtain ⟨t,row,table,tabled,entry,number,id⟩ := desc
  have file : descriptorFile? s pid1 ch.fd = some f := by
    simp only [descriptorFile?,row,tabled,Option.bind_eq_bind,Option.bind_some,number,id,opened]
  obtain ⟨l,occupied⟩ := agrees.ledger_of_held row tabled file
  have ne : ch.fd ≠ 0 := by
    intro z
    rw [z] at file
    obtain ⟨actual,found,_,tg⟩ := agrees.held 0 g slot
    have same := Option.some.inj (file.symm.trans found)
    subst actual
    have target := (tg.eq ⟨by rw [nsm]; nofun,by rw [nsm]; nofun,by rw [nsm]; nofun⟩).trans nsm
    change (match f.target with | .socket id => some id | _ => none) = some _ at sock
    rw [target] at sock
    cases sock
  have one : ch.fd = 1 := by
    by_cases e : ch.fd = 1
    · exact e
    · rw [free _ ne e] at occupied
      cases occupied
  exact ⟨Option.isSome_of_eq_some slot,one ▸ Option.isSome_of_eq_some occupied,
    fun n low => free n (by omega) (by omega)⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
