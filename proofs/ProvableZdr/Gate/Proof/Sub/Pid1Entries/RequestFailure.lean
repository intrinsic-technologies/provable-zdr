import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestOpenOutcome
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestEndCompare
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestReturn

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Census Sub.Kept

set_option maxRecDepth 100000

private theorem endMismatch {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403106) (ch : chain <+: callSites h)
    (taken : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true) : Failed h := by
  have on : ∃ p ∈ endCheck.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4030e0,0x403106,chain⟩, by decide, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, ch⟩
  have holds := Row.holds endCheck endCheck_closed (by simp [endCheck]) (fun p mem =>
    Phase.calls_quiet (List.all_eq_true.mp (show endCheck.live.all Phase.noSys = true by decide +kernel) _ mem)
      (List.all_eq_true.mp (show endCheck.live.all Phase.noCrypto = true by decide +kernel) _ mem)) (by simp [endCheck]) inv
  rcases afterOpen (r := endCheck) rfl rfl (by decide +kernel) inv sel holds on with fail | ⟨t,regs,bytes,_,ptr,marker⟩
  · exact fail
  obtain ⟨tag,compare⟩ := endFlags inv sel pc
  rw [regs .r13 (by decide)] at tag
  have plain := marker tag
  have endBytes := Receive.bytesAt_of_gateByte_eq plain (by decide) (fun k hk =>
    bytes (0x4510c8+k) ⟨_,List.mem_singleton_self _, by omega, by change k < 3 at hk; omega⟩)
  have z := compare ((regs .r14 (by decide)).trans ptr) endBytes
  change (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = true at taken
  rw [z] at taken
  contradiction

/-- At the REQ/END switch the two permitted indices select the same handler. -/
private theorem switchDestination {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4011c0) (ch : chain <+: callSites h) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011c7 := by
  obtain ⟨tail, eq⟩ := ch
  have idx : s.regValue .rax = 1 ∨ s.regValue .rax = 5 := by
    cases cs : callStack h with
    | nil => simp [callSites, cs] at eq
    | cons g rest =>
      cases rest with
      | nil => simp [callSites, cs] at eq
      | cons f rest =>
        simp only [callSites, cs, List.map_cons, List.cons_append, List.nil_append,
          List.cons.injEq] at eq
        obtain ⟨pg,pf,_⟩ := eq
        obtain ⟨b,rfl⟩ := State.stack_three inv (fnTop_of_parts inv (parts_of_inv inv) (past_of_inv inv)) cs pf.symm
        have rinv := Sub.Pid1OpenSites.Launch.ReqArm.rinv_of_inv walkPremises.coverage (fun inv => parts_of_inv inv) inv
        rcases rinv.phase g f b cs pg.symm pf.symm _ (here_capture sel) (by change ReleasePC.reached s.RIP.toNat = true; rw [pc]; decide) with tag | other
        · simp only [Sub.Pid1OpenSites.Launch.ReqArm.PTag,Sub.Pid1OpenSites.Launch.ReqArm.capture_get,
            Sub.Pid1OpenSites.Launch.ReqArm.capture_rip,pc] at tag
          rcases tag with ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨_,val⟩
          all_goals first | exact val | exact absurd bad (by decide)
        · change s.RIP.toNat ∈ _ at other
          rw [pc] at other
          exact absurd other (by decide)
  obtain ⟨row,_,flow⟩ := SpecialRows.step4011c0 inv sel pc run
  have small : (GateJumpTable.phase.index s).toNat < GateJumpTable.phase.count := by
    change (s.regValue .rax).toNat < 6
    rcases idx with e | e <;> rw [e] <;> decide
  have dest := (flow.2 small).1
  change u.RIP = rodataTarget (0x78 + 8*(s.regValue .rax).toNat) at dest
  refine ⟨selected_of_runRow row sel, ?_⟩
  rcases idx with e | e <;> rw [dest,e] <;> decide +kernel

/-- Every predecessor of the shared negative exit under the record caller. -/
theorem failureExit : FailureExit := by
  intro h s w inv sel pc caller
  have on : ∃ p ∈ exits.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_,List.mem_singleton_self _, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, caller⟩
  obtain ⟨pre,e,_,tail,i,split,src,dec,active,anch,_,_,stay,_⟩ :=
    Row.holds_regs exits exits_closed (by simp [exits]) rfl
      (State.dead_never walkPremises.coverage (fun inv => parts_of_inv inv)) inv _ (here_capture sel) on
  rcases anch with ⟨_,p,mem,pos⟩ | ⟨_,bad,_⟩
  · suffices rejected : Failed pre by
      obtain ⟨nx,sent⟩ := rejected
      refine ⟨nx, ?_⟩
      rw [split]
      exact Sub.SealSite.quiet_stretch _ sent (since_quiet (r := exits) (by decide +kernel) (split ▸ inv) dec stay)
    simp only [exits,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨selU,dest⟩ := switchDestination src active (BitVec.eq_of_toNat_eq (rip_of_on pos).1) pos.2.2
        (Phase.anchor_step inv split dec)
      obtain ⟨_,p,mp,seen⟩ := after_anchor_on inv (here_capture sel) on split stay selU (by rw [dest]; decide)
      exact (not_on_of_all (pc := 0x4011c7) (L := exits.live ++ exits.anchors) (by decide)
        (congrArg BitVec.toNat dest) ⟨p,mp,seen⟩).elim
    · have ip : e.before.RIP = 0x4011ed := BitVec.eq_of_toNat_eq (rip_of_on pos).1
      obtain ⟨run,dest⟩ := jump_taken inv (here_capture sel) on split stay F4011a0P00.step4011ed src active ip dec (by decide) (by decide)
      obtain ⟨_,_,_,dir⟩ := Sub.MTruncate.jcc32_exec (p := 0x4011ed) (cc := 5) (d := 0x45ea)
        (T := 0x4057dd) (F := 0x4011f3) src.endpoint.refined.machine active ip (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide) (by decide) run
      apply counterFailure src active ip pos.2.2
      cases fl : condHolds 5 (StatusFlags.ofRFLAGS e.before.RFLAGS) with
      | false => rw [fl,dest] at dir; exact absurd dir (by decide)
      | true => rfl
    · have ip : e.before.RIP = 0x401223 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
      obtain ⟨run,dest⟩ := jump_taken inv (here_capture sel) on split stay F4011a0P00.step401223 src active ip dec (by decide) (by decide)
      obtain ⟨_,_,_,dir⟩ := Sub.MTruncate.jcc32_exec (p := 0x401223) (cc := 2) (d := 0x45b4)
        (T := 0x4057dd) (F := 0x401229) src.endpoint.refined.machine active ip (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide) (by decide) run
      rw [enoughCiphertext src active ip pos.2.2,dest] at dir
      exact absurd dir (by decide)
    · exact wipeFailure src active (BitVec.eq_of_toNat_eq (rip_of_on pos).1) pos.2.2
    · have ip : e.before.RIP = 0x403106 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
      obtain ⟨run,dest⟩ := jump_taken inv (here_capture sel) on split stay F4011a0P07.step403106 src active ip dec (by decide) (by decide)
      obtain ⟨_,_,_,dir⟩ := Sub.MTruncate.jcc32_exec (p := 0x403106) (cc := 5) (d := 0x26d1)
        (T := 0x4057dd) (F := 0x40310c) src.endpoint.refined.machine active ip (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide) (by decide) run
      apply endMismatch src active ip pos.2.2
      cases fl : condHolds 5 (StatusFlags.ofRFLAGS e.before.RFLAGS) with
      | false => rw [fl,dest] at dir; exact absurd dir (by decide)
      | true => rfl
  · simp [exits] at bad

end ProvableZdr.Gate.Proof.Pid1Entries.Request

namespace ProvableZdr.Gate.Proof.Pid1Entries

theorem requestFailSending_holds : RequestFailSending :=
  Request.requestFailSending_of_exit Request.failureExit

end ProvableZdr.Gate.Proof.Pid1Entries
