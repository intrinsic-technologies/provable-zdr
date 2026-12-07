import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputCloseRun
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputForkBranch
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupModelWord
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.TerminalWipe

/-! # A live input reader in slot 2 confines PID 1 to preparation or its first close -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept Sub.Pid1OpenSites

private abbrev InputLive (h : List Edge) (s : KernelState) : Prop :=
  (InputPath.State h s ∧ WordAt s 0x451080 2) ∨ InputClose.State s

private theorem exit_start (bss : BssFdStepSrc) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (active : Activated h) (noWipe : s.RIP ≠ 0x4000a7)
    (edge : (s.RIP.toNat,u.RIP.toNat) ∈ InputPath.exits) :
    u.RIP.toNat ∈ [0x40045f,0x400648,0x4039ce,0x4037c3] := by
  have exits : ∀ t ∈ InputPath.exits, t.2 ∈ [0x40045f,0x400648,0x4039ce,0x4037c3] ∨
      t = (0x4037b3,0x404444) ∨ t = (0x40060e,0x4008c9) ∨ t.1 = 0x4000a7 := by decide +kernel
  rcases exits _ edge with entry | fork | early | wipe
  · exact entry
  · have dest := InputPath.fork_je_parent inv src on (BitVec.eq_of_toNat_eq (Prod.mk.inj fork).1) step
    exact absurd ((congrArg BitVec.toNat dest).symm.trans (Prod.mk.inj fork).2) (by decide)
  · have dest := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupModelWord
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.active_fall) bss inv src on
      (BitVec.eq_of_toNat_eq (Prod.mk.inj early).1) step active
    exact absurd ((congrArg BitVec.toNat dest.2).symm.trans (Prod.mk.inj early).2) (by decide)
  · exact (noWipe (BitVec.eq_of_toNat_eq wipe)).elim

theorem input_two_confined_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (noWipe : ¬ Sub.MTruncate.Wiped h)
    (live : ¬ ModelOpen.NoPipeAt (pid1FdLedger h) 2) :
    InputPath.State h s ∨ InputClose.State s := by
  obtain ⟨pre,e,tail,cut,first,unclosed⟩ := input_two_origin_of_agreement agree bss inv src live
  have startFacts := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src cut
  obtain ⟨_,after,afterSrc⟩ := startFacts
  obtain ⟨_,prior⟩ := inv_at inv cut
  obtain ⟨a,_,decision,_⟩ := show InputTwoStart pre e from first
  have init : InputPath.State (pre ++ [e]) e.after ∧ Activated pre ∧ WordAt e.after 0x451080 2 := by
    obtain ⟨t,d,u,es⟩ := e
    change d = .reply a at decision
    subst d
    exact InputPath.start prior (src_at src cut) after afterSrc.machine (step_at inv cut) first
  suffices all : InputLive h s from all.imp And.left id
  apply after_anchor (C := InputLive) inv cut (.inl ⟨init.1,init.2.2⟩)
  intro p x rest split old
  have atX : h = (pre ++ e :: p) ++ x :: rest := by rw [cut,split]; simp
  obtain ⟨_,ix⟩ := inv_at inv atX
  have sx := src_at src atX
  obtain ⟨_,iu,su⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src atX
  have ran := step_at inv atX
  have exclude := unclosed x (by simp [split])
  have ownWipe (i) (d : x.decision = .run i) (sel : Control.selected x.before) (ip : x.before.RIP = 0x4000a7) : False :=
    noWipe ⟨x,by simp [atX],⟨i,d⟩,sel,ip⟩
  obtain ⟨t,d,u,es⟩ := x
  rcases old with ⟨path,word⟩ | close
  · have saved := InputPath.keep_input bss ix sx path ran iu.endpoint.refined.machine ownWipe word
    rcases InputPath.step ix sx path ran with inside | ⟨⟨i,dec⟩,on,onU,cross⟩
    · exact .inl ⟨inside,saved⟩
    · change d = .run i at dec
      subst d
      obtain ⟨y,member,act⟩ := init.2.1
      have active : Activated (pre ++ e :: p) := ⟨y,List.mem_append_left _ member,act⟩
      exact .inr (InputClose.start iu su onU saved (exit_start bss ix sx on ran active (ownWipe i rfl on) cross))
  · right
    by_cases own : ∃ i, d = .run i ∧ Control.selected t
    · obtain ⟨i,rfl,on⟩ := own
      exact InputClose.run bss ix sx on close ran
    · exact InputClose.idle bss ix sx close ran (fun i dec sel => own ⟨i,dec,sel⟩) exclude

/-- Neither truncate caller, the REP entry, nor either overflow scan's completed
exit can be reached with a pipe in descriptor 2. -/
theorem no_input_two_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (target : s.RIP.toNat ∈ [0x4008c9,0x400900,0x400eb5,0x4057dd,0x4004f6]) :
    ModelOpen.NoPipeAt (pid1FdLedger h) 2 := by
  let «ends» : List Nat := [0x4008c9,0x400900,0x400eb5,0x4057dd,0x4004f6]
  change s.RIP.toNat ∈ «ends» at target
  apply Classical.byContradiction
  intro live
  have clean := before_wipe inv src on ((show ∀ n ∈ «ends», n ∉ 0x4000a7 :: ReleasePC.pauseLoop by decide +kernel) _ target)
  rcases input_two_confined_of_agreement agree bss inv src clean live with path | close
  · obtain ⟨p,mem,span⟩ := path _ (here_capture on)
    have off : ends.all (fun n => InputPath.spans.all (fun p => !p.has n)) = true := by decide +kernel
    have bad := List.all_eq_true.mp (List.all_eq_true.mp off _ target) _ mem
    have pos := has_of_on span
    change p.has s.RIP.toNat = true at pos
    simp [pos] at bad
  · obtain ⟨p,ip,_⟩ := close _ (here_capture on)
    have off : ∀ p : InputClose.Point, p.pc.toNat ∉ «ends» := by intro p; cases p <;> decide
    exact off p (ip ▸ target)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
