import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeRegionWords
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeClosing
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanExit

/-! # Lifetime of one live pipe word inside a descriptor scan -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept PipeSlots PipeLifetime

def region : ControlRegion :=
  ⟨[⟨0x40045f,0x4004f4,[]⟩,⟨0x400648,0x4006df,[]⟩,⟨0x4039ce,0x403a5f,[]⟩,
    ⟨0x400220,0x400234,[0x4004c7]⟩,⟨0x400220,0x400234,[0x4006a7]⟩,
    ⟨0x400220,0x400234,[0x403a28]⟩],Program.exits⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem region_checked : region.Checked := by constructor <;> decide +kernel

theorem start {h s} (on : Control.selected s) (entry : s.RIP.toNat ∈ Program.entries) :
    region.State h s := by
  intro ctx here
  obtain rfl := here_selected on here
  have cert : Program.entries.all (fun n => Sub.Kept.covers region.spans n []) = true := by decide
  exact covers_sound (List.all_eq_true.mp cert _ entry) List.nil_prefix

theorem word_live {s which writer fd} (small : fd ≤ 7)
    (word : WordAt s (wordAddr which writer) fd) (cleared : Cleared s 6) : False := by
  have index := wordAddr_index which writer
  have bounded : wordIndex which writer < 6 := by cases which <;> cases writer <;> decide
  have sentinel := cleared _ bounded 0 (by decide)
  have first := word 0 (by simp [Extra.leBytes])
  rw [index] at first
  have eq := Option.some.inj (sentinel.symm.trans first)
  have possibilities : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ fd = 3 ∨ fd = 4 ∨ fd = 5 ∨ fd = 6 ∨ fd = 7 := by omega
  rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

theorem keep_or_close (bss : BssFdStepSrc) {h s w d u es g which writer fd}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (path : region.State h s)
    (step : Engine.step P s d = .next u es) (after : Control.MachineControl g u)
    (small : fd ≤ 7) (word : WordAt s (wordAddr which writer) fd) :
    (region.State (h ++ [⟨s,d,u,es⟩]) u ∧ WordAt u (wordAddr which writer) fd) ∨
      (∃ i, d = .run i ∧ Control.selected s ∧ PipeClosing.State fd s) := by
  have inside : region.State (h ++ [⟨s,d,u,es⟩]) u := by
    rcases ControlRegion.step region_checked inv src path step with stays | ⟨⟨i,dec⟩,on,onU,cross⟩
    · exact stays
    · change d = .run i at dec
      subst d
      exact (word_live small word (Program.cleared_on_exit bss inv src on step cross).1).elim
  have k := wordAddr_index which writer
  have bounded : wordIndex which writer < 6 := by cases which <;> cases writer <;> decide
  by_cases own : ∃ i, d = .run i ∧ Control.selected s ∧ s.RIP ∈ bssFdWriterPCs
  · obtain ⟨i,rfl,on,wr⟩ := own
    let loops := [WordClose.requestLoop,.stopLoop,.overflowLoop]
    have writers : region.spans.all (fun p => bssFdWriterPCs.all (fun a =>
        !p.has a.toNat || loops.any (fun c => a.toNat == c.reset))) = true := by decide +kernel
    obtain ⟨p,m,span⟩ := path _ (here_capture on)
    have cert := List.all_eq_true.mp (List.all_eq_true.mp writers _ m) _ wr
    have yes : p.has s.RIP.toNat = true := has_of_on span
    simp only [yes,Bool.not_true,Bool.false_or,List.any_eq_true,beq_iff_eq] at cert
    obtain ⟨c,mem,pc⟩ := cert
    by_cases same : (c.address s).toNat = wordAddr which writer
    · have known : c ∈ PipeClosing.closes := by
        have cover : loops.all (fun c => PipeClosing.closes.contains c) = true := by decide
        exact List.contains_iff_mem.mp (List.all_eq_true.mp cover _ mem)
      exact .inr ⟨i,rfl,on,PipeClosing.at_reset bss c inv src on pc known small (same ▸ word)⟩
    · have keep := (c.reset_bytes inv src on pc step after).2.1
      refine .inl ⟨inside,?_⟩
      rw [k] at word same ⊢
      exact fun j hj => (keep _ bounded same j hj).trans (word j hj)
  · left
    refine ⟨inside,?_⟩
    have bytes := bss inv src step (fun i dec on wr => own ⟨i,dec,on,wr⟩) (by
      intro a call dec found nr
      obtain ⟨p,m,span⟩ := path _ (here_pending call)
      have pos := has_of_on span
      have issue := (PipeSlots.pending_caller inv src call nr).1
      rw [issue] at pos
      have off : region.spans.all (fun p => !p.has 0x400115) = true := by decide
      have no := List.all_eq_true.mp off _ m
      simp [pos] at no)
    exact fun j hj => (bytes _ (fd_pipes (a := wordAddr which writer) (by omega) (by omega) j hj)).trans (word j hj)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan
