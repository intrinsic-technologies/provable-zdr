import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentCloses

/-! # The status and output reader words at PID 1's selected loads -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.Lift
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites

private def Readers (h : List Edge) (s : KernelState) : Prop :=
  StoredEnd h s 0x451088 4 0 ∧ StoredEnd h s 0x451090 6 0

private def NextWriter (h : List Edge) (s : KernelState) : Prop := Readers h s ∧ WordAt s 0x451094 7
private def BothWriters (h : List Edge) (s : KernelState) : Prop := NextWriter h s ∧ WordAt s 0x45108c 5

private def fromFork : Row where
  anchors := [Span.at 0x40020f]
  live := [⟨0x400214,0x400216,[]⟩,⟨0x4037aa,0x4037c3,[]⟩]

private def toReads : Row where
  anchors := [Span.at 0x40382f]
  live := [⟨0x403837,0x403910,[]⟩,⟨0x400330,0x40034b,[0x403849]⟩,⟨0x400280,0x400297,[0x403860]⟩,
    ⟨0x400260,0x400272,[0x403895]⟩,⟨0x4000c0,0x4000d0,[0x4038d7]⟩,⟨0x4066d0,0x406714,[0x40390a]⟩]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem fromClosed : fromFork.closed = true := by kept_closed fromFork
private theorem readsClosed : toReads.closed = true := by kept_closed toReads

private theorem after_fork (bss : BssFdStepSrc) : ParentClose.AtLoad .input BothWriters := by
  intro h s w inv src on pc
  change s.RIP.toNat = 0x4037c3 at pc
  have live : ∃ p ∈ fromFork.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4037aa,0x4037c3,[]⟩,by decide,⟨by change 0x4037aa ≤ s.RIP.toNat; omega,Nat.le_of_eq pc,List.nil_prefix⟩⟩
  obtain ⟨g,e,_,_,prev,past,_,selected,step,⟨p,mem,lo,hi,_⟩,_,ledger,words⟩ :=
    wordRow_anchor bss fromClosed (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x40020f := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x40020f := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  have child := forkMaterial_in_wrapper bss (forkMaterialAtClose_of_agreement (fun i facts => Sub.Pid1Table.ledgerAgrees_of_history i facts.prefixMachine) bss (fun i facts on pc => (ends_at_input_close_load_of_agreement (fun i facts => Sub.Pid1Table.ledgerAgrees_of_history i facts.prefixMachine) bss i facts on pc).1))
    prev past (here_capture selected) (by change 0x400200 ≤ e.before.RIP.toNat; rw [ip]; decide)
    (by change e.before.RIP.toNat ≤ 0x400214; rw [ip]; decide)
  have parent := parentEnds_in_fork_wrapper_of_history bss prev past (here_capture selected)
    (by change 0x400200 ≤ e.before.RIP.toNat; rw [ip]; decide)
    (by change e.before.RIP.toNat ≤ 0x400214; rw [ip]; decide)
  have bytes a tag := (words a tag).trans (bss prev past step (fun _ _ _ => ip ▸ (by decide))
    (fun _ _ eq => by cases eq) a tag)
  have c := child.transport ledger bytes
  have r := parent.transport ledger bytes
  exact ⟨⟨⟨⟨r.output,r.marker⟩,r.writer.word⟩,c.output⟩,c.input⟩

private theorem end_survives (c : ParentClose) {addr fd : Nat} (range : 0x451080 ≤ addr ∧ addr+4 ≤ 0x451098)
    (apart : addr+4 ≤ c.addr ∨ c.addr+4 ≤ addr) (slot : fd ≠ c.fd) :
    c.Survives (fun h s => StoredEnd h s addr fd 0) := by
  intro g h t s end_ words table
  obtain ⟨f,id,held,target,mode⟩ := end_.slot
  obtain ⟨f',held',mode',kt⟩ := (table fd slot).2 f held
  exact ⟨words range apart end_.word,f',id,held',(kt.eq ⟨by rw [target]; nofun, by rw [target]; nofun,
    by rw [target]; nofun⟩).trans target,mode'.trans mode⟩

private theorem readers_survive (c : ParentClose) : c.Survives Readers := by
  intro g h t s «ends» words table
  exact ⟨end_survives c (by decide) (by cases c <;> decide) (by cases c <;> decide) «ends».1 words table,
    end_survives c (by decide) (by cases c <;> decide) (by cases c <;> decide) «ends».2 words table⟩

/-- The three successive closes remove descriptors 2, 5, and 7. The two parent
readers and their descriptor words survive each possible return branch. -/
private theorem after_closes (bss : BssFdStepSrc)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = 0x40382f) : Readers h s := by
  have one : ParentClose.input.Survives BothWriters := by
    intro g h t s old words table
    exact ⟨⟨readers_survive .input old.1.1 words table,words (by decide) (by decide) old.1.2⟩,
      words (by decide) (by decide) old.2⟩
  have two : ParentClose.output.Survives NextWriter := by
    intro g h t s old words table
    exact ⟨readers_survive .output old.1 words table,words (by decide) (by decide) old.2⟩
  have atTwo : ParentClose.AtLoad .output NextWriter :=
    fun before past sel ip => ParentClose.at_next_of_history bss one (after_fork bss) before past sel ip
  have atThree : ParentClose.AtLoad .status Readers :=
    fun before past sel ip => ParentClose.at_next_of_history bss two atTwo before past sel ip
  exact ParentClose.at_next_of_history bss (readers_survive .status) atThree inv src on pc

private theorem readers_at_load (bss : BssFdStepSrc)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (site : s.RIP = 0x4038b9 ∨ s.RIP = 0x403910) : Readers h s := by
  have live : ∃ p ∈ toReads.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x403837,0x403910,[]⟩,by decide,⟨by change 0x403837 ≤ s.RIP.toNat; rcases site with e | e <;> rw [e] <;> decide,
      by change s.RIP.toNat ≤ 0x403910; rcases site with e | e <;> rw [e] <;> decide,List.nil_prefix⟩⟩
  obtain ⟨g,e,_,_,prev,past,_,selected,step,⟨p,mem,lo,hi,_⟩,_,ledger,words⟩ :=
    wordRow_anchor bss readsClosed (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x40382f := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x40382f := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  have «ends» := after_closes bss prev past selected (congrArg BitVec.toNat ip)
  have bytes a tag := (words a tag).trans (bss prev past step (fun _ _ _ => ip ▸ (by decide))
    (fun _ _ eq => by cases eq) a tag)
  exact ⟨«ends».1.transport (by decide) ledger bytes,«ends».2.transport (by decide) ledger bytes⟩

theorem markerReader_at_load_of_history (bss : BssFdStepSrc)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x4038b9) :
    ∃ f id, descriptorFile? s pid1 (memLoad s.external 0x451090 32).toNat = some f ∧ f.target = .pipe id := by
  have reader := (readers_at_load bss inv src on (.inl pc)).2.reader (by decide)
  obtain ⟨f,id,lookup,target,_⟩ := readerWord_lookup inv src.prefixMachine on
    (addr := 0x451090) (by decide) reader
  exact ⟨f,id,lookup,target⟩

theorem outputReader_at_load_of_history (bss : BssFdStepSrc)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x403910) :
    ∃ f id, descriptorFile? s pid1 (memLoad s.external 0x451088 32).toNat = some f ∧ f.target = .pipe id := by
  have reader := (readers_at_load bss inv src on (.inr pc)).1.reader (by decide)
  obtain ⟨f,id,lookup,target,_⟩ := readerWord_lookup inv src.prefixMachine on
    (addr := 0x451088) (by decide) reader
  exact ⟨f,id,lookup,target⟩

theorem markerReader_at_load (frame : Pid1FdsFrame) (bss : BssFdStepSrc)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x4038b9) :
    ∃ f id, descriptorFile? s pid1 (memLoad s.external 0x451090 32).toNat = some f ∧ f.target = .pipe id :=
  markerReader_at_load_of_history bss inv src on pc

theorem outputReader_at_load (frame : Pid1FdsFrame) (bss : BssFdStepSrc)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x403910) :
    ∃ f id, descriptorFile? s pid1 (memLoad s.external 0x451088 32).toNat = some f ∧ f.target = .pipe id :=
  outputReader_at_load_of_history bss inv src on pc

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
