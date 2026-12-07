import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputRegionStep
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputLifetime
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanReset
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadWords

/-! # The first descriptor word from allocation to the parent or cleanup scan -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputPath
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept PipeSlots

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem start {h s w a u es w'} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after : Invariant installed (h ++ [⟨s,.reply a,u,es⟩]) u w') (facts : MachineInv u)
    (run : Engine.step P s (.reply a) = .next u es) (first : InputTwoStart h ⟨s,.reply a,u,es⟩) :
    State (h ++ [⟨s,.reply a,u,es⟩]) u ∧ Activated h ∧ WordAt u 0x451080 2 := by
  obtain ⟨_,call,_,pending,nr,buf,chain,_,_,word⟩ := first
  obtain ⟨pc,which,_,prep,_⟩ := pending_allocation inv src call nr
  obtain ⟨solo,rip,_,_,_,_,keep,_⟩ := Launch.pipe2_reply_step inv src.machine after facts which.fildes_cases prep run
  have selected := Launch.selected_of_solo_prep solo
  have same : callSites (h ++ [⟨s,.reply a,u,es⟩]) = callSites h := by
    apply callSites_of
    rw [callStack_snoc,keep]; rfl
  refine ⟨?_,activated_on_arm inv src (here_pending call) ?_,word⟩
  · intro ctx shown
    obtain rfl := here_selected selected shown
    exact ⟨Span.at 0x400117 [0x402c16],by decide,
      by change 0x400117 ≤ u.RIP.toNat; rw [rip]; decide,
      by change u.RIP.toNat ≤ 0x400117; rw [rip]; decide,same ▸ chain⟩
  · exact ⟨⟨0x4000e0,0x400117,[]⟩,by decide +kernel,
      by change 0x4000e0 ≤ (Pid1Prov.savedIssueContext call.entry).RIP.toNat; omega,
      by change (Pid1Prov.savedIssueContext call.entry).RIP.toNat ≤ 0x400117; omega,List.nil_prefix⟩

private theorem writers : spans.all (fun p => bssFdWriterPCs.all (fun a =>
    !(p.has a.toNat) || [0x4000a7,0x4033f6].contains a.toNat)) = true := by decide +kernel

private theorem allocations : spans.all (fun p => !p.has 0x400115 ||
    [[0x402c2e],[0x402c3f]].contains p.chain) = true := by decide +kernel

/-- The preparation path only allocates into the output and marker pairs.
Its close before the clock clears the adjacent writer, preserving the reader. -/
theorem keep_input (bss : BssFdStepSrc) {h s w d u es g} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (path : State h s) (run : Engine.step P s d = .next u es)
    (after : Control.MachineControl g u)
    (unwiped : ∀ i, d = .run i → Control.selected s → s.RIP ≠ 0x4000a7)
    (word : WordAt s 0x451080 2) : WordAt u 0x451080 2 := by
  have addr := fd_pipes (a := 0x451080) (by decide) (by decide)
  by_cases own : ∃ i, d = .run i ∧ Control.selected s ∧ s.RIP ∈ bssFdWriterPCs
  · obtain ⟨i,rfl,on,writer⟩ := own
    obtain ⟨p,mem,span⟩ := path _ (here_capture on)
    have checks := List.all_eq_true.mp (List.all_eq_true.mp writers _ mem) _ writer
    have has := has_of_on span
    change p.has s.RIP.toNat = true at has
    simp only [has,Bool.not_true,Bool.false_or,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at checks
    rcases checks with wipe | close
    · exact (unwiped i rfl on (BitVec.eq_of_toNat_eq wipe)).elim
    · have eq := (WordClose.inputWrite.at_reset inv src on close).1
      have keep := (WordClose.inputWrite.reset_bytes inv src on close run after).2.1
      exact fun j lt => (keep 0 (by decide) (by rw [eq]; decide) j lt).trans (word j lt)
  · by_cases alloc : ∃ a, ∃ c : KernelData.PendingSyscall s.external pid1,
        d = .reply a ∧ s.external.pendingSyscall? pid1 = some c ∧ Engine.syscallNumber c.entry.context = 293
    · obtain ⟨a,c,rfl,pending,nr⟩ := alloc
      obtain ⟨ip,which,chain,body,_⟩ := pending_allocation inv src c nr
      obtain ⟨ref,found,_,buf,_⟩ := body.call
      have same : ref = c := Option.some.inj (found.symm.trans pending)
      subst ref
      obtain ⟨p,mem,span⟩ := path _ (here_pending c)
      have pos := has_of_on span
      rw [ip] at pos
      have checked := List.all_eq_true.mp allocations _ mem
      simp only [pos,Bool.not_true,Bool.false_or,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at checked
      have notFirst : which ≠ .first := by
        rintro rfl
        obtain ⟨xs,head⟩ := chain
        obtain ⟨ys,other⟩ := span.2.2
        rcases checked with eq | eq <;> rw [eq] at other <;>
          have bad := head.trans other.symm <;> cases bad
      have bound : 0x451084 ≤ (Engine.syscallArguments c.entry.context).arg1.toNat := by
        rw [buf]
        cases which <;> first | contradiction | decide
      intro j lt
      change j < 4 at lt
      exact (pipe2_keeps src run pending nr _ (addr j lt) (.inl (by omega))).trans (word j lt)
    · exact fun j lt => (bss inv src run (fun i dec on writer => own ⟨i,dec,on,writer⟩)
        (fun a c dec pending nr => alloc ⟨a,c,dec,pending,nr⟩) _ (addr j lt)).trans (word j lt)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputPath
