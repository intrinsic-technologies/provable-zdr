import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeMaterial

/-! # Fork words from three successful allocations and the source frames -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites PipeSlots

/-- At the successful fall-through, the sign test still refers to the status reply. -/
private def statusTest : Row where
  anchors := [Span.at 0x400117 [0x402c3f]]
  live := [⟨0x402c44,0x402c4d,[]⟩]
  regs := [.rax]

private def afterTest : Row where
  anchors := [Span.at 0x402c4d]
  live := [⟨0x402c55,0x402d1b,[]⟩, ⟨0x4032c7,0x4033ef,[]⟩,
    ⟨0x400160,0x400170,[0x403379]⟩, ⟨0x4066d0,0x406714,[0x402c62]⟩]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem statusClosed : statusTest.closed = true := by kept_closed statusTest
private theorem afterClosed : afterTest.closed = true := by kept_closed afterTest

private theorem material_at_fall (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x402c4d) : (ForkMaterial h s ∧ WordAt s 0x451084 3) ∧ ParentEnds h s := by
  have live : ∃ p ∈ statusTest.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_,List.mem_singleton_self _,⟨by change 0x402c44 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x402c4d; rw [pc]; decide,List.nil_prefix⟩⟩
  obtain ⟨g,e,_,_,prev,past,_,selected,step,⟨p,mem,lo,hi,stack⟩,regs,ledger,kept⟩ :=
    wordRow_anchor bss statusClosed (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x400117 [0x402c3f] := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x400117 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  obtain ⟨ret⟩ := pipeReturn_at (which := .third) bss prev past selected ip stack
  have rax : s.regValue .rax = e.before.regValue .rax := (regs .rax (by decide)).trans
    (reg_kept (pc := 0x400117) (reg := .rax) (by decide +kernel) prev selected (congrArg BitVec.toNat ip) step)
  have sign := pipeFall_nonnegative .third inv src on (congrArg BitVec.toNat pc)
  have ok := ret.result.resolve_left (by rw [← rax,sign]; decide)
  obtain ⟨⟨mat,fd⟩,«ends»⟩ := launchEnds_of_agreement agree bss ret ok
  have words a tag := (kept a tag).trans (bss prev past step (fun _ _ _ => ip ▸ (by decide))
    (fun _ _ eq => by cases eq) a tag)
  exact ⟨⟨mat.transport ledger words,wordAt_of_eq (fd_pipes (by decide) (by decide)) words fd⟩,
    ends.transport ledger words⟩

theorem ends_at_input_close_load_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4033ef) :
    (ForkMaterial h s ∧ WordAt s 0x451084 3) ∧ ParentEnds h s := by
  have live : ∃ p ∈ afterTest.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4032c7,0x4033ef,[]⟩, by decide, ⟨by change 0x4032c7 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x4033ef; rw [pc]; decide, List.nil_prefix⟩⟩
  obtain ⟨g,e,_,_,prev,past,_,selected,step,⟨p,mem,lo,hi,_⟩,_,ledger,kept⟩ :=
    wordRow_anchor bss afterClosed (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x402c4d := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x402c4d := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  obtain ⟨⟨mat,fd⟩,«ends»⟩ := material_at_fall agree bss prev past selected ip
  have words a tag := (kept a tag).trans (bss prev past step (fun _ _ _ => ip ▸ (by decide))
    (fun _ _ eq => by cases eq) a tag)
  exact ⟨⟨mat.transport ledger words,wordAt_of_eq (fd_pipes (by decide) (by decide)) words fd⟩,
    ends.transport ledger words⟩

theorem ends_at_input_close_load (frame : Pid1FdsFrame) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4033ef) :
    (ForkMaterial h s ∧ WordAt s 0x451084 3) ∧ ParentEnds h s :=
  ends_at_input_close_load_of_agreement (agreesAt frame) bss inv src on pc

theorem inputCloseMaterial_of (frame : Pid1FdsFrame) (bss : BssFdStepSrc) : InputCloseMaterial :=
  fun inv src on pc => (ends_at_input_close_load frame bss inv src on pc).1

private theorem StoredEnd.survives {addr fd mode} (range : 0x451080 ≤ addr ∧ addr + 4 ≤ 0x451098)
    (apart : addr + 4 ≤ 0x451084 ∨ 0x451088 ≤ addr) (held : fd ≠ 3) :
    SurvivesInputClose (fun h s => StoredEnd h s addr fd mode) := by
  intro g h t s end_ words table
  obtain ⟨f,id,look,target,status⟩ := end_.slot
  obtain ⟨f',look',mode',kept⟩ := (table fd held).2 f look
  exact ⟨words range apart end_.word,f',id,look',(kept.eq ⟨by rw [target]; nofun,
    by rw [target]; nofun,by rw [target]; nofun⟩).trans target,mode'.trans status⟩

private theorem parentEnds_survive : SurvivesInputClose ParentEnds := by
  intro g h t s «ends» words table
  exact ⟨StoredEnd.survives (by decide) (by decide) (by decide) ends.output words table,
    StoredEnd.survives (by decide) (by decide) (by decide) ends.marker words table,
    StoredEnd.survives (by decide) (by decide) (by decide) ends.writer words table⟩

/-- At the fork entry or pending fork, both parent reader words name their pipe
descriptions and the status writer is still held in slot 7. -/
theorem parentEnds_in_fork_wrapper_of_history (bss : BssFdStepSrc) {h s w ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (lo : 0x400200 ≤ ctx.RIP.toNat) (hi : ctx.RIP.toNat ≤ 0x400214) : ParentEnds h s := by
  have atLoad : AtInputLoad ParentEnds := by
    intro g t v before past on pc
    obtain ⟨⟨_,fd⟩,«ends»⟩ := ends_at_input_close_load_of_agreement (fun i facts => Sub.Pid1Table.ledgerAgrees_of_history i facts.prefixMachine) bss before past on pc
    exact ⟨«ends»,fd⟩
  exact claim_in_fork_wrapper bss (fun old => old.transport)
    (fun prev past => after_input_close_of_agreement (fun i facts => Sub.Pid1Table.ledgerAgrees_of_history i facts.prefixMachine) bss parentEnds_survive atLoad prev past)
    inv src here lo hi

/-- Compatibility entry point for callers carrying the global descriptor frame. -/
theorem parentEnds_in_fork_wrapper (frame : Pid1FdsFrame) (bss : BssFdStepSrc) {h s w ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (lo : 0x400200 ≤ ctx.RIP.toNat) (hi : ctx.RIP.toNat ≤ 0x400214) : ParentEnds h s :=
  parentEnds_in_fork_wrapper_of_history bss inv src here lo hi

/-- Each allocation, close and final descriptor lookup uses agreement at its source. -/
theorem forkWords_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) : Sub.MTruncate.ForkWordsAt s := by
  have load : InputCloseMaterial :=
    fun before facts on pc => (ends_at_input_close_load_of_agreement agree bss before facts on pc).1
  exact forkWords_of_close_agree agree bss (forkMaterialAtClose_of_agreement agree bss load) inv src

/-- A transition exposing the fork instruction must either execute its previous wrapper
instruction or expose a context already inside the wrapper. Both suffice at the source. -/
theorem forkArrivalDescriptors_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (selected : Control.selected u) (pc : u.RIP = 0x400214) :
    Pid1Cases.ForkDescriptors s := by
  have shown := Control.activeContext selected.1 selected.2
  have inside : ∃ ctx, Here s ctx ∧ 0x400200 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x400214 := by
    by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i,rfl,on⟩ := own
      have prev := own_from inv (parts_of_src src) on step shown (Q := [0x40020f])
        (by change incomingOnly u.RIP.toNat _ = true; rw [pc]; decide +kernel)
      have ip : s.RIP.toNat = 0x40020f := List.mem_singleton.mp prev
      exact ⟨_,here_capture on,by change 0x400200 ≤ s.RIP.toNat; omega,
        by change s.RIP.toNat ≤ 0x400214; omega⟩
    · obtain ⟨peer,_⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv src.machine step
        (fun i run on => own ⟨i,run,on⟩)
      rcases peer.visible _ shown with previous | ⟨t,entry,v,found,carries,cap⟩
      · exact ⟨_,.inl previous,by change 0x400200 ≤ u.RIP.toNat; rw [pc]; decide,
          by change u.RIP.toNat ≤ 0x400214; rw [pc]; decide⟩
      · obtain ⟨row,back⟩ := complete_row src.machine found carries v
        rw [← cap] at back
        change u.RIP.toNat = _ at back
        rw [pc] at back
        have never : ∀ r ∈ Coverage.syscallRows, r.1 + 2 ≠ 0x400214 := by decide +kernel
        exact (never _ row back.symm).elim
  obtain ⟨ctx,here,lo,hi⟩ := inside
  have load : InputCloseMaterial :=
    fun before facts on pc => (ends_at_input_close_load_of_agreement agree bss before facts on pc).1
  obtain ⟨_,_,f,g,i,o,rd,rt,rs,wr,wt,ws,_⟩ := forkMaterial_in_wrapper bss
    (forkMaterialAtClose_of_agreement agree bss load) inv src here lo hi
  exact forkArrivalDescriptors_of_ledger (agree inv src) rd rt rs wr wt ws

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
