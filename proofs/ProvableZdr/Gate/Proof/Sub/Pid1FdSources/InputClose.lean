import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputPathWord
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.TransferRun

/-! # The first input-reader close in each cleanup path

Before the clear the first descriptor word is live. After the clear RDI
holds the descriptor through the close syscall. The branch points also
record the measured test flag that selects the first iteration.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputClose
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

inductive Point where
  | p40045f | p400463 | p400469 | p40046f | p400472 | p400475 | p400478 | p40047c
  | p40049b | p40049e | p4004a1 | p4004a3 | p4004a6 | p400480 | p400484 | p400487
  | p40048d | p400490 | p4004c4 | p4004c7
  | p400648 | p40064d | p400653 | p400656 | p40065d | p400660 | p400664 | p400666
  | p400669 | p40066c | p40066e | p400674 | p400676 | p40067a | p400696 | p400699
  | p40069f | p4006a2 | p4006a5 | p4006a7
  | p4039ce | p4039d4 | p4039da | p4039dd | p4039e0 | p4039e4 | p4039e6 | p4039e9
  | p4039ec | p4039ee | p4039f1 | p4039f3 | p4039f7 | p403a17 | p403a1a | p403a20
  | p403a23 | p403a26 | p403a28
  | p4037c3 | p4037ca | p4037d4 | p4037d7 | p4037d9
  | p400220 | p400222 | p400224 | p400227 | p40022a | p40022d | p400232
  deriving DecidableEq

def Point.pc : Point → BitVec 64
  | .p40045f => 0x40045f
  | .p400463 => 0x400463
  | .p400469 => 0x400469
  | .p40046f => 0x40046f
  | .p400472 => 0x400472
  | .p400475 => 0x400475
  | .p400478 => 0x400478
  | .p40047c => 0x40047c
  | .p40049b => 0x40049b
  | .p40049e => 0x40049e
  | .p4004a1 => 0x4004a1
  | .p4004a3 => 0x4004a3
  | .p4004a6 => 0x4004a6
  | .p400480 => 0x400480
  | .p400484 => 0x400484
  | .p400487 => 0x400487
  | .p40048d => 0x40048d
  | .p400490 => 0x400490
  | .p4004c4 => 0x4004c4
  | .p4004c7 => 0x4004c7
  | .p400648 => 0x400648
  | .p40064d => 0x40064d
  | .p400653 => 0x400653
  | .p400656 => 0x400656
  | .p40065d => 0x40065d
  | .p400660 => 0x400660
  | .p400664 => 0x400664
  | .p400666 => 0x400666
  | .p400669 => 0x400669
  | .p40066c => 0x40066c
  | .p40066e => 0x40066e
  | .p400674 => 0x400674
  | .p400676 => 0x400676
  | .p40067a => 0x40067a
  | .p400696 => 0x400696
  | .p400699 => 0x400699
  | .p40069f => 0x40069f
  | .p4006a2 => 0x4006a2
  | .p4006a5 => 0x4006a5
  | .p4006a7 => 0x4006a7
  | .p4039ce => 0x4039ce
  | .p4039d4 => 0x4039d4
  | .p4039da => 0x4039da
  | .p4039dd => 0x4039dd
  | .p4039e0 => 0x4039e0
  | .p4039e4 => 0x4039e4
  | .p4039e6 => 0x4039e6
  | .p4039e9 => 0x4039e9
  | .p4039ec => 0x4039ec
  | .p4039ee => 0x4039ee
  | .p4039f1 => 0x4039f1
  | .p4039f3 => 0x4039f3
  | .p4039f7 => 0x4039f7
  | .p403a17 => 0x403a17
  | .p403a1a => 0x403a1a
  | .p403a20 => 0x403a20
  | .p403a23 => 0x403a23
  | .p403a26 => 0x403a26
  | .p403a28 => 0x403a28
  | .p4037c3 => 0x4037c3
  | .p4037ca => 0x4037ca
  | .p4037d4 => 0x4037d4
  | .p4037d7 => 0x4037d7
  | .p4037d9 => 0x4037d9
  | .p400220 => 0x400220
  | .p400222 => 0x400222
  | .p400224 => 0x400224
  | .p400227 => 0x400227
  | .p40022a => 0x40022a
  | .p40022d => 0x40022d
  | .p400232 => 0x400232

def Point.regs (p : Point) (ctx : ThreadContext) : Prop :=
  match p with
  | .p40045f | .p400463 | .p400469 | .p40046f | .p400648 | .p40064d
  | .p400653 | .p4037c3 | .p4037ca => True
  | .p400472 => (ctx.get .r13).extractLsb' 0 8 = 1
  | .p400475 => ctx.get .rbx = 0x451080 ∧ (ctx.get .r13).extractLsb' 0 8 = 1
  | .p400478 => ctx.get .rax = 0x451080 ∧ (ctx.get .r13).extractLsb' 0 8 = 1
  | .p40047c | .p4004a1 | .p4004a6 | .p400664 | .p40066c | .p400674
  | .p4039f1 => ctx.get .rax = 0x451080 ∧ (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = false
  | .p40049b | .p40049e | .p4004a3 | .p400480 | .p400484 | .p400487
  | .p400666 | .p400669 | .p40066e | .p400676 | .p40067a | .p400696
  | .p400699 | .p4039f3 | .p4039f7 | .p403a17 | .p403a1a => ctx.get .rax = 0x451080
  | .p40048d | .p4004c4 | .p4004c7 | .p40069f | .p4006a2 | .p4006a7
  | .p403a20 | .p403a23 | .p403a28 | .p4037d4 | .p4037d9 | .p400220
  | .p400222 | .p400224 | .p400227 | .p40022a | .p40022d | .p400232 => ctx.get .rdi = 2
  | .p400490 | .p4006a5 | .p403a26 | .p4037d7 => ctx.get .rdi = 2 ∧ (StatusFlags.ofRFLAGS ctx.RFLAGS).SF = false
  | .p400656 => (ctx.get .rbp).extractLsb' 0 8 = 1
  | .p40065d | .p400660 => ctx.get .rax = 0x451080 ∧ (ctx.get .rbp).extractLsb' 0 8 = 1
  | .p4039ce | .p4039d4 | .p4039da => ctx.get .r14 = 0x451080 ∧ ctx.get .rbx = 0x451088
  | .p4039dd => ctx.get .r14 = 0x451080 ∧ ctx.get .rbx = 0x451088 ∧ (ctx.get .rbp).extractLsb' 0 8 = 1
  | .p4039e0 => ctx.get .rax = 0x451080 ∧ ctx.get .rbx = 0x451088 ∧ (ctx.get .rbp).extractLsb' 0 8 = 1
  | .p4039e4 | .p4039ec => ctx.get .rax = 0x451080 ∧ ctx.get .rbx = 0x451088 ∧ (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = false
  | .p4039e6 | .p4039e9 | .p4039ee => ctx.get .rax = 0x451080 ∧ ctx.get .rbx = 0x451088

def Point.needsWord (p : Point) : Bool :=
  match p with
  | .p40048d | .p400490 | .p4004c4 | .p4004c7 => false
  | .p40069f | .p4006a2 | .p4006a5 | .p4006a7 => false
  | .p403a20 | .p403a23 | .p403a26 | .p403a28 => false
  | .p4037d4 | .p4037d7 | .p4037d9 => false
  | .p400220 | .p400222 | .p400224 | .p400227 | .p40022a | .p40022d | .p400232 => false
  | _ => true

def Position (ctx : ThreadContext) (s : KernelState) : Prop :=
  ∃ p : Point, ctx.RIP = p.pc ∧ p.regs ctx ∧ (p.needsWord = true → WordAt s 0x451080 2)

def State (s : KernelState) : Prop := ∀ ctx, Here s ctx → Position ctx s

theorem only_sys (p : Point) (hit : p.pc.toNat ∈ Coverage.syscallRows.map Prod.fst) :
    p = .p400232 := by
  cases p <;> first | rfl | exact absurd hit (by decide +kernel)

theorem carries {s : KernelState} (mi : MachineInv s) (state : State s)
    {t e} (found : s.external.task? pid1 = some t) (pending : Coverage.Carries t.phase e) :
    Engine.syscallNumber e.context = 3 ∧ ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = 2 := by
  obtain ⟨p,pc,regs,_⟩ := state _ (.inr ⟨t,e,found,pending,rfl⟩)
  have row := (complete_row mi found pending 0).1
  rw [pc] at row
  obtain rfl := only_sys p (List.mem_map.mpr ⟨_,row,rfl⟩)
  change (Pid1Prov.savedIssueContext e).get .rdi = 2 at regs
  exact ⟨BitVec.eq_of_toNat_eq (row_number row (by decide +kernel)),
    by change (((Pid1Prov.savedIssueContext e).get .rdi).setWidth 32).toNat = 2; rw [regs]; rfl⟩

theorem start {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (word : WordAt s 0x451080 2)
    (atPC : s.RIP.toNat ∈ [0x40045f,0x400648,0x4039ce,0x4037c3]) : State s := by
  intro ctx here
  obtain rfl := here_selected on here
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atPC
  rcases atPC with a | a | a | a
  · exact ⟨.p40045f,BitVec.eq_of_toNat_eq a,trivial,fun _ => word⟩
  · exact ⟨.p400648,BitVec.eq_of_toNat_eq a,trivial,fun _ => word⟩
  · have fact := PhaseLoops.Pipe.pipeInvS inv src _ (Control.activeContext on.1 on.2)
    change PhaseLoops.Clause _ _ s.RIP.toNat _ at fact
    rw [a] at fact
    have regs : (s.regValue .r14).toNat = 0x451080 ∧ (s.regValue .rbx).toNat = 0x451088 := fact
    exact ⟨.p4039ce,BitVec.eq_of_toNat_eq a,⟨BitVec.eq_of_toNat_eq regs.1,BitVec.eq_of_toNat_eq regs.2⟩,fun _ => word⟩
  · exact ⟨.p4037c3,BitVec.eq_of_toNat_eq a,trivial,fun _ => word⟩

theorem idle (bss : BssFdStepSrc) {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (old : State s) (step : Engine.step P s d = .next u es)
    (off : ∀ i, d = .run i → ¬ Control.selected s) (live : ¬ ClosesTwo ⟨s,d,u,es⟩) : State u := by
  have bytes := bss inv src step (fun i dec on _ => off i dec on) (fun _ call _ _ pipe => by
    have bad := (carries src.machine old (Option.get_mem call.present) (.inl (Cleanup.phase_of_pending call))).1
    rw [pipe] at bad
    contradiction)
  have same {ctx} (prior : Here s ctx) : Position ctx u := by
    obtain ⟨p,ip,regs,word⟩ := old _ prior
    exact ⟨p,ip,regs,fun need j lt => (bytes _ (fd_pipes (a := 0x451080) (by decide) (by decide) j lt)).trans (word need j lt)⟩
  obtain ⟨transport,_⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv src.machine step off
  rintro ctx (showing | ⟨t,en,got,carry,rfl⟩)
  · rcases transport.visible ctx showing with previous | ⟨t,en,v,found,pending,eq⟩
    · exact same (.inl previous)
    · obtain ⟨num,_⟩ := carries src.machine old found pending
      obtain ⟨pair,hit⟩ := fdReply_of_complete src.machine (fdCallsAt inv src) step found pending (by rw [num]; decide) showing
      obtain ⟨⟨ans,rfl⟩,_⟩ := fdReply_facts inv src.machine step hit
      obtain ⟨_,_,call,atCall⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
        ProvableZdr.Gate.Proof.Sub.Pid1FdSources.reply_at) hit
      exact (live ⟨ans,call,rfl,atCall,carries src.machine old (Option.get_mem call.present) (.inl (Cleanup.phase_of_pending call))⟩).elim
  · obtain ⟨t,found,held⟩ := transport.carries t en got carry
    exact same (.inr ⟨t,en,found,held,rfl⟩)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputClose
