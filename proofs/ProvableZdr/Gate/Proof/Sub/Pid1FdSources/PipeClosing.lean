import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeLifetime
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanReset

/-! # A matching descriptor clear commits PID 1 to its close syscall -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeClosing
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

inductive Point where
  | p400487 | p40048d | p400490 | p4004c4 | p4004c7
  | p400699 | p40069f | p4006a2 | p4006a5 | p4006a7
  | p403a1a | p403a20 | p403a23 | p403a26 | p403a28
  | p4033f6 | p403400 | p403403 | p403409
  | p4037ca | p4037d4 | p4037d7 | p4037d9
  | p4037ee | p4037f8 | p4037fb | p4037fd
  | p403812 | p40381c | p40381f | p403821
  | p400220 | p400222 | p400224 | p400227 | p40022a | p40022d | p400232
  deriving DecidableEq

def Point.pc : Point → BitVec 64
  | .p400220 => 0x400220
  | .p400222 => 0x400222
  | .p400224 => 0x400224
  | .p400227 => 0x400227
  | .p40022a => 0x40022a
  | .p40022d => 0x40022d
  | .p400232 => 0x400232
  | .p400487 => 0x400487
  | .p40048d => 0x40048d
  | .p400490 => 0x400490
  | .p4004c4 => 0x4004c4
  | .p4004c7 => 0x4004c7
  | .p400699 => 0x400699
  | .p40069f => 0x40069f
  | .p4006a2 => 0x4006a2
  | .p4006a5 => 0x4006a5
  | .p4006a7 => 0x4006a7
  | .p4033f6 => 0x4033f6
  | .p403400 => 0x403400
  | .p403403 => 0x403403
  | .p403409 => 0x403409
  | .p4037ca => 0x4037ca
  | .p4037d4 => 0x4037d4
  | .p4037d7 => 0x4037d7
  | .p4037d9 => 0x4037d9
  | .p4037ee => 0x4037ee
  | .p4037f8 => 0x4037f8
  | .p4037fb => 0x4037fb
  | .p4037fd => 0x4037fd
  | .p403812 => 0x403812
  | .p40381c => 0x40381c
  | .p40381f => 0x40381f
  | .p403821 => 0x403821
  | .p403a1a => 0x403a1a
  | .p403a20 => 0x403a20
  | .p403a23 => 0x403a23
  | .p403a26 => 0x403a26
  | .p403a28 => 0x403a28

def Point.guard : Point → Bool
  | .p400490 | .p4006a5 | .p403a26 | .p403403 | .p4037d7 | .p4037fb | .p40381f => true
  | _ => false

def State (fd : Nat) (s : KernelState) : Prop :=
  ∀ ctx, Here s ctx → ∃ p : Point, ctx.RIP = p.pc ∧ ctx.get .rdi = BitVec.ofNat 64 fd ∧
    (p.guard = true → (StatusFlags.ofRFLAGS ctx.RFLAGS).SF = false)

def closes : List WordClose := [.requestLoop,.stopLoop,.overflowLoop,.inputWrite,.inputRead,.outputWrite,.markerWrite]

theorem at_reset (bss : BssFdStepSrc) (c : WordClose) {h s w fd} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = c.reset)
    (ok : c ∈ closes) (small : fd ≤ 7) (word : WordAt s (c.address s).toNat fd) : State fd s := by
  have operand := WordClose.reset_operand bss c inv src on pc word (by omega)
  have eq : (BitVec.ofNat 32 fd).signExtend 64 = BitVec.ofNat 64 fd := by
    have vals : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ fd = 3 ∨ fd = 4 ∨ fd = 5 ∨ fd = 6 ∨ fd = 7 := by omega
    rcases vals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  intro ctx here
  obtain rfl := here_selected on here
  have saved := operand.trans eq
  simp only [closes,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.p400487,BitVec.eq_of_toNat_eq pc,saved,fun bad => nomatch bad⟩
  · exact ⟨.p400699,BitVec.eq_of_toNat_eq pc,saved,fun bad => nomatch bad⟩
  · exact ⟨.p403a1a,BitVec.eq_of_toNat_eq pc,saved,fun bad => nomatch bad⟩
  · exact ⟨.p4033f6,BitVec.eq_of_toNat_eq pc,saved,fun bad => nomatch bad⟩
  · exact ⟨.p4037ca,BitVec.eq_of_toNat_eq pc,saved,fun bad => nomatch bad⟩
  · exact ⟨.p4037ee,BitVec.eq_of_toNat_eq pc,saved,fun bad => nomatch bad⟩
  · exact ⟨.p403812,BitVec.eq_of_toNat_eq pc,saved,fun bad => nomatch bad⟩

theorem carries {fd s} (small : fd ≤ 7) (mi : MachineInv s) (old : State fd s)
    {t en} (found : s.external.task? pid1 = some t) (pending : Coverage.Carries t.phase en) :
    Engine.syscallNumber en.context = 3 ∧ ((Engine.syscallArguments en.context).arg1.setWidth 32).toNat = fd := by
  obtain ⟨p,pc,arg,_⟩ := old _ (.inr ⟨t,en,found,pending,rfl⟩)
  have row := (complete_row mi found pending 0).1
  rw [pc] at row
  have hit : p.pc.toNat ∈ Coverage.syscallRows.map Prod.fst := List.mem_map.mpr ⟨_,row,rfl⟩
  have alone : p = .p400232 := by cases p <;> first | rfl | exact absurd hit (by decide +kernel)
  subst p
  refine ⟨BitVec.eq_of_toNat_eq (row_number row (by decide +kernel)),?_⟩
  change (((Pid1Prov.savedIssueContext en).get .rdi).setWidth 32).toNat = fd
  rw [arg,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem idle {fd h s w d u es} (small : fd ≤ 7) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : State fd s) (step : Engine.step P s d = .next u es)
    (off : ∀ i, d = .run i → ¬ Control.selected s) (live : ¬ PipeLifetime.Closed fd ⟨s,d,u,es⟩) : State fd u := by
  obtain ⟨transport,_⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv src.machine step off
  rintro ctx (shown | ⟨t,en,got,carry,rfl⟩)
  · rcases transport.visible ctx shown with earlier | ⟨t,en,v,found,pending,eq⟩
    · exact old _ (.inl earlier)
    · obtain ⟨num,_⟩ := carries small src.machine old found pending
      obtain ⟨pair,hit⟩ := fdReply_of_complete src.machine (fdCallsAt inv src) step found pending (by rw [num]; decide) shown
      obtain ⟨⟨ans,rfl⟩,_⟩ := fdReply_facts inv src.machine step hit
      obtain ⟨_,_,call,atCall⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
        ProvableZdr.Gate.Proof.Sub.Pid1FdSources.reply_at) hit
      exact (live ⟨ans,call,rfl,atCall,carries small src.machine old (Option.get_mem call.present)
        (.inl (Cleanup.phase_of_pending call))⟩).elim
  · obtain ⟨t,found,held⟩ := transport.carries t en got carry
    exact old _ (.inr ⟨t,en,found,held,rfl⟩)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeClosing
