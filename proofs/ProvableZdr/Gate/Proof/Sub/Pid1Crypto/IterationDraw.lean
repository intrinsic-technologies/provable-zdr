import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.LastHeadDraw
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RetrySeed

/-! # The draw and R15 at the end of one iteration have the same loop head -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge CallSetup Receive Sub.Kept Pid1Entries.Phase
open Sub.AttestIoctl.Key

private def afterReadRow : Row where
  anchors := [Span.at 0x40145c]
  live := [⟨0x401462,0x401db1,[]⟩, ⟨0x4067f0,0x40681e,[0x40194a]⟩,
    ⟨0x4067f0,0x40681e,[0x401bed]⟩,⟨0x4067f0,0x40681e,[0x401c08]⟩]

private def cmpPath : InstructionPath :=
  ⟨fun j => ([0x401458,0x40145c] : List (BitVec 64)).getD j 0,1⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem afterRead_closed : afterReadRow.closed = true := by kept_closed afterReadRow

/-- Since the read-size guard the loop neither draws again nor executes another head. -/
theorem last_head_at_test (cov : GateTransferCoverage)
    (atCmp : ∀ {g t v}, Invariant installed g t v → Control.selected t → t.RIP = 0x401458 →
      t.regValue .rax = 32 → ∃ b, LastHeadDraw g b)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401db1) :
    ∃ b, LastHeadDraw h b := by
  have held := Row.holds_regs afterReadRow afterRead_closed (by simp [afterReadRow]) rfl (by simp [afterReadRow]) inv
  have onS : ∃ p ∈ afterReadRow.live, onSpan h (ctxOf s) p :=
    ⟨⟨0x401462,0x401db1,[]⟩, by decide, by change 0x401462 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x401db1; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨g,e,v,rest,i,eq,src,dec,on,anch,_,_,stay,_⟩ := held _ (here_of sel) onS
  have ip := at_anchor (r := afterReadRow) rfl rfl anch
  obtain ⟨fall,ext,_⟩ := attest_draw_jne_frame src.endpoint.refined.machine on ip (anchor_step inv eq dec)
  have taken : (StatusFlags.ofRFLAGS e.before.RFLAGS).ZF = true := by
    cases z : (StatusFlags.ofRFLAGS e.before.RFLAGS).ZF
    · obtain ⟨_,_,_,rip⟩ := jumpForm_step_exact (.jcc32 5 0x437b) src.endpoint.refined.machine on
        (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) (anchor_step inv eq dec)
      have out : e.after.RIP.toNat = 0x4057dd := by rw [rip,ip]; simp [condHolds,z]; decide
      obtain ⟨p,m,lo,hi⟩ := after_on inv onS eq stay (selected_ext ext on) (by rw [out]; decide +kernel)
      have off : (afterReadRow.live ++ afterReadRow.anchors).all
          (fun p => decide (0x4057dd < p.lo ∨ p.hi < 0x4057dd)) = true := by decide
      have bad := of_decide_eq_true (List.all_eq_true.mp off p m)
      omega
    · rfl
  have inc : NoExceptionalIncoming cmpPath := NoExceptionalIncoming.of_transfers
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cov
  obtain ⟨f,c,mid,_,_,cut,old,runC,sc,ic,st,idle,carry⟩ := inc.last_step src ⟨0,by decide⟩
    ⟨_,Control.activeContext on.1 on.2,ip⟩ (by decide) (by decide)
  change c.before.RIP = 0x401458 at ic
  obtain ⟨zf,extC,_,_⟩ := attest_draw_cmp_frame old.endpoint.refined.machine sc ic st
  have view := carry (by unfold KernelTables; rw [extC])
  have flags : e.before.RFLAGS = c.after.RFLAGS := by rw [view.cpu]
  rw [flags,zf] at taken
  obtain ⟨b,base⟩ := atCmp old sc ic (of_decide_eq_true taken)
  have cmpQuiet := quiet_own_idle src cut old sc (by rw [ic]; decide) idle
  have cmpSkip : ∀ x ∈ c :: mid, parentInstruction x ≠ some 0x401450 := by
    intro x m
    rcases List.mem_cons.mp m with rfl | later
    · rw [parentInstruction_of_run runC sc,ic]; decide
    · rw [(idle x later).1]; decide
  have current : LastHeadDraw g b := cut ▸ base.extend cmpQuiet cmpSkip
  have quiet := quiet_from_anchor inv eq src on dec
    (selected_outside_no_child src on (by rw [ip]; decide)) (by decide +kernel) stay
  refine ⟨b,eq ▸ current.extend quiet ?_⟩
  intro x m mark
  rcases List.mem_cons.mp m with rfl | later
  · rw [parentInstruction_of_run dec on,ip] at mark; exact absurd mark (by decide)
  · obtain ⟨before,after,split⟩ := List.append_of_mem later
    obtain ⟨_,_,live,addr⟩ := parentInstruction_source mark
    have n : x.before.RIP.toNat = 0x401450 := by rw [addr]; rfl
    obtain ⟨p,mem,lo,hi,_⟩ := stay before x after split _ (here_of live) (by change ReleasePC.reached x.before.RIP.toNat = true; rw [n]; decide +kernel)
    change p.lo ≤ x.before.RIP.toNat at lo
    change x.before.RIP.toNat ≤ p.hi at hi
    have outside : (afterReadRow.live ++ afterReadRow.anchors).all
        (fun p => decide (0x401450 < p.lo ∨ p.hi < 0x401450)) = true := by decide
    have bad := of_decide_eq_true (List.all_eq_true.mp outside p mem)
    omega

/-- The table's most recent R15 anchor is the MOV that preceded this draw. -/
theorem iteration_draw_budget {h s w b} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401db1) (d : LastHeadDraw h b) :
    ∃ pre mov rest v, h = pre ++ mov :: rest ∧ Invariant installed pre mov.before v ∧
      Control.selected mov.before ∧ mov.before.RIP = 0x401450 ∧
      (∀ x ∈ mov :: rest, AttestDrawEdge x) ∧ (rxAt installed (mov :: rest)).draws = [b] ∧
      mov.before.regValue .r15 = s.regValue .r15 := by
  obtain ⟨pre,mov,rest,v,split,prior,mark,last,edges,draw⟩ := d
  obtain ⟨_,_,sm,pm⟩ := parentInstruction_source mark
  have onS : ∃ p ∈ Sub.Pid1Crypto.iterationBudgetRow.live, onSpan h (ctxOf s) p :=
    ⟨⟨0x401453,0x401db1,[]⟩,by decide,by change 0x401453 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x401db1; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,_,tail,_,eq,src,dec,on,anch,regs,_,_,recent⟩ :=
    Sub.Pid1Crypto.iterationBudget_holds inv _ (here_of sel) onS
  have ip := at_anchor (r := Sub.Pid1Crypto.iterationBudgetRow) rfl rfl anch
  have pi : parentInstruction e = some 0x401450 := by rw [parentInstruction_of_run dec on,ip]; rfl
  have unique : mov = e := same_last_head (split.symm.trans eq) mark pi last (by
    intro x m rec
    obtain ⟨a,z,splitX⟩ := List.append_of_mem m
    obtain ⟨j,run,selected,addr⟩ := parentInstruction_source rec
    apply recent a x z j splitX run selected
    exact .inl ⟨by rw [addr]; decide +kernel,Span.at 0x401450,by decide,
      by change 0x401450 ≤ x.before.RIP.toNat; rw [addr]; decide,
      by change x.before.RIP.toNat ≤ 0x401450; rw [addr]; decide,List.nil_prefix⟩)
  have keep := own_regs (r := Sub.Pid1Crypto.iterationBudgetRow) (pc := 0x401450) (by decide +kernel)
    src on (by rw [ip]; rfl) (anchor_step inv eq dec) .r15 (by decide)
  refine ⟨pre,mov,rest,v,split,prior,sm,pm,edges,draw,?_⟩
  rw [unique]
  exact keep.symm.trans (regs _ (by decide)).symm

end ProvableZdr.Gate.Proof.Pid1Crypto
