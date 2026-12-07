import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Kept.PipeWalk
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P00

/-! # From the launch header to the formatter entry

The taken opcode comparison identifies the launch header in this history.
The request snapshot survives the shared prologue, the two measured memsets and
all three pipe allocations up to the formatter's first field-length load. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser

open LinuxUser.Machine LinuxUserProofs CallSetup Sub.Kept Launch X86 X86.UserProcess X86Proofs

/-- The launch header on the path to this formatter invocation has the same
active attempt and the same 1024 request bytes as the formatter entry. -/
theorem keptSinceLaunch {h s w i}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (selected : Control.selected s) (pc : s.RIP = 0x402c68)
    (active : (monAt installed h).active = some i) :
    ∃ h1 e rest v, h = h1 ++ e :: rest ∧ Invariant installed h1 e.before v ∧
      SourceFacts h1 e.before ∧ Control.selected e.before ∧ e.before.RIP = 0x400eb5 ∧
      (monAt installed h1).active = some i ∧
      ∀ a, 0x4510c8 ≤ a → a < 0x4514c8 → Control.gateByte s a = Control.gateByte e.before a := by
  have here := here_capture selected
  have live : ∃ p ∈ pipeRow.live, onSpan h (ThreadContext.capture s) p := by
    exact ⟨_,List.mem_cons_self,by show 0x402bdf ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x402c68; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,v,tail,j,cut,old,dec,sel,anch,_,_,stay,_⟩ := pipeHolds inv src _ here live
  rcases anch with ⟨_,p,member,onSpan⟩ | ⟨_,m,_⟩
  · obtain rfl := List.mem_singleton.mp member
    have je := PhaseSrc.pc_of_at (a := 0x4012b3) rfl rfl onSpan.1 onSpan.2.1
    have sf := src_prefix src cut
    have run := PhaseSrc.anchor_step inv cut dec
    obtain ⟨_,ext,_,dest⟩ := Receive.jumpForm_step_exact (.jcc32 4 0x1926) old.endpoint.refined.machine sel
      (by rw [je]; decide) (by rw [je]; decide) (by rw [je]; decide +kernel) run
    have nextSel := Receive.selected_of_tables sel (by unfold CryptoBridge.KernelTables; rw [ext])
    change e.after.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS e.before.RFLAGS) then
      (JumpForm.jcc32 4 0x1926).target e.before.RIP else BitVec.add e.before.RIP (BitVec.ofNat 64 6)) at dest
    have taken : condHolds 4 (StatusFlags.ofRFLAGS e.before.RFLAGS) = true := by
      cases flag : condHolds 4 (StatusFlags.ofRFLAGS e.before.RFLAGS) with
      | true => rfl
      | false =>
        have missed : e.after.RIP = 0x4012b9 := by rw [dest,flag,je]; rfl
        obtain ⟨_,pos⟩ := after_anchor_on inv here live cut stay nextSel (by rw [missed]; decide +kernel)
        exact (not_on_of_all (L := pipeRow.live ++ pipeRow.anchors) (pc := 0x4012b9) (by decide)
          (by show e.after.RIP.toNat = _; rw [missed]; rfl) pos).elim
    have landed : e.after.RIP = 0x402bdf := by rw [dest,taken,je]; rfl
    have origin := originAtBranch old sf sel je taken
    have act := congrArg (·.active) (pid1_run_noEmission (h := g) sf.machine sel.1 run).2.2.2.2
    have atEntry : SinceLaunch (g ++ [e]) e.after := by
      apply origin.extend rfl
      · cases e; cases dec; exact act
      · exact fun a _ _ => (WriteCensus.W4011a0P00.write4012b3 old sel je run).1 a id
    obtain ⟨_,path⟩ := last_segment (e := e) (cut ▸ inv.reached)
    obtain ⟨_,next⟩ := PhaseSrc.after_inv inv cut
    have full : h = (g ++ [e]) ++ tail := by simp [cut]
    have nextFacts : SourceFacts (g ++ [e]) e.after := by
      cases tail with
      | nil => cases path; simpa [full] using src
      | cons x xs =>
        have eq : x.before = e.after := by cases path; rfl
        exact eq ▸ src_prefix src full
    have inWindow : ∀ x ∈ tail, InPipeWindow x.before := by
      intro x mem on real
      obtain ⟨l,r,eq⟩ := List.append_of_mem mem
      obtain ⟨span,hit,cover⟩ := stay l x r eq _ (here_capture on) real
      exact List.any_eq_true.mpr ⟨span,hit,has_of_on cover⟩
    have formatWindow : InPipeWindow s := by
      intro _ _
      rw [pc]
      decide
    obtain ⟨pre,b,rest,_,w0,history,inv0,src0,_,on,header,act0,contents⟩ :=
      walkPipes path (full ▸ inv) (full ▸ src) inWindow formatWindow
        (.inl (atPipeEntry next nextFacts nextSel landed)) atEntry
    exact ⟨pre,b,rest,w0,full.trans history,inv0,src0,on,header,
      act0.symm.trans (full ▸ active),contents⟩
  · cases m

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
