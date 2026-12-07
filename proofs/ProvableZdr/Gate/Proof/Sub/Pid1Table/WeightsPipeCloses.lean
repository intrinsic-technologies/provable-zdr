import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsPipeWords
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InitWords
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.TerminalWipe
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CloseLoads
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotRows
import ProvableZdr.Gate.Proof.Files.PreLoadCalls

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Census Census.Prov Sub.Pid1OpenSites Sub.Pid1FdSources Sub.Kept WriteCensus

private def ActivatedAt (h : List Edge) : Prop :=
  ∃ e ∈ h, (∃ i, e.decision = .run i) ∧ Control.selected e.before ∧ e.before.RIP = 0x400b56

private theorem activated_before_arm {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (site : ∃ p ∈ Sub.MTruncate.armPath.live, onSpan h ctx p) : ActivatedAt h := by
  obtain ⟨pre,e,_,tail,i,cut,_,dec,on,anchor,_⟩ :=
    Row.holds_of_regs _ Sub.MTruncate.armPath_closed (by simp [Sub.MTruncate.armPath]) rfl
      (by simp [Sub.MTruncate.armPath]) inv (Pid1FdSources.parts_of_src src)
      (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) ctx here site
  rcases anchor with ⟨_,p,pm,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp pm
    exact ⟨e,cut ▸ List.mem_append_right _ List.mem_cons_self,⟨i,dec⟩,on,BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)⟩
  · cases bad

private theorem pipe_bytes_before_launch_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (init : ActivatedAt h)
    (before : ¬ Sub.MTruncate.Wiped h) (early : ¬ Files.PostLaunch (monAt installed h).session.phase) :
    PipeBytesExcludeTwo s := by
  let X := fun g t => ∀ v, Invariant installed g t v → ActivatedAt g → ¬ Sub.MTruncate.Wiped g →
    ¬ Files.PostLaunch (monAt installed g).session.phase → PipeBytesExcludeTwo t
  suffices all : X h s from all w inv init before early
  refine @SourceFacts.carried X ?_ ?_ h s w inv src
  · rintro b t _ _ v _ ⟨e,mem,_⟩
    cases mem
  · intro g t v d u es prior source prev step w' after activated nowipe prelaunch
    let edge : Edge := ⟨t,d,u,es⟩
    by_cases start : (∃ i, d = .run i) ∧ Control.selected t ∧ t.RIP = 0x400b56
    · obtain ⟨⟨i,rfl⟩,on,pc⟩ := start
      intro a lo hi
      have away : ¬ (WriteKind.const 0x44e001 1).MayWrite t a := by
        rintro ⟨j,lt,rfl⟩
        obtain rfl : j = 0 := by omega
        change 0x451080 ≤ (0x44e001 : Nat) at lo
        omega
      rw [(W400980P0.write400b56 prior on pc step).1 a away,init_fd_bytes prior source on (congrArg BitVec.toNat pc) a (.inl ⟨lo,hi⟩)]
      decide
    have earlier : ActivatedAt g := by
      obtain ⟨x,mem,act⟩ := activated
      rcases List.mem_append.mp mem with mem | last
      · exact ⟨x,mem,act⟩
      · obtain rfl := List.mem_singleton.mp last
        exact (start act).elim
    apply pipe_bytes_step_at_reply_of_agreement agree bss prior source step after.endpoint.refined.machine
    · rintro ans ref rfl got nr
      obtain ⟨c,seen,pid,num⟩ : ∃ c, (Edge.mk t (.reply ans) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 293 := by
        simp [Edge.call,ref.selected,got,nr]
      have late := Files.observed_attempt_call_post installed (monAt installed g) _ (Contracts.Attempt.monitor_inv installed (history g))
        seen pid (.inr (.inl num)) (by simpa [monAt,history,monitor,List.foldl_append] using after.endpoint.monitor)
      exact (prelaunch (by simpa [Files.PostLaunchMonitor,monAt,history,monitor,List.foldl_append] using late)).elim
    · intro i eq on pc
      exact nowipe ⟨edge,List.mem_append_right _ List.mem_cons_self,⟨i,eq⟩,on,pc⟩
    · exact prev v prior earlier (fun wiped => nowipe (wiped.mono [edge]))
        (fun late => prelaunch (Files.post_launch_append installed g [edge] late))

def pipeCloseSites : List WordClose :=
  [.requestLoop,.inputWrite,.inputRead,.outputWrite,.markerWrite,.overflowLoop]

/-- The saved fd at a pipe-word close cannot be 2 before the monitor reaches
launch. Every pipe2 reply would place the monitor permanently after this point. -/
theorem prelaunch_pipe_close_ne_two_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc)
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (early : ¬ Files.PostLaunch (monAt installed h).session.phase)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400232) (c : WordClose) (member : c ∈ pipeCloseSites)
    (chain : [c.caller] <+: callSites h) : ((ctx.get .rdi).setWidth 32).toNat ≠ 2 := by
  obtain ⟨pre,e,tail,v,a,cut,prior,old,on,ip,addr,reg,_⟩ := WordClose.at_issue_address c inv src here pc chain
  have arm : pipeCloseSites.all (fun d => Sub.MTruncate.armPath.live.any (fun p => p.has d.load && p.chain.isEmpty)) = true := by decide +kernel
  have found := List.all_eq_true.mp arm _ member
  simp only [List.any_eq_true,Bool.and_eq_true,Span.has,decide_eq_true_eq,List.isEmpty_iff] at found
  obtain ⟨p,pm,⟨lo,hi⟩,nil⟩ := found
  have active := activated_before_arm prior old (here_capture on)
    ⟨p,pm,ip ▸ lo,ip ▸ hi,nil ▸ List.nil_prefix⟩
  have notWiped := before_wipe prior old on (by rw [ip]; cases c <;> decide)
  have bytes := pipe_bytes_before_launch_of_agreement agree bss prior old active notWiped
    (fun post => early (cut ▸ Files.post_launch_append installed pre (e :: tail) post))
  have bounds : 0x451080 ≤ a.toNat ∧ a.toNat < 0x451098 := by
    cases c <;> simp_all [pipeCloseSites,WordClose.AddressAt]
    all_goals first | (obtain ⟨k,lt,eq⟩ := addr; omega) | decide
  intro fd
  rw [reg] at fd
  have trunc (word : BitVec 32) : (word.signExtend 64).setWidth 32 = word := by
    ext k hk
    have below : k < 64 := by omega
    simp only [← BitVec.getLsbD_eq_getElem,BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend]
    simp [hk,below]
  rw [trunc] at fd
  have small : memLoad e.before.external a 32 = 2 := by
    apply BitVec.eq_of_toNat_eq
    exact fd
  have byte := Receive.weights_bss_word_byte prior.endpoint.refined.machine on a (2 : BitVec 32) small 0
    (by decide) (by omega) (by omega)
  exact bytes a.toNat bounds.1 bounds.2 byte

end ProvableZdr.Gate.Proof.Sub.Pid1Table
