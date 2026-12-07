import ProvableZdr.Gate.Contracts.Wire.DocumentRegion
import ProvableZdr.Gate.Contracts.Wire.FailSiteIssue

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess X86Proofs.VM Spec Spec.Gate Proof LinuxUser LinuxUserProofs Proof.CallSetup

private def documentTarget (pc : Nat) : Prop := pc ∈ documentMain ∨ pc ∈ failMain ∨ pc = 0x400083

private instance (pc : Nat) : Decidable (documentTarget pc) := by unfold documentTarget; infer_instance

private theorem document_landed {h u} (active : Control.selected u) (clear : enterSite u = none)
    (target : documentTarget u.RIP.toNat) : SiteControl DocumentLocation h u := by
  apply site_control_selected (allowed := DocumentLocation) active
  rcases target with doc | shared | cleanup
  · exact .inr (.inl doc)
  · exact .inl (.inl shared)
  · simp [enterSite,active.1,active.2,cleanup,ReleasePC.failHeaders] at clear

/-- Trace the DOC header, write, comparison and panic branch. The scrub
loop and gate_main epilogue follow the same checked steps as FAIL. -/
theorem document_site_issue_of_rows
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (straight : ∀ {h s w i u es n}, Invariant installed h s w → Control.selected s →
      (s.RIP.toNat,n) ∈ documentStraight → Engine.step P s (.run i) = .next u es →
      Control.selected u ∧ u.RIP.toNat = n)
    (shared : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
      FailLocation (callStack h) s.RIP → Engine.step P s (.run i) = .next u es → enterSite u = none →
      SiteControl FailLocation (h ++ [⟨s,.run i,u,es⟩]) u)
    (returns : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400170 →
      ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation)
    {h s w} (inv : Invariant installed h s w) (owner : siteAt h s = .document) (active : Control.selected s)
    (sys : s.RIP ∈ syscallPCs) : s.RIP = 0x40016e := by
  refine document_region_issue (h := h) ?_ active sys
  refine site_control_of_rows (site := .document) (by decide) machine (fun _ mark => document_mark_control mark) ?_ inv owner
  intro h s w i u es inv owner old active step clear
  have loc : DocumentLocation (callStack h) s.RIP := old _ (.inl ⟨active,rfl⟩)
  rcases loc with tail | main | ⟨inside,f,tail,head,origin⟩
  · exact fun ctx src => .inl (shared inv active tail step clear ctx src)
  · simp only [documentMain,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,or_assoc] at main
    rcases main with ⟨⟨p,n⟩,mem,eq⟩ | ⟨⟨p,form⟩,mem,eq⟩ | ⟨⟨p,n⟩,mem,eq⟩ | write
    · change p = s.RIP.toNat at eq
      subst p
      obtain ⟨next,pc⟩ := straight inv active mem step
      have table : ∀ row ∈ documentStraight, row.2 ∈ documentMain := by decide +kernel
      exact site_control_selected (allowed := DocumentLocation) next (.inr (.inl (pc ▸ table _ mem)))
    · change p = s.RIP.toNat at eq
      subst p
      have table : ∀ p ∈ documentJumps, 0x400000 ≤ p.1 ∧ p.1 < 0x407000 ∧ p.2.check (BitVec.ofNat 64 p.1) = true ∧
          documentTarget (p.2.target (BitVec.ofNat 64 p.1)).toNat ∧
          (p.2.conditional = true → documentTarget (p.1 + p.2.length)) := by decide +kernel
      obtain ⟨lo,hi,code,jumped,fall⟩ := table _ mem
      simp only [BitVec.ofNat_toNat] at code jumped
      obtain ⟨next,pc⟩ := checked_site_jump (post := documentTarget) inv active form lo hi code jumped fall step
      exact document_landed next clear pc
    · change p = s.RIP.toNat at eq
      subst p
      have table : ∀ q ∈ documentPanicCalls, gateCallLength q.1 = some 5 ∧
          relativeBranchAt q.1 = some (BitVec.ofNat 64 q.2) ∧ documentTarget q.2 ∧ q.2 < 2^64 := by decide +kernel
      obtain ⟨direct,target,allowed,small⟩ := table _ mem
      obtain ⟨next,jump,_⟩ := direct_site_call inv active direct step
      have landed : u.RIP = BitVec.ofNat 64 n := Option.some.inj (jump.symm.trans target)
      apply document_landed next clear
      rw [landed]
      change documentTarget (n % 2^64)
      rwa [Nat.mod_eq_of_lt small]
    · have direct : gateCallLength s.RIP.toNat = some 5 := by rw [write]; decide +kernel
      have target : relativeBranchAt s.RIP.toNat = some writePrelude.entry := by rw [write]; decide +kernel
      obtain ⟨next,jump,f,tail,head,ret⟩ := direct_site_call inv active direct step
      have landed := Option.some.inj (jump.symm.trans target)
      refine site_control_selected (allowed := DocumentLocation) next (.inr (.inr ⟨.inl (landed ▸ writePrelude.begins),
        f,tail,head,?_⟩))
      rw [ret,show s.RIP = 0x400d8b from BitVec.toNat_inj.mp write]; rfl
  · have wrapper (pc : s.RIP ∈ writePrelude.sites ∨ s.RIP = writePrelude.issue) :=
      write_wrapper_control (allowed := DocumentLocation) inv active pc head
        (fun _ _ saved wherePC => .inr (.inr ⟨wherePC,f,tail,saved,origin⟩)) step
    rcases inside with before | issued | done
    · exact wrapper (.inl before)
    · exact wrapper (.inr issued)
    · obtain ⟨g,rest,same,top⟩ := returns inv active done
      obtain ⟨rfl,_⟩ := List.cons.inj (head.symm.trans same)
      obtain ⟨ip,_,ext⟩ := gate_ret_step inv.endpoint.refined.machine active
        (by rw [done]; decide) (by rw [done]; decide) (by rw [done]; decide +kernel) step
      apply site_control_selected (allowed := DocumentLocation) (by simpa only [Control.selected,ext] using active)
      right; left
      rw [ip,top,origin]; decide +kernel

end ProvableZdr.Gate.Contracts.Wire
