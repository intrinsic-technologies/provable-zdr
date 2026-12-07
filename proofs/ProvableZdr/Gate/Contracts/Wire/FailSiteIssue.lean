import ProvableZdr.Gate.Contracts.Wire.FailTransfers

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess X86Proofs.VM Spec Spec.Gate Proof LinuxUser LinuxUserProofs Proof.CallSetup

/-- A selected step in the FAIL instruction region stays there up to the
next site marker. DOC uses the same region after its send comparison. -/
theorem fail_region_step
    (straight : ∀ {h s w i u es n}, Invariant installed h s w → Control.selected s →
      (s.RIP.toNat,n) ∈ failStraight → Engine.step P s (.run i) = .next u es →
      Control.selected u ∧ u.RIP.toNat = n)
    (returns : ∀ {h s w}, Invariant installed h s w → Control.selected s →
      (s.RIP = 0x400170 ∨ s.RIP = 0x4009b4) →
      ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation ∧
        (s.RIP = 0x4009b4 → f.continuation = 0x40000f))
    {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (loc : FailLocation (callStack h) s.RIP) (step : Engine.step P s (.run i) = .next u es)
    (clear : enterSite u = none) : SiteControl FailLocation (h ++ [⟨s,.run i,u,es⟩]) u := by
  have ret (which : s.RIP = 0x400170 ∨ s.RIP = 0x4009b4)
      (continuation : ∀ f tail, callStack h = f :: tail → (s.RIP = 0x4009b4 → f.continuation = 0x40000f) →
        f.continuation.toNat ∈ failMain) : SiteControl FailLocation (h ++ [⟨s,.run i,u,es⟩]) u := by
    obtain ⟨f,tail,head,top,main⟩ := returns inv active which
    have lo : 0x400000 ≤ s.RIP.toNat := by rcases which with q | q <;> rw [q] <;> decide
    have hi : s.RIP.toNat < 0x407000 := by rcases which with q | q <;> rw [q] <;> decide
    have op : Qemu.image.byte (0x23000 + (s.RIP.toNat-0x400000)) = 0xc3 := by
      rcases which with q | q <;> rw [q] <;> decide +kernel
    obtain ⟨ip,_,ext⟩ := gate_ret_step inv.endpoint.refined.machine active lo hi op step
    refine site_control_selected (allowed := FailLocation) (by simpa only [Control.selected,ext] using active)
      (.inl ?_)
    rw [ip,top]
    exact continuation f tail head main
  rcases loc with main | ⟨inside,f,tail,head,origin⟩
  · simp only [failMain,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,or_assoc] at main
    rcases main with ⟨⟨q,n⟩,member,eq⟩ | ⟨⟨q,form⟩,member,eq⟩ | first | second | pop
    · change q = s.RIP.toNat at eq
      subst q
      obtain ⟨next,ip⟩ := straight inv active member step
      refine site_control_selected (allowed := FailLocation) next (.inl ?_)
      have closed : ∀ p ∈ failStraight, p.2 ∈ failMain := by decide +kernel
      rw [ip]; exact closed _ member
    · change q = s.RIP.toNat at eq
      exact fail_jump_control inv active (eq ▸ member) step clear
    · exact fail_call_control inv active (.inl first) step
    · exact fail_call_control inv active (.inr second) step
    · have pc : s.RIP = 0x4009b4 := BitVec.toNat_inj.mp pop
      apply ret (.inr pc)
      intro f tail _ main
      rw [main pc]; decide +kernel
  · rcases inside with before | issued | done
    · exact fail_wrapper_control inv active (.inl before) head origin step
    · exact fail_wrapper_control inv active (.inr issued) head origin step
    · apply ret (.inl done)
      intro g rest same _
      cases List.cons.inj (head.symm.trans same) with
      | intro equal _ =>
        subst g
        have table : ∀ p ∈ [0x401080,0x40116f], p ∈ failMain := by decide +kernel
        exact table _ origin

/-- At FAIL, the only measured syscall instruction PID 1 can reach belongs
to write. The straight rows are the gate_main header, scrub and epilogue
instructions. RET uses the frame on this history's own stack. -/
theorem fail_site_issue_of_rows
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (straight : ∀ {h s w i u es n}, Invariant installed h s w → Control.selected s →
      (s.RIP.toNat,n) ∈ failStraight → Engine.step P s (.run i) = .next u es →
      Control.selected u ∧ u.RIP.toNat = n)
    (returns : ∀ {h s w}, Invariant installed h s w → Control.selected s →
      (s.RIP = 0x400170 ∨ s.RIP = 0x4009b4) →
      ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation ∧
        (s.RIP = 0x4009b4 → f.continuation = 0x40000f))
    {h s w} (inv : Invariant installed h s w) (owner : siteAt h s = .fail) (active : Control.selected s)
    (sys : s.RIP ∈ syscallPCs) : s.RIP = 0x40016e := by
  refine fail_region_issue (h := h) ?_ active sys
  refine site_control_of_rows (site := .fail) (by decide) machine (fun _ mark => fail_mark_control mark) ?_ inv owner
  intro h s w i u es inv owner old active step clear
  exact fail_region_step @straight @returns inv active (old _ (.inl ⟨active,rfl⟩)) step clear

end ProvableZdr.Gate.Contracts.Wire
