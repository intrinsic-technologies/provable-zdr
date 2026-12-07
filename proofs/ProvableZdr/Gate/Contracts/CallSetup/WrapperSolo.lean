import ProvableZdr.Gate.Contracts.CallSetup.WrapperPrelude

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs CryptoBridge

private theorem selectedSolo {s} (solo : Solo pid1 s) : Control.selected s := by
  obtain ⟨task,found,ph⟩ := solo.user
  exact ⟨solo.current,by rw [found]; simp [ph,Task.Phase.isUser]⟩

/-- Before a schedulable child exists, each non-parent edge in a wrapper
frames every saved word and the complete captured context. -/
theorem wrapper_before_issue (p : SyscallPrelude) {s mid t} (path : DispatcherPath s mid t)
    (source : ∀ e ∈ mid, ∃ h, Control.MachineControl h e.before)
    (solo : Solo pid1 s) (start : s.RIP ∈ p.sites ∨ s.RIP = p.issue)
    (first : ∀ e ∈ mid, parentInstruction e ≠ some p.issue) :
    Solo pid1 t ∧ (t.RIP ∈ p.sites ∨ t.RIP = p.issue) ∧ ∀ e ∈ mid, ∀ f, WrapperPeer f e := by
  induction path with
  | nil => exact ⟨solo,start,by simp⟩
  | @cons s d u es rest t step _ _ ih =>
    let e : Edge := ⟨s,d,u,es⟩
    have active := selectedSolo solo
    have one : Solo pid1 u ∧ (u.RIP ∈ p.sites ∨ u.RIP = p.issue) ∧ (∀ f, WrapperPeer f e) := by
      by_cases run : ∃ i, d = .run i
      · obtain ⟨i,rfl⟩ := run
        have yes : parentInstruction e = some s.RIP := by simp [e,parentInstruction,active.1,active.2]
        have pos := start.resolve_right (fun hit => first e List.mem_cons_self (hit ▸ yes))
        obtain ⟨next,range,cert⟩ := p.frame _ pos
        obtain ⟨_,m⟩ := source e List.mem_cons_self
        obtain ⟨ip,_,ext⟩ := cert.frame m active rfl step
        exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),ip ▸ range,
          fun _ absent => by rw [yes] at absent; contradiction⟩
      · obtain view | bad := solo.interleaving (fun _ _ => False) (fun i eq => (run ⟨i,eq⟩).elim) step
        · have su := view.solo solo
          have sel := selectedSolo su
          have cpu := (congrArg Machine.ThreadContext.capture view.cpu).trans rfl
          have ip : u.RIP = s.RIP := (congrArg (·.RIP) view.cpu).trans rfl
          refine ⟨su,ip ▸ start,fun f _ => ⟨(Control.activeContext sel.1 sel.2).trans
            ((congrArg some cpu).trans (Control.activeContext active.1 active.2).symm),?_⟩⟩
          intro saved j hj
          simpa only [e,Control.gateByte,KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing] using saved j hj
        · contradiction
    obtain ⟨endSolo,endPC,tailPeer⟩ := ih (fun x mem => source x (List.mem_cons_of_mem _ mem)) one.1 one.2.1
      (fun x mem => first x (List.mem_cons_of_mem _ mem))
    refine ⟨endSolo,endPC,fun edge member => ?_⟩
    rcases List.mem_cons.mp member with rfl | later
    · exact one.2.2
    · exact tailPeer _ later

theorem wrapper_solo_path (p : SyscallPrelude) {s mid t} (path : DispatcherPath s mid t)
    (source : ∀ e ∈ mid, ∃ h, Control.MachineControl h e.before)
    (solo : Solo pid1 s) (start : s.RIP ∈ p.sites ∨ s.RIP = p.issue)
    (first : ∀ e ∈ mid, parentInstruction e ≠ some p.issue) :
    Solo pid1 t ∧ ∀ e ∈ mid, ∀ f, WrapperPeer f e := by
  obtain ⟨endSolo,_,framed⟩ := wrapper_before_issue p path source solo start first
  exact ⟨endSolo,framed⟩

/-- A measured singleton CALL supplies the interleaving premises of
call_to_reply_ret throughout its prologue. -/
theorem call_wrapper_peers_of_solo (p : SyscallPrelude) {h s i u body t w}
    (inv : Invariant installed (h ++ ⟨s,.run i,u,[]⟩ :: body) t w) (solo : Solo pid1 s)
    (call : Ordinary pid1 s i u) (direct : gateCallLength s.RIP.toNat = some 5)
    (target : relativeBranchAt s.RIP.toNat = some p.entry)
    (first : ∀ e ∈ body, parentInstruction e ≠ some p.issue) :
    Control.selected t ∧ ∀ e ∈ body, ∀ f, WrapperPeer f e := by
  let edge : Edge := ⟨s,.run i,u,[]⟩
  obtain ⟨_,arch⟩ := inv.prefix h.length edge (by simp [edge])
  have m : Control.MachineControl h s := by simpa [edge] using arch.endpoint.refined.machine
  have active := selectedSolo solo
  obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length direct
  obtain ⟨_,_,tables,_⟩ := row.push m active ip call.step
  have su : Solo pid1 u := solo.of_tables tables
  have sel := selectedSolo su
  have got := (direct_call_target m active direct call.step (target := u.RIP)
    ⟨_,Control.activeContext sel.1 sel.2,rfl⟩).2.2
  have entered := Option.some.inj (got.symm.trans target)
  have sources (e : Edge) (mem : e ∈ body) : ∃ past, Control.MachineControl past e.before := by
    obtain ⟨pre,post,split⟩ := List.append_of_mem mem
    let before := h ++ edge :: pre
    have hist : h ++ edge :: body = before ++ e :: post := by simp [before,split]
    have ix : (h ++ edge :: body)[before.length]? = some e := by rw [hist]; simp
    obtain ⟨_,src⟩ := inv.prefix _ _ ix
    exact ⟨_,src.endpoint.refined.machine⟩
  obtain ⟨endSolo,peers⟩ := wrapper_solo_path p (last_segment (e := edge) inv.reached).2 sources su
    (.inl (entered ▸ p.begins)) first
  exact ⟨selectedSolo endSolo,peers⟩

end ProvableZdr.Gate.Proof.CallSetup
