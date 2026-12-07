import ProvableZdr.Gate.Proof.MeasuredWrapperEntry
import ProvableZdr.Gate.Contracts.CallSetup.ParentVisibility
import ProvableZdr.Gate.Contracts.CallSetup.ForkPrelude
import ProvableZdr.Gate.Proof.Machine.ExtraDefs

namespace ProvableZdr.Gate.Proof.Extra
open Spec Spec.Gate LinuxUser CallSetup

private def forkPCs : List Nat := forkPreludePCs.map BitVec.toNat ++ [0x400214]

set_option maxRecDepth 16384 in
/-- Inside the wrapper, fallthrough stays in the prelude. Its entry is immediately
after a RET and the only branch entering the prelude is the dispatcher's CALL. -/
private theorem incoming : ∀ pc ∈ forkPCs,
    0x400000 < pc ∧ pc < 0x407000 ∧ savedContinuation pc = false ∧
    pc ∉ ReleasePC.repeatString ∧ pc ∉ indirectTargets ∧
    (∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ pc) ∧
    (∀ prev ∈ (previousStart pc).toList, prev ∈ forkPCs ∨
      Qemu.image.byte (0x23000 + (prev - 0x400000)) = 0xc3) ∧
    (∀ pred ∈ gateDirectSources pc, pred = 0x4037a5) := by decide +kernel

/-- Look backwards over the actual history, using the archived classification at
each source. A visible parent cannot complete a fork or a collecting wait. -/
private theorem noChildInPrelude {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    {pc : BitVec 64} (member : pc.toNat ∈ forkPCs) (visible : parentAt s pc) :
    outstandingChild h = none := by
  have reach := inv.reached
  induction reach generalizing pc w with
  | boot => rfl
  | @snoc h s d u es _ step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨w',old⟩ := inv.prefix h.length e (by simp [e])
    have prior : Invariant installed h s w' := by simpa using old
    have earlier : PriorTransfers h := by
      intro pre a post eq
      exact past (pre := pre) (post := post ++ [e]) (by simp [eq,e])
    have archive : ∀ a ∈ h, MachineInv a.before := fun a ha => machines a (List.mem_append_left _ ha)
    obtain ⟨lo,hi,saved,once,indirect,crypto,prevs,calls⟩ := incoming _ member
    have keep {target} (atSource : parentAt s target) :
        outstandingChild (h ++ [e]) = outstandingChild h :=
      outstanding_visible_suffix (fun a ha => by obtain rfl := List.mem_singleton.mp ha; exact ⟨_,atSource⟩)
    cases seen : parentInstruction e with
    | none =>
      have before := (privconst% ProvableZdr.Gate.Proof.MeasuredWrapperEntry ProvableZdr.Gate.Proof.wrapper_idle)
        (e := e) prior (machines e (by simp [e])) step seen saved visible
      exact (keep before).trans (ih prior earlier archive member before)
    | some pred =>
      obtain ⟨i,run,sel,where_⟩ := parentInstruction_source seen
      change d = .run i at run
      subst d
      have now : parentAt s s.RIP := ⟨_,Control.activeContext sel.1 sel.2,rfl⟩
      rw [keep now]
      by_cases live : Control.LiveCrypto h s
      · rcases live_gate_arrival live step visible (Nat.le_of_lt lo) hi with idle | ⟨_,_,_,_,_,call⟩
        · cases idle.1.symm.trans seen
        · exact (crypto _ call.call rfl).elim
      have arrival := past (pre := h) (post := []) (e := e) rfl live
        (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) lo hi visible
      cases arrival with
      | idle quiet _ => cases quiet.symm.trans seen
      | next target ran placed adjacent falls =>
        exact ih prior earlier archive ((prevs _ (by simp [adjacent])).resolve_right falls) placed
      | direct low high branch =>
        have caller := calls _ (relative_source_listed low high (Nat.le_of_lt lo) hi branch)
        have outside : ¬ ChildWindow s.RIP.toNat := by
          change s.RIP.toNat = _ at caller
          rw [caller]; decide
        cases c : outstandingChild h with
        | none => rfl
        | some t => exact (outside (prior.endpoint.refined.lifetime.parent t c sel.1 sel.2)).elim
      | repeated mem => exact (once mem).elim
      | indirect mem => exact (indirect mem).elim
      | continuation word => simp [saved] at word

theorem forkClear_of_history {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before) : ForkClearAt s := by
  intro sel pc _
  have clear := noChildInPrelude inv past machines (pc := 0x400214) (by decide)
    ⟨_, Control.activeContext sel.1 sel.2, pc⟩
  exact clear ▸ inv.endpoint.refined.lifetime.domain

end ProvableZdr.Gate.Proof.Extra
