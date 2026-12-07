import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Census.Rows.F4011a0P09
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup CryptoBridge Census Census.Prov
open Census.F4011a0P09

private def forkPath : InstructionPath :=
  ⟨fun j => BitVec.ofNat 64 (([0x403761,0x403764,0x40376b,0x40376e,0x403772,0x403776,
    0x403779,0x403780,0x403783,0x403786,0x403789,0x40378c,0x403794,0x40379c,0x40379f,
    0x4037a5] : List Nat).getD j 0), 15⟩

private abbrev KeepsBase := {r : FastEffectSite // ∀ t, Component.reg 3 ∉ (r.effect t).components}

private noncomputable def forkRows : List KeepsBase := [
  ⟨row403761,fun _ => of_decide_eq_true rfl⟩,⟨row403764,fun _ => of_decide_eq_true rfl⟩,
  ⟨row40376b,fun _ => of_decide_eq_true rfl⟩,⟨row40376e,fun _ => of_decide_eq_true rfl⟩,
  ⟨row403772,fun _ => of_decide_eq_true rfl⟩,⟨row403776,fun _ => of_decide_eq_true rfl⟩,
  ⟨row403779,fun _ => of_decide_eq_true rfl⟩,⟨row403780,fun _ => of_decide_eq_true rfl⟩,
  ⟨row403783,fun _ => of_decide_eq_true rfl⟩,⟨row403786,fun _ => of_decide_eq_true rfl⟩,
  ⟨row403789,fun _ => of_decide_eq_true rfl⟩,⟨row40378c,fun _ => of_decide_eq_true rfl⟩,
  ⟨row403794,fun _ => of_decide_eq_true rfl⟩,⟨row40379c,fun _ => of_decide_eq_true rfl⟩]

private theorem forkCallerBase {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (on : Control.selected s) (ip : s.RIP = 0x4037a5) : s.regValue .rbx = 0x44e040 := by
  have loop := field_of_path_steps_when PriorTransfers (b := forkPath)
    (fun {h e} transfers pre a tail eq =>
      transfers (pre := pre) (post := tail ++ [e]) (by simp [eq]))
    (fun earlier prior => earlier.noExceptional prior (by unfold ProtectedInterior; decide +kernel)
      (by decide +kernel)) 0 (fun _ t => t.regValue .rbx = 0x44e040)
    (by decide +kernel) (fun view old => (Receive.register_view view _).trans old)
    (run := ?_) past inv (k := 15) (by decide) (by decide) ⟨_,Control.activeContext on.1 on.2,ip⟩
  · exact loop.2
  · intro j _ hist t w i u es _ prior sel pc prev ran
    have m := prior.endpoint.refined.machine
    have base : t.regValue .rbx = 0x44e040 := by
      by_cases first : j.val = 0
      · have loc : t.RIP = 0x403761 := pc.trans (by rw [first]; rfl)
        apply BitVec.toNat_inj.mp
        exact m.dispatcher.clockSession _ (Control.activeContext sel.1 sel.2)
          (.inl (by change 0x4036d3 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x403761; rw [loc]; decide))
      · exact prev (by omega)
    have covered : ∀ j : Fin forkPath.steps, forkPath.pc j.val = 0x40379f ∨
        forkPath.pc j.val ∈ forkRows.map (fun row => row.val.pc) := by decide +kernel
    rcases covered j with branch | ordinary
    · have pos := pc.trans branch
      obtain ⟨_,ext,regs,_⟩ := Receive.jumpForm_step_exact (.jcc32 5 0x2bc) m sel
        (by rw [pos]; decide) (by rw [pos]; decide) (by rw [pos]; decide +kernel) ran
      exact ⟨by unfold KernelTables; rw [ext],by simpa only [State.regValue,regs] using base⟩
    · obtain ⟨row,_,eq⟩ := List.mem_map.mp ordinary
      obtain ⟨eff,_,ext⟩ := row.val.step m sel (pc.trans eq.symm) ran
      have reg : u.regValue .rbx = t.regValue .rbx := eff.agrees.agree (.reg 3) (row.property _) rfl
      exact ⟨by unfold KernelTables; rw [ext],reg.trans base⟩

/-- At fork issue, the issuing wrapper still has the session base and the
actual CALL's return frame. Its slot lies inside the measured dispatcher stack. -/
theorem forkFrame_of_table {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) (site : s.RIP = 0x400214) :
    (s.regValue .rbx).toNat = 0x44e040 ∧
      ∃ f ∈ callStack h, s.regValue .rsp = f.slot ∧ f.continuation = 0x4037aa ∧ f.slot.toNat + 8 ≤ 2^64 := by
  let b := (0x400214, Wrappers.pre400214)
  obtain ⟨start,⟨f,top,length,source,rsp,kept⟩,values⟩ :=
    callerAtIssue (b := b) (by decide +kernel) (by decide) inv past machines on (by rw [site]; rfl)
  have single : gateDirectSources (wrapperEntryPC b).toNat = [0x4037a5] := by decide +kernel
  have loc : f.edge.before.RIP = 0x4037a5 := BitVec.toNat_inj.mp (List.mem_singleton.mp (single ▸ source))
  have member := List.mem_of_head? top
  obtain ⟨mem,_,_,caller,_,_⟩ := callStack_origin member
  obtain ⟨pre,tail,split⟩ := List.append_of_mem mem
  obtain ⟨v,prior⟩ := inv.prefix pre.length f.edge (by simp [split])
  have before : Invariant installed pre f.edge.before v := by simpa [split] using prior
  have earlier : PriorTransfers pre := by
    intro front e back eq
    exact past (pre := front) (post := back ++ f.edge :: tail) (by simp [split,eq])
  have bx : s.regValue .rbx = start.get .rbx := values .rbx
  have sp : s.regValue .rsp = start.get .rsp := values .rsp
  have old := before.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext caller.1 caller.2)
    (.inl (by change 0x4011b1 ≤ f.edge.before.RIP.toNat ∧ f.edge.before.RIP.toNat ≤ 0x4057e4; rw [loc]; decide))
  have oldSP : f.edge.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp old
  refine ⟨congrArg BitVec.toNat (bx.trans ((kept .rbx (by decide)).trans (forkCallerBase before earlier caller loc))),
    f,member,sp.trans rsp,?_,?_⟩
  · simp [CallFrame.continuation,length,loc]
  · change (f.edge.before.regValue .rsp - 8).toNat + 8 ≤ 2^64
    rw [oldSP]; decide

end ProvableZdr.Gate.Proof.Pid1Prov
