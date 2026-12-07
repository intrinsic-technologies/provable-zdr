import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Census.Rows.F4011a0P09

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup CryptoBridge Census Census.Prov

private def clockSetup : InstructionPath := ⟨fun j => if j = 0 then 0x4036d3 else 0x4036db, 1⟩

private theorem clockCallerAddress {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (on : Control.selected s) (ip : s.RIP = 0x4036db) :
    s.regValue .rdi = BitVec.ofNat 64 (Control.phaseSP+0x1e0) := by
  refine (field_of_path_steps_when PriorTransfers (b := clockSetup)
    (fun {h e} transfers pre a tail eq =>
      transfers (pre := pre) (post := tail ++ [e]) (by simp [eq]))
    (fun earlier prior => earlier.noExceptional prior (by unfold ProtectedInterior; decide +kernel)
      (by decide +kernel)) 0 (fun _ t => t.regValue .rdi = BitVec.ofNat 64 (Control.phaseSP+0x1e0))
    (by decide +kernel) (fun view old => (Receive.register_view view _).trans old)
    ?_ past inv (k := 1) (by decide) (by decide) ⟨_,Control.activeContext on.1 on.2,ip⟩).2
  intro j _ hist t v i u es _ prior sel pc _ step
  have first : j.val = 0 := by have := j.isLt; change j.val < 1 at this; omega
  have loc : t.RIP = 0x4036d3 := pc.trans (by rw [first]; rfl)
  have m := prior.endpoint.refined.machine
  have old := m.dispatcher.stack _ (Control.activeContext sel.1 sel.2)
    (.inl (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [loc]; decide))
  have sp : t.regValue .rsp = BitVec.ofNat 64 Control.phaseSP := BitVec.toNat_inj.mp old
  obtain ⟨eff,_,ext⟩ := F4011a0P09.row4036d3.step m sel loc step
  have addr : u.regValue .rdi = t.regValue .rsp + 0x1e0 := eff.writes
  exact ⟨by unfold KernelTables; rw [ext],addr.trans (by rw [sp]; rfl)⟩

/-- The clock wrapper's sixteen-byte output is the measured phase local. Its
own pushed return word is at phaseSP-8. Both results refer to this issue. -/
theorem clockBuffer_of_table {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) (pc : s.RIP = 0x400328) :
    (Engine.syscallArguments (ThreadContext.capture s)).arg2.toNat = Control.phaseSP+0x1e0 ∧
      ∃ f, (callStack h).head? = some f ∧ f.slot = BitVec.ofNat 64 (Control.phaseSP-8) := by
  let b := (0x400328,Wrappers.pre400328)
  obtain ⟨start,⟨f,top,_,source,_,kept⟩,values⟩ :=
    callerAtIssue (b := b) (by decide +kernel) (by decide) inv past machines on (by rw [pc]; rfl)
  have only : gateDirectSources (wrapperEntryPC b).toNat = [0x4036db] := by decide +kernel
  have loc : f.edge.before.RIP = 0x4036db := BitVec.toNat_inj.mp (List.mem_singleton.mp (only ▸ source))
  obtain ⟨mem,_,_,sel,_,_⟩ := callStack_origin (List.mem_of_head? top)
  obtain ⟨pre,tail,split⟩ := List.append_of_mem mem
  obtain ⟨v,arch⟩ := inv.prefix pre.length f.edge (by simp [split])
  have prior : Invariant installed pre f.edge.before v := by simpa [split] using arch
  have earlier : PriorTransfers pre := by
    intro front e rest eq
    exact past (pre := front) (post := rest ++ f.edge :: tail) (by simp [split,eq])
  have src := clockCallerAddress prior earlier sel loc
  have arg : s.regValue .rsi = start.get .rdi := values .rsi
  have sp := prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext sel.1 sel.2)
    (.inl (by change 0x4011b1 ≤ f.edge.before.RIP.toNat ∧ f.edge.before.RIP.toNat ≤ 0x4057e4; rw [loc]; decide))
  refine ⟨?_,f,top,?_⟩
  · change (s.regValue .rsi).toNat = _
    rw [arg,kept .rdi (by decide),src]; rfl
  · change f.edge.before.regValue .rsp - 8 = _
    rw [show f.edge.before.regValue .rsp = BitVec.ofNat 64 Control.phaseSP from BitVec.toNat_inj.mp sp]
    rfl

end ProvableZdr.Gate.Proof.Pid1Prov
