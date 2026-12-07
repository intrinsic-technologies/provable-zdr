import ProvableZdr.Gate.Proof.Machine.CallPolicySites
import ProvableZdr.Gate.Proof.Machine.CallPolicyVsock

namespace ProvableZdr.Gate.Proof.CallPolicy
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private theorem scalarGate {s : KernelState} {c : Call} (src : Source s c)
    (image : childExecutable s c.tid ≠ some 4) (write : c.nr = 1 ∨ c.nr = 20) : c.nr = 1 := by
  rcases write with done | vec
  · exact done
  cases src with
  | parent _ regs => have bad := regs.allowed; rw [vec] at bad; contradiction
  | child _ _ allowed => rw [vec] at allowed; exact False.elim ((by decide : 20 ∉ childGateNumbers) allowed)
  | engine _ installed _ _ => exact (image installed).elim

private theorem wireWrite {h s w ans u es c f} (inv : Invariant installed h s w)
    (call : (Edge.mk s (.reply ans) u es).call = some c) (parent : c.tid = pid1)
    (scalar : c.nr = 1) (site : (siteAt h s).writes)
    (file : (Edge.mk s (.reply ans) u es).callFile c = some f) : f.target ≠ .file 6 := by
  have nonempty : h ≠ [] := by
    intro empty
    cases inv.reached with
    | boot ok loaded =>
      obtain ⟨ref, _, _, _, _⟩ := Contracts.Attempt.call_reply rfl call
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup ref
      have atInit : s.external.task? pid1 = some ref.task := parent ▸ found
      obtain ⟨t, row, live⟩ := (boot_pid1_process loaded).2
      cases Option.some.inj (row.symm.trans atInit)
      rw [live] at phase
      contradiction
    | snoc _ _ => exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) empty
  obtain ⟨_,_,_,ch,_,_,_,_,pending⟩ :=
    (inv.endpoint.refined.wire nonempty).sending _ _ _ _ site call parent scalar
  obtain ⟨_, _, opened, found, sock, _⟩ := pending.fd
  cases Option.some.inj (found.symm.trans file)
  intro marker
  change (match f.target with | .socket id => some id | _ => none) = some ch.socket at sock
  rw [marker] at sock
  contradiction

/-- The marker exclusion on replies is automatic for engine writes and for the four
wire-output sites. The other gate writes are all scalar. -/
theorem replyMarker {h s w ans u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (src : Source s c) (call : (Edge.mk s (.reply ans) u es).call = some c)
    (write : c.nr = 1 ∨ c.nr = 20)
    (other : childExecutable s c.tid ≠ some 4 → c.nr = 1 → (c.tid = pid1 → ¬ (siteAt h s).writes) →
      (c.args.arg1.setWidth 32).toNat = 0 → ∀ f, (Edge.mk s (.reply ans) u es).callFile c = some f →
        f.target ≠ .file 6) : WriteSite ⟨s,.reply ans,u,es⟩ c := by
  intro zero f file
  by_cases image : childExecutable s c.tid = some 4
  · cases src with
    | parent parent _ => exact (mi.childCalls.gate.notEngine (parent ▸ image)).elim
    | child _ gate _ => exact (gate image).elim
    | engine child engine _ regs =>
      obtain ⟨_, pipe⟩ := engineWriteTarget regs write (mi.childFds.engine _ _ _ child engine file)
      simp [pipe]
  have scalar := scalarGate src image write
  by_cases owner : c.tid = pid1 ∧ (siteAt h s).writes
  · exact wireWrite inv call owner.1 scalar owner.2 file
  · exact other image scalar (fun parent site => owner ⟨parent, site⟩) zero f file

/-- The sole retry that can omit socket lookup is a signaled pre-exec child sender. -/
theorem resumeSite {s u : KernelState} {tid ans es c} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid ans) = .next u es)
    (src : Source s c) (call : (Edge.mk s (.resume tid ans) u es).call = some c)
    (write : c.nr = 1 ∨ c.nr = 20)
    (childSend : tid ≠ pid1 → childExecutable s tid ≠ some 4 → c.nr = 1 →
      ∀ task entry it, s.external.task? tid = some task → task.signalPending = true →
        task.phase = .blocked entry (.socket (.vsock (.send it))) → ∀ f,
          (Edge.mk s (.resume tid ans) u es).callFile c = some f → WriteTarget c.tid f.target) :
    WriteSite ⟨s,.resume tid ans,u,es⟩ c := by
  intro task entry wait found phase f file
  rcases vsockWrite mi step found phase file with ⟨sock, kind⟩ | ⟨child, gate, sig, it, rfl⟩
  · simp [WriteTarget, kind]
  · have who := (Contracts.Attempt.call_resume rfl call).1
    exact childSend child gate (scalarGate src (who ▸ gate) write) task entry it found sig phase f file

end ProvableZdr.Gate.Proof.CallPolicy
