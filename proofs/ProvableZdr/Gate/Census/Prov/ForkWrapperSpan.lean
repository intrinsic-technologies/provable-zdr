import ProvableZdr.Gate.Census.Prov.ClockForkEvidence
import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Census.Rows.F400200

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser CallSetup CryptoBridge Census.F400200

private def wrapperPCs : List Nat := [0x400200,0x400202,0x400204,0x400206,0x400209,0x40020c,0x40020f,0x400214]
private def interior : InstructionPath := ⟨fun j => BitVec.ofNat 64 (wrapperPCs.getD j 0),7⟩
private def entered : InstructionPath := ⟨fun j => BitVec.ofNat 64 ((0x4037a5 :: wrapperPCs).getD j 0),8⟩

set_option maxRecDepth 4096 in
private theorem entryArrival {pre w e} (prior : Invariant installed pre e.before w)
    (mi : MachineInv e.before) (gate : GateTransferAt pre e)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (atEntry : parentAt e.after 0x400200) : entered.arrival e 0 := by
  cases seen : parentInstruction e with
  | none =>
    exact .inl ⟨seen,(privconst% ProvableZdr.Gate.Proof.MeasuredWrapperEntry ProvableZdr.Gate.Proof.wrapper_idle)
      prior mi step seen (by decide +kernel) atEntry⟩
  | some pred =>
    obtain ⟨i,run,on,loc⟩ := parentInstruction_source seen
    have origin : e.before.RIP.toNat ∈ gateDirectSources 0x400200 := by
      by_cases live : Control.LiveCrypto pre e.before
      · rcases live_gate_arrival live step atEntry (by decide) (by decide) with idle | ⟨_,_,_,_,_,exit_⟩
        · have impossible := idle.1; rw [seen] at impossible; cases impossible
        · exact ((by decide +kernel : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ 0x400200) _ exit_.call rfl).elim
      have transfer := gate live (fun _ _ eq => by rw [run] at eq; cases eq)
        (fun _ _ eq => by rw [run] at eq; cases eq) (by decide) (by decide) atEntry
      cases transfer with
      | idle quiet _ => rw [seen] at quiet; contradiction
      | next src _ _ adj fall =>
        have priorRet : ∀ x ∈ (previousStart 0x400200).toList,
            Qemu.image.byte (0x23000 + (x-0x400000)) = 0xc3 := by decide +kernel
        change previousStart 0x400200 = some src.toNat at adj
        exact (fall (priorRet _ (by simp [adj]))).elim
      | direct lo hi enc => exact relative_source_listed lo hi (target := (0x400200 : BitVec 64)) (by decide) (by decide) enc
      | repeated site => exact ((by decide : 0x400200 ∉ ReleasePC.repeatString) site).elim
      | indirect site => exact ((by decide +kernel : 0x400200 ∉ indirectTargets) site).elim
      | continuation stored => exact Bool.noConfusion (stored.symm.trans (by decide +kernel : savedContinuation 0x400200 = false))
    have only : gateDirectSources 0x400200 = [0x4037a5] := by decide +kernel
    rw [only] at origin
    have atCall : e.before.RIP = 0x4037a5 := BitVec.toNat_inj.mp (List.mem_singleton.mp origin)
    exact .inr ⟨seen.trans (congrArg some (loc.symm.trans atCall)),_,Control.activeContext on.1 on.2,atCall⟩

private def Archive (h : List Edge) : Prop := PriorTransfers h ∧ ∀ e ∈ h, MachineInv e.before

private theorem noOther {h s w} (held : Archive h) (inv : Invariant installed h s w) :
    ¬ ExceptionalIncoming h entered := by
  rintro ⟨pre,e,tail,v,split,before,j,target,bad⟩
  by_cases first : j.val = 0
  · have atEntry : parentAt e.after 0x400200 := by rw [first] at target; exact target
    apply bad
    rw [first]
    exact entryArrival before (held.2 e (by simp [split])) (held.1 split)
      (last_segment (split ▸ inv.reached)).1 atEntry
  · have overlap : ∀ j : Fin entered.steps, j.val ≠ 0 → ∃ k : Fin interior.steps,
        interior.pc k.val = entered.pc j.val ∧ interior.pc (k.val+1) = entered.pc (j.val+1) := by decide +kernel
    obtain ⟨k,src,dst⟩ := overlap j first
    apply PriorTransfers.noExceptional (h := h) held.1 (p := interior) inv (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)
    refine ⟨pre,e,tail,v,split,before,k,dst ▸ target,?_⟩
    intro yes
    apply bad
    simpa only [InstructionPath.arrival,src,dst] using yes

private noncomputable def wrapperRows : List GateEffectSite :=
  [row400200,row400202,row400204,row400206,row400209,row40020c,row40020f]

/-- The fork wrapper is sometimes in the child's allowed PC window. Its sole direct
caller is outside that window, and every one of its seven ordinary instructions preserves
the singleton task and the observer state. -/
theorem forkCallerSpan_at_issue {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (issue : parentAt s 0x400214) :
    Solo pid1 s ∧ QuietSpan 0x4037a5 h := by
  apply quietSpan_of_arrivals (b := entered) Archive (fun {h e} held => ⟨fun {pre x tail} split =>
      held.1 (pre := pre) (post := tail ++ [e]) (by simp [split]),
      fun a mem => held.2 a (List.mem_append_left _ mem)⟩)
    (fun held prev => noOther held prev) (by decide +kernel)
    (fun prev on pc => dispatcher_solo prev.endpoint on (by rw [pc]; decide +kernel)) _ ⟨past,machines⟩
    inv (k := 8) (by decide) (by decide) issue
  intro j pre t v i u es before on atRow step
  have listed := (by decide +kernel : ∀ j : Fin entered.steps, (entered.pc j.val).toNat = 0x4037a5 ∨
    (wrapperRows.map (fun row => row.pc.toNat)).contains (entered.pc j.val).toNat = true) j
  rcases listed with call | ordinary
  · have length : gateCallLength t.RIP.toNat = some 5 := by rw [atRow,call]; decide +kernel
    obtain ⟨row,_,pc,_⟩ := gateCallSite_of_length length
    exact (row.enter before.endpoint.refined.machine on pc step).2.2.2.1
  · obtain ⟨row,_,eq⟩ := List.mem_map.mp (List.elem_iff.mp ordinary)
    obtain ⟨_,ext⟩ := row.step before.endpoint.refined.machine on (atRow.trans (BitVec.toNat_inj.mp eq).symm) step
    unfold KernelTables; rw [ext]

end ProvableZdr.Gate.Proof.Census.Prov
