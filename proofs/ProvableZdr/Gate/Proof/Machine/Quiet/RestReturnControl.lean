import ProvableZdr.Gate.Proof.Machine.Quiet.RestReturnInstructions
import ProvableZdr.Gate.Proof.Sub.EmitCuts.WrapperSetup
import ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86Proofs X86.UserProcess CallSetup ProvableZdr.Gate.Proof.Sub Sub.EmitCuts

abbrev ordinaryRets := BootReturn.socketRets ++ Pid1OpenSites.Launch.wrapperRets ++
  CleanupReturn.cleanupRets ++ extraRets

theorem measured_ret {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (nonpause : (Engine.syscallNumber entry.context).toNat ≠ 34) : entry.returnPoint.rip.toNat ∈ ordinaryRets := by
  obtain ⟨pc,ip,regs,_⟩ := measured
  have rows : Coverage.syscallRows.all (fun r =>
      !(r.2 ∈ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] && r.2 != 34) ||
        r.1+2 ∈ ordinaryRets) = true := by decide +kernel
  have row := List.all_eq_true.mp rows _ regs.row
  have allow := regs.allowed
  have different : ((Engine.syscallNumber entry.context).toNat != 34) = true := bne_iff_ne.mpr nonpause
  have site : pc.toNat ∈ syscallPCs.map BitVec.toNat := List.mem_map_of_mem regs.site
  rw [← Coverage.syscallRows_pcs] at site
  have small : ∀ p ∈ Coverage.syscallRows.map Prod.fst, p+2 < 2^64 := by decide +kernel
  rw [ip]
  change (pc + 2).toNat ∈ ordinaryRets
  rw [BitVec.toNat_add]
  simpa [different,allow,Nat.mod_eq_of_lt (small _ site)] using row

private theorem ret_facts {n : Nat} (mem : n ∈ ordinaryRets) : BootReturn.RetFacts n := by
  by_cases boot : n ∈ BootReturn.socketRets
  · exact BootReturn.rets_apart boot
  by_cases clean : n ∈ CleanupReturn.cleanupRets
  · exact CleanupReturn.rets_apart clean
  have remaining : n ∈ [0x400117,0x400216,0x4000f8,0x400157,0x400308,0x40032a] := by
    have cover : ∀ k ∈ ordinaryRets, k ∈ BootReturn.socketRets ∨ k ∈ CleanupReturn.cleanupRets ∨
        k ∈ [0x400117,0x400216,0x4000f8,0x400157,0x400308,0x40032a] := by decide +kernel
    exact ((cover n mem).resolve_left boot).resolve_left clean
  simp only [List.mem_cons,List.not_mem_nil,or_false] at remaining
  rcases remaining with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide,
      .inl ⟨by decide, by decide⟩, by decide, by decide, by decide +kernel⟩

/-- All non-pause syscall continuations return through a measured RET. The target
stack invariant supplies its readable return word and user-space destination. -/
theorem ordinary_ret_instruction {u : KernelState} (target : MachineInv u) (on : Control.selected u)
    (pos : u.RIP.toNat ∈ ordinaryRets) (cpu : ReadyToStepAt 0 true u) : Control.GateInstruction u := by
  have facts := ret_facts pos
  obtain ⟨read,low⟩ := Receive.ret_stack_ready target on facts.lo facts.hi facts.opcode
  simp only [ordinaryRets,List.mem_append] at pos
  rcases pos with ((socket | launch) | clean) | extra
  · exact BootReturn.socket_ret_instruction socket cpu read low
  · exact Pid1OpenSites.Launch.launch_ret_instruction launch cpu read low
  · exact CleanupReturn.cleanup_ret_instruction clean cpu read low
  · exact extra_ret_instruction extra cpu read low

/-- The source archive and the target's return stack establish the selected
processor, dispatcher, and scrub facts after any non-pause PID-1 call.
The three remaining inputs describe the physical memory layout. -/
theorem machine_nonpause {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (kpc : CurrentKernelPc s) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr ≠ 34)
    (images : Control.ImageLayout (h ++ [⟨s,d,u,es⟩]) u)
    (backing : Control.PrivateBacking u) (priv : Control.PrivateWrites u.external) :
    Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  have after := CleanupReturn.callAfter (rets := ordinaryRets)
    (fun measured num => measured_ret measured (num ▸ nr)) kpc inv src.machine step call pid
  apply CleanupReturn.machine_of_return after call pid nr (fun _ => ret_facts) inv.endpoint.refined.machine.scrub _ _ images backing priv
  · intro z mem paused
    have absorbed := pause_absorbed src.prefixMachine inv ⟨z,mem,paused⟩
    obtain ⟨t,en,lookup,phase,num⟩ := BootReturn.call_entry call pid
    have measured : Coverage.MeasuredEntry en := by
      rcases phase with pending | ⟨_,blocked⟩
      · exact src.machine.pid1Ctx.pending lookup pending
      · exact src.machine.pid1Ctx.blocked lookup blocked
    have carried : Coverage.Carries t.phase en := by
      rcases phase with pending | blocked
      · exact .inl pending
      · exact .inr (.inl blocked)
    have pc := measured_ret measured (num ▸ nr)
    rw [absorbed.entry t en lookup carried] at pc
    exact (by decide : (0x4000b0 : BitVec 64).toNat ∉ ordinaryRets) pc
  · intro on
    obtain ⟨sys,cpu⟩ := WrapperSetup.wrapper_setup_at inv src.machine src.prefixMachine step call pid on
    have pos := after.live on
    exact ⟨sys, ordinary_ret_instruction target on pos cpu⟩

end ProvableZdr.Gate.Proof.QuietRest
