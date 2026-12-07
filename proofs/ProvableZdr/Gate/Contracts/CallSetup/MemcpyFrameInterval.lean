import ProvableZdr.Gate.Contracts.CallSetup.CryptoFrameInterval
import ProvableZdr.Gate.Contracts.Receive.MemcpyCalleeRegs

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86Proofs.Lift CryptoBridge
open ProvableZdr.Gate.Contracts.Wire

private def MemcpyHolds (start s : KernelState) : Prop :=
  Solo pid1 s ∧ Receive.MemcpyCalleeRegs start s ∧ ∃ op : Memcpy.Instruction, s.RIP = op.pc

private theorem memcpyAdvance {h w} {e : Edge} {start} (inv : Invariant installed h e.before w)
    (old : MemcpyHolds start e.before) (step : Engine.step P e.before e.decision = .next e.after e.events) :
    (stackChange e = .keep ∧ MemcpyHolds start e.after) ∨ stackChange e = .pop := by
  obtain ⟨s,d,u,es⟩ := e
  obtain ⟨solo,base,op,ip⟩ := old
  by_cases own : ∃ i, d = .run i
  · obtain ⟨i,rfl⟩ := own
    have sel := Receive.selected_of_solo solo
    have m := inv.endpoint.refined.machine
    cases op with
    | plain o =>
      have pc : s.RIP = o.pc := ip
      obtain ⟨next,ext,_⟩ := memcpy_plain_step m sel o pc i step
      have kept := (Receive.memcpy_plain_step_callee m sel o pc i step).2
      have tables : KernelTables s u := by unfold KernelTables; rw [ext]
      refine .inl ⟨stackChange_of_keepPC (by change gateKeepsFrames s.RIP.toNat = true; rw [pc]; cases o <;> decide +kernel),
        solo.of_tables tables,fun r member => (kept r member).trans (base r member),Memcpy.afterPlain o,next.trans ?_⟩
      cases o <;> rfl
    | moves p =>
      have pc : s.RIP = p.pc := ip
      have ext := (memcpy_step_stores m sel p pc i step).2
      have tables : KernelTables s u := by unfold KernelTables; rw [ext]
      refine .inl ⟨stackChange_of_keepPC (by change gateKeepsFrames s.RIP.toNat = true; rw [pc]; cases p <;> decide +kernel),
        solo.of_tables tables,?_,?_⟩
      · intro r member
        exact ((Receive.memcpy_rep_step_callee m sel p pc i step).2 r member).trans (base r member)
      · have next : p.next = (Memcpy.afterRepeat p).pc := by cases p <;> rfl
        by_cases empty : rcx.read s = 0
        · exact ⟨_,(memcpy_empty_registers m sel p pc i step empty).2.2.2.trans next⟩
        · have dest := (memcpy_step_registers m sel p pc i step empty).2.2.2
          split at dest
          · exact ⟨_,dest.trans next⟩
          · exact ⟨.moves p,dest⟩
    | ret =>
      change s.RIP = 0x40681e at ip
      obtain ⟨_,pop,_⟩ := gate_ret_execution m sel (by rw [ip]; decide) (by rw [ip]; decide)
        (by rw [ip]; decide +kernel) step
      exact .inr pop
  · obtain view | no := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i,eq⟩) step
    · have same : u.RIP = s.RIP := (congrArg (fun x : KernelState => x.RIP) view.cpu).trans rfl
      exact .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i,eq⟩),view.solo solo,
        fun r member => (congrArg (fun x : KernelState => x.GPR[gprIndex r]) view.cpu).trans
          (base r member),op,same.trans ip⟩
    · exact no.elim

/-- An outstanding call to the measured memcpy preserves its callee-saved registers until the RET.
The statement also covers partially executed repeated string instructions. -/
theorem memcpyCalleeFrameInterval {pre body : List Edge} {above : List CallFrame} {start s w}
    (solo : Solo pid1 start) (entry : start.RIP = 0x4067f0)
    (interval : FrameInterval body above) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) :
    Receive.MemcpyCalleeRegs start s ∧ ∃ op : Memcpy.Instruction, s.RIP = op.pc := by
  have initial : MemcpyHolds start start := ⟨solo,fun _ _ => rfl,.plain .save,entry⟩
  exact (field_in_leaf_frame (MemcpyHolds start) (fun src => memcpyAdvance src)
    initial interval path inv).2.2

theorem memcpyFrameInterval {pre body : List Edge} {above : List CallFrame} {start s w}
    (solo : Solo pid1 start) (entry : start.RIP = 0x4067f0)
    (interval : FrameInterval body above) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) : s.regValue .rbx = start.regValue .rbx ∧ ∃ op : Memcpy.Instruction, s.RIP = op.pc := by
  obtain ⟨kept, atPC⟩ := memcpyCalleeFrameInterval solo entry interval path inv
  exact ⟨kept 3 (by decide), atPC⟩

end ProvableZdr.Gate.Proof.CallSetup
