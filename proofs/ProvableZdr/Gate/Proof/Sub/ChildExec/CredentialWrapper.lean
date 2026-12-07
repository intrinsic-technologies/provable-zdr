import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialCopies
import ProvableZdr.Gate.Proof.Machine.Extra.ChildCredentialRet

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

/-- The first three syscall argument registers, viewed through either a live or a saved context. -/
def IdArguments (ctx : Machine.ThreadContext) : Prop :=
  ctx.get .rdi = 65534 ∧ ctx.get .rsi = 65534 ∧ ctx.get .rdx = 65534

theorem IdArguments.packet {ctx} (ids : IdArguments ctx) :
    Setresid.Arguments.decode (Engine.syscallArguments ctx) = dropIds := by
  unfold Setresid.Arguments.decode Engine.syscallArguments
  simp only [ids.1,ids.2.1,ids.2.2]
  rfl

theorem wrapper_args {s u tid i es a line} (kind : Setresid.Kind) (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = a) (found : wrapperLine? a = some line)
    (svc : line.svc = credentialService kind) (ids : IdArguments (Machine.ThreadContext.capture s))
    (step : Engine.step P s (.run i) = .next u es) : IdArguments (Machine.ThreadContext.capture u) := by
  have atSite := BitVec.toNat_inj.mp (pc.trans line.pc.symm)
  obtain ⟨_,ran,_,effect,_⟩ := census_run line.row ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) atSite (line.guard _ atSite)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have check : ∀ addr ∈ (credentialService kind).wrapper.pcs, ∀ n ∈ ([7,6,2] : List (BitVec 5)),
      ((wrapperLine? addr).map (fun row => decide (Component.reg n ∈ (row.row.effect default).components))).getD false
        = false := by cases kind <;> decide +kernel
  have keep (n : BitVec 5) (member : n ∈ [7,6,2]) : u.GPR[gprIndex n] = s.GPR[gprIndex n] := by
    apply effect.agrees.agree (.reg n) _ rfl
    rw [line.fixed]
    simpa only [found,Option.map_some,Option.getD_some,decide_eq_false_iff_not] using
      check a (svc ▸ line.source) n member
  exact ⟨(keep 7 (by decide)).trans ids.1,(keep 6 (by decide)).trans ids.2.1,(keep 2 (by decide)).trans ids.2.2⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
