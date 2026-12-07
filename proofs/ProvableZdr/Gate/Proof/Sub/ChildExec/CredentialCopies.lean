import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialTrace

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

def copyPc (kind : Setresid.Kind) (last : Bool) : Nat :=
  loadPc kind + (if last then 7 else 4)

private noncomputable def copySite (kind : Setresid.Kind) (last : Bool) : PostBodySite (copyPc kind last) :=
  (postBody? (copyPc kind last)).get (by cases kind <;> cases last <;> decide)

-- The two MOVs copy the actual RDI payload first to RSI and then to RDX.
private theorem copy_step {s u tid p i es} (kind : Setresid.Kind) (last : Bool)
    (path : PathState s tid) (held : Holds rules tid p (.setup 3) s)
    (owner : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = copyPc kind last)
    (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdi = s.regValue .rdi ∧ u.regValue .rsi = (if last then s.regValue .rsi else s.regValue .rdi) ∧
      (last = true → u.regValue .rdx = s.regValue .rdi) := by
  let site := copySite kind last
  obtain ⟨_,ran,_,_,eff,_,_⟩ := post_body_step site held owner (user_execution_lookup owner)
    (path.storage.memory _ (TaskAt.lookup owner.toTaskAt)).1 i (path.cpu.ready owner i) pc
    (by cases kind <;> cases last <;> trivial)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have rdi : u.regValue .rdi = s.regValue .rdi := eff.agrees.agree (.reg 7) (by
    rw [show (site.row.effect (attemptState s i.bits)).components = (site.row.effect default).components
      by cases kind <;> cases last <;> rfl]
    cases kind <;> cases last <;> decide +kernel) rfl
  refine ⟨rdi,?_,?_⟩
  · cases last with
    | false => cases kind <;> exact eff.writes
    | true =>
      exact eff.agrees.agree (.reg 6) (by
        rw [show (site.row.effect (attemptState s i.bits)).components = (site.row.effect default).components
          by cases kind <;> rfl]
        cases kind <;> decide +kernel) rfl
  · rintro rfl
    cases kind <;> exact eff.writes

theorem first_copy {s u tid p i es} (kind : Setresid.Kind) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (owner : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = copyPc kind false) (payload : s.regValue .rdi = 65534)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue .rdi = 65534 ∧ u.regValue .rsi = 65534 := by
  obtain ⟨kept,written,_⟩ := copy_step kind false path held owner pc step
  exact ⟨kept.trans payload,written.trans payload⟩

theorem second_copy {s u tid p i es} (kind : Setresid.Kind) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (owner : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = copyPc kind true) (di : s.regValue .rdi = 65534) (si : s.regValue .rsi = 65534)
    (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdi = 65534 ∧ u.regValue .rsi = 65534 ∧ u.regValue .rdx = 65534 := by
  obtain ⟨kept,unchanged,written⟩ := copy_step kind true path held owner pc step
  exact ⟨kept.trans di,unchanged.trans si,(written rfl).trans di⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
