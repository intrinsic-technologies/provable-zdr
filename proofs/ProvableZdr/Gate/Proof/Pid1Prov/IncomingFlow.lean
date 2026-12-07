import ProvableZdr.Gate.Proof.Pid1Prov.IncomingCoverage
import ProvableZdr.Gate.Proof.Pid1Prov.PointerCaller

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept

/-- Ordinary edges follow the measured row. A return selects the continuation of a
call to the source function, using the live top frame of this execution. -/
theorem incomingCases_of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : IncomingCases s := by
  intro i u es on ord reached run
  obtain ⟨kind,mem,spec⟩ := All.stepSpec_of_reached reached
  have actual := spec inv on rfl run
  cases kind with
  | sys =>
    obtain ⟨_,_,_,_,issued,_⟩ := actual
    exact (ord issued.site).elim
  | ord se np =>
    obtain ⟨_,stack,next⟩ := actual
    have parts := parts_of_src src
    cases se with
    | retPop =>
      obtain ⟨rfl,f,tail,head,_,dest⟩ := ret_target inv parts on mem stack next
      have caller := selected_top_frame_flow inv parts (past_of_src src) on reached head
      have cont := (frame_fn inv (head ▸ List.mem_cons_self)).choose_spec.2.2
      rw [← cont,← dest] at caller
      rcases cases_of_ret (row_mem mem) caller with ordinary | ret
      · exact .inl ordinary
      · exact .inr ⟨next.1,next.2.symm,ret⟩
    | callPush n =>
      obtain ⟨target,shape,_,_⟩ := call_row mem
      rcases shape with rfl | rfl <;> exact .inl (next.1 ▸ cases_of_call (row_mem mem))
    | retireConst v =>
      have ok : (s.RIP.toNat == 0x400083 && nextFn s.RIP.toNat np) = true := rowFn_of_mem mem
      simp only [Bool.and_eq_true] at ok
      obtain ⟨_,flow,dest⟩ := next_step (se := .retireConst v) parts.stack.toSS on next ok.2
      exact .inl (cases_of_next (flow ▸ row_mem mem) dest)
    | keep | add _ | setConst _ | fromR12 =>
      obtain ⟨_,flow,dest⟩ := next_step parts.stack.toSS on next (rowFn_of_mem mem)
      exact .inl (cases_of_next (flow ▸ row_mem mem) dest)

/-- The additional PC pairs in the source selector cannot occur on a selected ordinary step. -/
theorem outsideCases_excluded {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (ord : s.RIP ∉ syscallPCs) (step : Engine.step P s (.run i) = .next u es) :
    outsideCases s.RIP.toNat u.RIP.toNat = false := by
  cases mask : outsideCases s.RIP.toNat u.RIP.toNat with
  | false => rfl
  | true =>
    simp only [outsideCases,Bool.and_eq_true] at mask
    obtain ⟨⟨gate,noOrd⟩,noRet⟩ := mask
    rcases incomingCases_of_source inv src on ord gate step with ordinary | ⟨ret,_,returning⟩
    · simp [ordinary] at noOrd
    · simp [retOpcode_iff.mpr ret,returning] at noRet

end ProvableZdr.Gate.Proof.Pid1Prov
