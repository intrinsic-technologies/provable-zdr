import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Contracts.CallSetup.CensusPath
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess CryptoBridge Census

/-- Away from gate text a solo process either stays in its crypto invocation or
pops its caller's frame on the hardware return. Other decisions preserve the view. -/
private theorem cryptoFrameStep {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (solo : Solo pid1 e.before) (off : ReleasePC.reached e.before.RIP.toNat = false)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    (stackChange e = .keep ∧ Solo pid1 e.after ∧ ReleasePC.reached e.after.RIP.toNat = false) ∨
      stackChange e = .pop := by
  obtain ⟨s,d,u,es⟩ := e
  by_cases own : ∃ i, d = .run i
  · obtain ⟨i,rfl⟩ := own
    have sel := Receive.selected_of_solo solo
    have live : Control.LiveCrypto h s := (inv.endpoint.refined.machine.control sel).resolve_left
      (fun gate => Bool.noConfusion (off.symm.trans (gate_reached_of_gateInstruction gate)))
    have tables := (LiveCryptoDF.liveCrypto_step_core inv live sel step).2.2.1
    obtain ⟨_,_,_,inside | returned⟩ := LiveCryptoDF.liveCrypto_step_stack inv live sel step
    · exact .inl ⟨inside.2.2,solo.of_tables tables,inside.1⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pop⟩ := returned
      exact .inr pop
  · obtain view | no := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i,eq⟩) step
    · have same : u.RIP = s.RIP := (congrArg (fun x : KernelState => x.RIP) view.cpu).trans rfl
      exact .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i,eq⟩),view.solo solo,same ▸ off⟩
    · exact no.elim

/-- If a helper preserves a property until it returns and never pushes a frame,
every live prefix of the helper has that property and no younger frames. -/
theorem field_in_leaf_frame (S : KernelState → Prop)
    (advance : ∀ {h w} {e : Edge}, Invariant installed h e.before w → S e.before →
      Engine.step P e.before e.decision = .next e.after e.events →
      (stackChange e = .keep ∧ S e.after) ∨ stackChange e = .pop)
    {pre body : List Edge} {above : List CallFrame} {start s w}
    (initial : S start) (interval : FrameInterval body above) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) : above = [] ∧ S s := by
  have last {past : List Edge} {e : Edge} {front : List CallFrame}
      (ih : ∀ {t v}, DispatcherPath start past t → Invariant installed (pre ++ past) t v →
        front = [] ∧ S t)
      {endState cursor} (whole : DispatcherPath start (past ++ [e]) endState)
      (full : Invariant installed (pre ++ (past ++ [e])) endState cursor) :
      front = [] ∧ ((stackChange e = .keep ∧ S endState) ∨
        stackChange e = .pop) := by
    rw [← List.append_assoc] at full
    obtain ⟨v,arch⟩ := full.prefix (pre ++ past).length e (by simp)
    have prior : Invariant installed (pre ++ past) e.before v := by simpa only [List.take_left] using arch
    obtain ⟨mid,earlier,tail⟩ := Receive.dispatcher_path_split whole
    cases tail with
    | cons run _ rest =>
      cases rest
      obtain ⟨empty,old⟩ := ih earlier prior
      exact ⟨empty,advance prior old run⟩
  induction interval generalizing s w with
  | start =>
    cases path
    exact ⟨rfl,initial⟩
  | keep earlier kept ih =>
    obtain ⟨empty,⟨_,live⟩ | pop⟩ := last (fun p a => ih p a) path inv
    · exact ⟨empty,live⟩
    · simp [kept] at pop
  | push earlier pushed ih =>
    obtain ⟨_,⟨kept,_⟩ | pop⟩ := last (fun p a => ih p a) path inv <;> simp_all
  | pop earlier popped ih =>
    obtain ⟨empty,_⟩ := last (fun p a => ih p a) path inv
    contradiction

/-- A still-live frame entered in crypto text cannot have crossed back to a
gate instruction. Crossing that boundary would have popped the frame. -/
theorem cryptoFrameInterval {pre body : List Edge} {above : List CallFrame} {start s w}
    (solo : Solo pid1 start) (off : ReleasePC.reached start.RIP.toNat = false)
    (interval : FrameInterval body above) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) :
    above = [] ∧ Solo pid1 s ∧ ReleasePC.reached s.RIP.toNat = false :=
  field_in_leaf_frame (fun t => Solo pid1 t ∧ ReleasePC.reached t.RIP.toNat = false)
    (fun prior ⟨old,addr⟩ step => cryptoFrameStep prior old addr step) ⟨solo,off⟩ interval path inv

/-- A RET from gate text cannot use the continuation of a direct CALL into a
crypto image. While its frame is on the stack the machine is still outside gate text. -/
theorem gateRet_not_cryptoContinuation {h s w i u es target f older} {pc dst : BitVec 64}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (ret : Pid1Phase.RetSuccessor s) (run : Engine.step P s (.run i) = .next u es)
    (arrived : parentAt u target) (head : callStack h = f :: older)
    (top : stackPtr s = f.slot) (saved : SlotSaved s f)
    (loc : previousStart target.toNat = some pc.toNat) (len : gateCallLength pc.toNat = some 5)
    (dest : relativeBranchAt pc.toNat = some dst) (outside : ReleasePC.reached dst.toNat = false)
    (noChild : ¬ ChildWindow pc.toNat) : False := by
  obtain ⟨lo,hi,opcode⟩ := ret
  obtain ⟨pre,body,c,j,split,_,interval,prior,decision,active,_,src,_⟩ :=
    ret_origin_of_slot inv sel lo hi opcode run arrived head saved top
  have ip : f.edge.before.RIP = pc := BitVec.toNat_inj.mp (Option.some.inj (src.symm.trans loc))
  have full : Invariant installed (pre ++ f.edge :: body) s w := split ▸ inv
  obtain ⟨step,path⟩ := last_segment full.reached
  rw [decision] at step
  obtain ⟨_,_,_,targetPC,tables,_⟩ := Receive.direct_call_exec prior.endpoint.refined.machine active
    (ip ▸ len) (ip ▸ dest) step
  have solo := (dispatcher_solo prior.endpoint active (ip ▸ noChild)).of_tables tables
  have outside' := cryptoFrameInterval (pre := pre ++ [f.edge]) solo (targetPC ▸ outside) interval path
    (by simpa [List.append_assoc] using full)
  have gate := gate_reached_of_gateInstruction (inv.endpoint.refined.machine.gateAt sel lo hi)
  exact Bool.noConfusion (outside'.2.2.symm.trans gate)

end ProvableZdr.Gate.Proof.CallSetup
