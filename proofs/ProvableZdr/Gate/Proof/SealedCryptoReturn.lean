import ProvableZdr.Gate.Contracts.CallSetup.CryptoCrossing
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.Wire.WriteRegionTransfers

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86.Machine X86Proofs
open CallSetup CryptoBridge Contracts.Wire

local instance : Bindings := Platform.Profile.bindings 0

private theorem outside {im e ret r k} (v : CertifiedInvocation im e ret) (live : v.live r k)
    (sel : k.external.current = some pid1) : ReleasePC.reached k.RIP.toNat = false := by
  cases hr : ReleasePC.reached k.RIP.toNat with
  | false => rfl
  | true =>
    obtain ⟨lo,hi⟩ := Receive.reached_bounds hr
    obtain ⟨_,⟨idx,bound,ip,_,_⟩,_⟩ := v.formBytes (v.cert.covered live sel)
    rw [(v.active live sel).1.rip] at ip
    cases im with
    | p256 =>
      change k.RIP.toNat = 0x100000 + idx at ip
      change idx < CryptoBridge.p256Text.lengths.size at bound
      have : CryptoBridge.p256Text.lengths.size < 0x300000 := by decide +kernel
      omega
    | aesGcm => change k.RIP.toNat = 0x30000000 + idx at ip; omega
    | hkdf => change k.RIP.toNat = 0x20000000 + idx at ip; omega

expose_eqn ProvableZdr.Gate.Contracts.CallSetup.CallStack ProvableZdr.Gate.Proof.CallSetup.returnsToCaller as sealed_return_test

private theorem live_stack_change {s i u} (ordinary : Ordinary pid1 s i u) (sel : Control.selected s)
    (off : ReleasePC.reached s.RIP.toNat = false) :
    stackChange ⟨s,.run i,u,[]⟩ = if ReleasePC.reached u.RIP.toNat then .pop else .keep := by
  have ne : s.RIP.toNat ≠ 0x400083 := by
    intro h
    rw [h,show ReleasePC.reached 0x400083 = true by decide +kernel] at off
    contradiction
  have noCall : gateCallLength s.RIP.toNat = none := by
    simp [gateCallLength,off,guard,failure,Alternative.failure]
  simp [stackChange,sel,ordinary,ne,noCall,sealed_return_test,off]

/-- A selected gate opcode after a certified crypto entry forces a real
return. The intervening instructions leave the gate call stack unchanged
until that return pops exactly the recorded CALL. -/
private theorem to_gate {im e ret r n k edges last} (c : CertifiedInvocation im e ret)
    (ram : Path c.boundary n r c.final) (live : c.live r k)
    (solo : Solo pid1 k) (path : DispatcherPath k edges last)
    (gate : ReleasePC.reached last.RIP.toNat = true) (retGate : ReleasePC.reached ret = true)
    (endSel : Control.selected last) :
    ∃ mid i s u tail, edges = mid ++ (⟨s,.run i,u,[]⟩ : Edge) :: tail ∧
      (∀ x ∈ mid, stackChange x = .keep) ∧ stackChange ⟨s,.run i,u,[]⟩ = .pop ∧
      u.RIP.toNat = ret ∧ Solo pid1 u ∧ DispatcherPath u tail last := by
  induction path generalizing r n with
  | nil => exact Bool.noConfusion ((outside c live endSel.1).symm.trans gate)
  | @cons k d u es tail last step permit rest ih =>
    have sel : Control.selected k := by
      obtain ⟨t,found,user⟩ := solo.user
      exact ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
    have off := outside c live sel.1
    have more {r' n'} (ram' : Path c.boundary n' r' c.final) (live' : c.live r' u) (solo' : Solo pid1 u)
        (keep : stackChange ⟨k,d,u,es⟩ = .keep) :
        ∃ mid i s u' lastPart, (⟨k,d,u,es⟩ : Edge) :: tail = mid ++ (⟨s,.run i,u',[]⟩ : Edge) :: lastPart ∧
          (∀ x ∈ mid, stackChange x = .keep) ∧ stackChange ⟨s,.run i,u',[]⟩ = .pop ∧
          u'.RIP.toNat = ret ∧ Solo pid1 u' ∧ DispatcherPath u' lastPart last := by
      obtain ⟨mid,i,s,after,lastPart,split,kept,pop,retPC,alone,finalPath⟩ := ih ram' live' solo' gate endSel
      exact ⟨⟨k,d,u,es⟩ :: mid,i,s,after,lastPart,congrArg (_ :: ·) split,
        by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro keep kept,pop,retPC,alone,finalPath⟩
    by_cases own : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := own
      have form := c.cert.covered live sel.1
      cases ram with
      | next front later =>
        obtain ⟨z,ord,next⟩ := c.cert.advance live sel.1 form front i
        obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
        have alone := solo.of_tables (c.ownFrame live ord).tables
        exact more later next alone (by rw [live_stack_change ord sel off,outside c next alone.current]; rfl)
      | last final =>
        obtain ⟨z,ord,done⟩ := c.cert.finish live sel.1 form final i
        obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
        have rip := (congrArg BitVec.toNat done.pc).trans c.returnPC
        exact ⟨[],i,k,u,tail,rfl,by simp,by rw [live_stack_change ord sel off,rip,retGate]; rfl,
          rip,solo.of_tables (c.ownFrame live ord).tables,rest⟩
    · have other : Other pid1 k d := fun i eq _ => own ⟨i,eq⟩
      have same := (solo.interleaving (fun _ _ => False) other step).elim id False.elim
      exact more ram (c.cert.frame live other step (permit other)) (same.solo solo)
        (stackChange_of_nonrun (fun i eq => own ⟨i,eq⟩))

private theorem append_keeps (pre mid : List Edge) (kept : ∀ x ∈ mid, stackChange x = .keep) :
    callStack (pre ++ mid) = callStack pre := by
  induction mid generalizing pre with
  | nil => simp
  | cons x xs ih =>
    rw [show pre ++ x :: xs = (pre ++ [x]) ++ xs by simp,ih _ (fun e m => kept e (List.mem_cons_of_mem _ m)),
      callStack_snoc,kept x List.mem_cons_self]
    rfl

/-- Starting at either measured seal CALL, a later PID-1 gate instruction
must follow the matching AES return. Its CALL frame is gone and each outer
dispatcher frame is exactly the one present before the CALL. -/
theorem sealed_crypto_return (reply : Bool) {pre s i entered events body last w}
    (inv : Invariant installed (pre ++ (⟨s,.run i,entered,events⟩ : Edge) :: body) last w)
    (atCall : s.RIP = if reply then 0x40659f else 0x401319)
    (sel : Control.selected s) (endSel : Control.selected last) (gate : ReleasePC.reached last.RIP.toNat = true) :
    ∃ mid j cpu u tail, body = mid ++ (⟨cpu,.run j,u,[]⟩ : Edge) :: tail ∧
      u.RIP = (if reply then 0x4065a4 else 0x40131e) ∧
      callStack ((pre ++ (⟨s,.run i,entered,events⟩ : Edge) :: mid) ++ [⟨cpu,.run j,u,[]⟩]) = callStack pre ∧
      Solo pid1 u ∧ DispatcherPath u tail last := by
  let e := Edge.mk s (.run i) entered events
  obtain ⟨w0,archive⟩ := inv.prefix pre.length e (by simp [e])
  have src : Invariant installed pre s w0 := by simpa [e] using archive
  obtain ⟨ran,trace⟩ := last_segment (e := e) inv.reached
  have direct : gateCallLength s.RIP.toNat = some 5 := by rw [atCall]; cases reply <;> decide +kernel
  have dest : relativeBranchAt s.RIP.toNat = some (0x30001380 : BitVec 64) := by
    rw [atCall]; cases reply <;> decide +kernel
  have row : (s.RIP.toNat, 0x30001380, (if reply then 0x4065a4 else 0x40131e)) ∈ ReleasePC.cryptoCalls := by
    rw [atCall]; cases reply <;> decide +kernel
  have domain := src.endpoint.refined.lifetime.atCall sel.1 sel.2 row
  obtain ⟨t,found,user⟩ := (Option.any_eq_true _ _).mp sel.2
  have solo : Solo pid1 s := ⟨sel.1,⟨t,found,by cases ph : t.phase <;> simp_all [Task.Phase.isUser]⟩,
    domain.onlyTask,domain.noExternalZombie src.endpoint.pid1Process⟩
  have off : ReleasePC.reached (0x30001380 : BitVec 64).toNat = false := by decide +kernel
  have more : body ≠ [] := by
    rintro rfl
    cases trace
    obtain ⟨_,target,_⟩ := direct_site_call src sel direct ran
    change ReleasePC.reached e.after.RIP.toNat = true at gate
    rw [Option.some.inj (target.symm.trans dest),off] at gate
    exact Bool.noConfusion gate
  obtain ⟨_,im,ret,call,⟨cert⟩⟩ := crypto_invocation_of_history (c := e) inv ⟨i,rfl⟩ solo direct (by
    intro target hit
    rw [Option.some.inj (hit.symm.trans dest)]
    unfold Control.locate
    rw [off]
    rfl) more
  have retPC : ret = if reply then 0x4065a4 else 0x40131e := by
    have listed := call.call
    change (s.RIP.toNat, entered.RIP.toNat, ret) ∈ ReleasePC.cryptoCalls at listed
    rw [atCall] at listed
    cases reply <;> simp [ReleasePC.cryptoCalls] at listed ⊢ <;> exact listed.2
  have marked : ReleasePC.reached ret = true := by rw [retPC]; cases reply <;> decide +kernel
  obtain ⟨mid,j,cpu,u,tail,split,kept,pop,rip,alone,rest⟩ :=
    to_gate cert cert.path cert.entry (Refined.soloAtCryptoCall src call) trace gate marked endSel
  refine ⟨mid,j,cpu,u,tail,split,?_,?_,alone,rest⟩
  · cases reply <;> exact BitVec.toNat_inj.mp (rip.trans retPC)
  · obtain ⟨_,_,_,_,_,_,stack⟩ := Receive.direct_call_exec (h := pre) src.endpoint.refined.machine sel direct dest ran
    have pushed : (callStack (pre ++ [e])).tail = callStack pre := by rw [stack]; rfl
    change callStack ((pre ++ e :: mid) ++ [⟨cpu,.run j,u,[]⟩]) = callStack pre
    rw [callStack_snoc,pop,show pre ++ e :: mid = (pre ++ [e]) ++ mid by simp,append_keeps _ mid kept]
    exact pushed

end ProvableZdr.Gate.Proof
