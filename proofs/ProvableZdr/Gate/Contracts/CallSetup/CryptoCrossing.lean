import ProvableZdr.Gate.Contracts.CallSetup.DirectCallArrival
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Proof.Crypto.History
import ProvableZdr.Gate.Proof.Crypto.Invocation

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs CryptoBridge Crypto

/-! # Crossing a measured crypto CALL

A direct CALL from gate text to a crypto wrapper is followed, in any longer
reached history, to the first edge back in gate text. That edge starts at the
CALL's continuation with the caller's RSP and the six SysV callee-saved
registers, PID 1 is still alone, and no PID-1 instruction in between runs in
gate text. The two attestation crossings are instances. -/

local instance crossingBindings : X86.Machine.Bindings := Platform.Profile.bindings 0

/-- The gate's text segment. -/
abbrev gateText (p : BitVec 64) : Prop := 0x400000 ≤ p.toNat ∧ p.toNat < 0x407000

private theorem solo_selected {s} (solo : Solo pid1 s) : Control.selected s := by
  obtain ⟨task,found,user⟩ := solo.user
  exact ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩

private theorem live_outside {im e ret} (c : CertifiedInvocation im e ret) {r k}
    (live : c.live r k) (cur : k.external.current = some pid1) : ¬ gateText k.RIP := by
  rintro ⟨lo,hi⟩
  obtain ⟨bytes,site,_⟩ := c.formBytes (c.cert.covered live cur)
  have ip : r.RIP = k.RIP := (c.active live cur).1.rip
  rw [ip] at site
  obtain ⟨i,bound,eqn,_,_⟩ := site
  cases im with
  | p256 =>
    change k.RIP.toNat = 0x100000 + i at eqn
    have : CryptoBridge.p256Text.lengths.size < 0x300000 := by decide +kernel
    change i < CryptoBridge.p256Text.lengths.size at bound
    omega
  | aesGcm => change k.RIP.toNat = 0x30000000 + i at eqn; omega
  | hkdf => change k.RIP.toNat = 0x20000000 + i at eqn; omega

private theorem path_first {s e tail t} (path : DispatcherPath s (e :: tail) t) : e.before = s := by
  cases path; rfl

private theorem path_last {s v edges} (path : DispatcherPath s edges v) :
    (edges = [] ∧ v = s) ∨ ∃ e ∈ edges, e.after = v := by
  induction path with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons s d u es tail v step allowed rest ih =>
    rcases ih with ⟨empty,eq⟩ | ⟨edge,mem,eq⟩
    · exact .inr ⟨_,List.mem_cons_self,eq.symm⟩
    · exact .inr ⟨edge,List.mem_cons_of_mem _ mem,eq⟩

/-- A PID-1 direct CALL in gate text whose encoded target has no gate
instruction starts a crypto invocation: the invariant one edge later holds a
live invocation, and an invocation live across the CALL would have had PID 1
outside gate text at the CALL. -/
theorem crypto_invocation_of_history {pre : List Edge} {c : Edge} {after t w}
    (inv : Invariant installed (pre ++ c :: after) t w) (ran : ∃ i, c.decision = .run i)
    (solo : Solo pid1 c.before) (direct : gateCallLength c.before.RIP.toNat = some 5)
    (far : ∀ target, relativeBranchAt c.before.RIP.toNat = some target → Control.locate target = none)
    (more : after ≠ []) :
    relativeBranchAt c.before.RIP.toNat = some c.after.RIP ∧
      ∃ im ret, CryptoCall im c ret ∧ Nonempty (CertifiedInvocation im c ret) := by
  obtain ⟨i,run⟩ := ran
  obtain ⟨old,archived⟩ := inv.prefix pre.length c (by simp)
  have src : Invariant installed pre c.before old := by simpa using archived
  have m0 := src.endpoint.refined.machine
  have on0 := solo_selected solo
  have stepC : Engine.step P c.before (.run i) = .next c.after c.events := by
    have := (last_segment (e := c) inv.reached).1
    rwa [run] at this
  obtain ⟨row,_,atRow,_⟩ := gateCallSite_of_length direct
  obtain ⟨_,_,_,tables,_⟩ := row.enter m0 on0 atRow stepC
  have solo1 := solo.of_tables tables
  have on1 := solo_selected solo1
  obtain ⟨lo,hi,target⟩ := direct_call_target m0 on0 direct stepC
    (⟨_,Control.activeContext on1.1 on1.2,rfl⟩ : parentAt c.after c.after.RIP)
  refine ⟨target,?_⟩
  obtain ⟨a0,rest,rfl⟩ := List.exists_cons_of_ne_nil more
  have first := path_first (last_segment (e := c) inv.reached).2
  have inv' : Invariant installed ((pre ++ [c]) ++ a0 :: rest) t w := by simpa using inv
  obtain ⟨cursor,snapshot⟩ := inv'.prefix (pre ++ [c]).length a0 (by simp)
  have at1 : Invariant installed (pre ++ [c]) c.after cursor := by
    rw [← first]
    simpa only [List.take_left] using snapshot
  rcases at1.endpoint.refined.machine.control on1 with gate | live
  · obtain ⟨loc,found,_⟩ := gate.location
    rw [far _ target] at found
    contradiction
  · obtain ⟨pre',e,suffix,im,ret,hist,issued,cinv,trace,clear,_,_,_,_⟩ := live
    rcases List.eq_nil_or_concat suffix with rfl | ⟨body,final,rfl⟩
    · obtain ⟨_,same⟩ := List.append_inj' hist rfl
      obtain rfl : c = e := by simpa using same
      exact ⟨im,ret,issued,⟨cinv⟩⟩
    · exfalso
      have hist' : pre ++ [c] = (pre' ++ e :: body) ++ [final] := by simpa using hist
      obtain ⟨_,same⟩ := List.append_inj' hist' rfl
      obtain rfl : c = final := by simpa using same
      rcases interval_with_frame (I := fun _ => True)
        (keeps := fun k _ _ => ¬ gateText k.RIP)
        cinv.cert (fun _ => trivial) (fun _ => trivial)
        (fun live step => live_outside cinv live (by obtain ⟨ref,_,_⟩ := step; exact ref.selected))
        cinv.path cinv.entry trace with ⟨framed,_⟩ | ⟨pre2,post2,u,split,path,returned,_⟩
      · exact (framed c (by simp)).2 i run solo.current ⟨lo,hi⟩
      · rcases path_last path with ⟨_,start⟩ | ⟨x,mem,stop⟩
        · subst start
          exact cinv.inside cinv.entry returned.selected ⟨returned.pc,returned.sp⟩
        · subst stop
          exact clear x (by rw [split]; exact List.mem_append_left _ mem) returned.selected
            ⟨returned.pc,returned.sp⟩

end ProvableZdr.Gate.Proof.CallSetup
