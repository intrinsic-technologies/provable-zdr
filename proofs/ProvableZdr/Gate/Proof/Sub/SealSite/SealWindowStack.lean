import ProvableZdr.Gate.Proof.Sub.SealSite.SealWindow

/-! # The reply AES call's frame on the call stack

`seal_origin_window_stack_on` is `seal_origin_window_on` (`SealWindow.lean`, a copy of its proof)
with one more conjunct: the call stack of the history is the CALL's frame `⟨call, 5⟩` over the
call stack before the CALL. It comes from the same live-crypto witness, through
`LiveCryptoDF.liveCrypto_suffix_state`'s kept suffix and `callStack_append_keep` (as in
`Kept.crypto_step`). A separate file keeps `SealWindow.lean`, which `SendKept.lean` and the history
induction import, unchanged. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUserProofs.Bridge Contracts.Reply

/-- The post-state of each edge is the pre-state of the next one. (a copy of `SealOrigin`'s private
`before_each`.) -/
private theorem before_each {P : KernelState → Prop} {s xs t}
    (path : CryptoBridge.Edges pid1 (fun _ _ _ => True) s xs t)
    (start : P s) (after : ∀ z ∈ xs, P z.after) : ∀ z ∈ xs, P z.before := by
  induction path with
  | nil => simp
  | cons _ _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | tail
    · exact start
    · exact ih (after _ List.mem_cons_self) (fun e mem => after e (List.mem_cons_of_mem _ mem)) z tail

/-- `seal_origin_window_on` (a copy of its proof) with the CALL's frame on top of the call stack:
the history's call stack is the CALL's frame over the call stack of the history before it. -/
theorem seal_origin_window_stack_on {h s w i u es}
    (inv : Invariant installed h s w) (external : Control.LiveCrypto h s)
    (selected : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es)
    (pc : u.RIP.toNat = 0x4065a4)
    (seals : Crypto.AtCallOn h Crypto.sealOp) :
    ∃ pre call inside args, h = pre ++ call :: inside ∧
      ReturnedSeal call (inside ++ [⟨s,.run i,u,es⟩]) u args ∧ (∀ x ∈ inside, InWindow x.before) ∧
      CallSetup.callStack h = ⟨call, 5⟩ :: CallSetup.callStack pre := by
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
  obtain ⟨pre,call,xs,im,ret,split,issued,c,edges,inside,r,n,path,live⟩ := external
  have form := c.cert.covered live selected
  have done : CryptoBridge.Done pid1 c.boundary c.watch c.final u := by
    cases path with
    | next first rest =>
      obtain ⟨z,ordinary,next⟩ := c.cert.advance live selected form first i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
      have current := ((c.ownFrame live ordinary).tables.project KernelData.current (fun _ _ => rfl)).trans selected
      have here := (c.active next current).1.rip
      obtain ⟨bytes,site,_⟩ := c.formBytes (c.cert.covered next current)
      have ranges : im.text.base + im.text.lengths.size ≤ 0x400000 ∨ 0x408000 ≤ im.text.base := by
        cases im <;> decide +kernel
      obtain ⟨off,bound,location,_,_⟩ := site
      rw [here] at location
      change u.RIP.toNat = im.text.base + off at location
      rw [pc] at location
      omega
    | last lastStep =>
      obtain ⟨z,ordinary,done⟩ := c.cert.finish live selected form lastStep i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
      exact done
  obtain ⟨ref,_⟩ := done.user
  have user : ParentUser u := ⟨ref.selected,by rw [← Option.some_get ref.present]; exact ref.user⟩
  have retPC : ret = 0x4065a4 := c.returnPC.symm.trans ((congrArg BitVec.toNat done.pc).symm.trans pc)
  subst ret
  have sites : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 = 0x4065a4 →
      row.1 = ReleasePC.replyAES ∧ row.2.1 = 0x30001380 := by decide +kernel
  obtain ⟨caller,callee⟩ := sites _ issued.call rfl
  have callAES : CryptoCall .aesGcm call 0x4065a4 := ⟨issued.run,issued.events,issued.call,
    ⟨.sealGcm,rfl,callee⟩,issued.saved,issued.stack⟩
  obtain ⟨old,atCall⟩ := inv.prefix pre.length call (by simp [split])
  rw [split, show (pre ++ call :: xs).take pre.length = pre by simp] at atCall
  -- the window
  have window : ∀ x ∈ xs, InWindow x.before := by
    intro x mem
    obtain ⟨suf, rest, eq⟩ := List.append_of_mem mem
    rw [eq] at edges
    obtain ⟨solo0, ready0, event0⟩ :=
      (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
        ProvableZdr.Gate.Proof.Census.LiveCryptoDF.cryptoCall_after_state) atCall issued
    have notRet1 : ∀ edge ∈ suf, edge.after.external.current = some pid1 →
        ¬ (edge.after.RIP = c.boundary.rip ∧ edge.after.regValue .rsp = c.boundary.rsp) :=
      fun edge m => inside edge (by rw [eq]; exact List.mem_append_left _ m)
    obtain ⟨solo, _, _, _, r', m', _, live'⟩ :=
      (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
        ProvableZdr.Gate.Proof.Census.LiveCryptoDF.liveCrypto_suffix_state)
        c c.path c.entry solo0 ready0 event0 (edges_upto suf edges) notRet1
    refine ⟨solo, ?_⟩
    obtain ⟨bytes, hsite, _⟩ := c.formBytes (c.cert.covered live' solo.current)
    have hrip : r'.RIP = x.before.RIP := (c.active live' solo.current).1.rip
    rw [← hrip]
    exact Census.LiveCryptoDF.crypto_site_not_reached im hsite
  have stack := (CallSetup.call_stack atCall.endpoint.refined.machine callAES).2
  have addr : call.before.RIP = 0x40659f := BitVec.toNat_inj.mp caller
  rw [ite_eq_left addr] at stack
  have slot : reg call.after .rsp = 0x4479a8 := stack
  change call.before.RIP.toNat = ReleasePC.replyAES at caller
  -- the CALL's frame is the top live frame (as `Kept.crypto_step`)
  have stackH : CallSetup.callStack h = ⟨call, 5⟩ :: CallSetup.callStack pre := by
    obtain ⟨solo0, ready0, event0⟩ :=
      (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
        ProvableZdr.Gate.Proof.Census.LiveCryptoDF.cryptoCall_after_state) atCall issued
    obtain ⟨_, _, _, keepSuffix, -⟩ :=
      (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
        ProvableZdr.Gate.Proof.Census.LiveCryptoDF.liveCrypto_suffix_state)
        c c.path c.entry solo0 ready0 event0 edges inside
    have push : CallSetup.stackChange call = .push ⟨call, 5⟩ := by
      have ne83 : call.before.RIP.toNat ≠ 0x400083 := by rw [caller]; decide
      have len5 : CallSetup.gateCallLength call.before.RIP.toNat = some 5 := by
        rw [caller]; decide +kernel
      obtain ⟨inputs, dec, ord⟩ := issued.run
      have selC : Control.selected call.before := by
        obtain ⟨ref, _, _⟩ := ord
        exact ⟨ref.selected, by rw [← Option.some_get ref.present]; exact ref.user⟩
      obtain ⟨cb, cd, ca, ces⟩ := call
      dsimp only at dec ord ne83 len5 selC
      subst dec
      unfold CallSetup.stackChange
      simp [selC, ord, ne83, len5]
    rw [split, show pre ++ call :: xs = (pre ++ [call]) ++ xs by simp,
      (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
        ProvableZdr.Gate.Proof.Census.LiveCryptoDF.callStack_append_keep) _ xs keepSuffix,
      CallSetup.callStack_snoc, push]
    rfl
  have site : call.before.RIP.toNat ∈ Crypto.sealOp.sites := by rw [caller]; decide
  have args := (seals.1 split atCall.reached atCall site callAES callee).2.1
  obtain ⟨a,seen⟩ := args
  let avoids (k : KernelState) := k.external.current = some pid1 →
    ¬ (k.RIP = c.boundary.rip ∧ k.regValue .rsp = c.boundary.rsp)
  have preStates := before_each (P := avoids) edges (c.inside c.entry) inside
  have off {k} (skip : avoids k) :
      ¬ (ParentUser k ∧ k.RIP.toNat = 0x4065a4 ∧ reg k .rsp = reg call.before .rsp) := by
    rintro ⟨active,ip,sp⟩
    exact skip active.1 ⟨BitVec.toNat_inj.mp (ip.trans c.returnPC.symm),
      (BitVec.toNat_inj.mp sp).trans c.returnSP.symm⟩
  refine ⟨pre,call,xs,a,split,⟨caller,callAES,callee,slot,?_,seen,?_,user,pc,?_⟩,window,stackH⟩
  · have word := issued.saved
    change memory call.after pid1 (reg call.after .rsp) 8 = _ at word
    rwa [slot] at word
  · intro z hz
    rcases List.mem_append.mp hz with prior | last
    · exact off (preStates z prior)
    · obtain rfl := List.mem_singleton.mp last
      exact off (c.inside live)
  · exact congrArg BitVec.toNat (done.sp.trans c.returnSP)

end ProvableZdr.Gate.Proof.Sub.SealSite
