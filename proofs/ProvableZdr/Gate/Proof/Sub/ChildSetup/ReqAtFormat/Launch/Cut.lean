import ProvableZdr.Gate.Census.LiveCryptoDF
import ProvableZdr.Gate.Proof.Sub.Kept.InCall
import ProvableZdr.Gate.Proof.Sub.SealSite.SealWindow
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Quiet

/-! # The call behind a certified GCM return, and its quiet interval

Source-local copy of `openCut` (`OpenReturnCut.lean`, above the history induction).
From PID 1's step out of a live crypto call to the return address `retPc`, it recovers the call
edge, the invariant and the source facts at the call, the caller's chain, and that the return is
the call's first. Instead of carrying one phase across the interval, it states what that needs:
PID 1 completes no system call on the call edge, inside the routine, or on the return edge.

The machine invariant of the states inside the routine comes from the source facts
(`SourceFacts.prefixMachine`), where the original uses the global `Invariant.prefixMachineInv`. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs
open CallSetup Census WriteCensus CryptoBridge Sub.Kept Sub.SealSite

local instance cutBindings : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
set_option maxRecDepth 100000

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

/-- Copy of `Pid1Entries.Weights.soloQuiet`: an edge from a state where PID 1 runs in user mode
completes no PID-1 call. -/
theorem soloQuiet {e : Edge} (mi : MachineInv e.before) (solo : CryptoBridge.Solo pid1 e.before) :
    QuietEdge e := by
  intro c call pid
  obtain ⟨task, entry, _, found, carries, _⟩ := call_site_of_machine mi call pid
  obtain ⟨t, ft, user⟩ := solo.user
  cases Option.some.inj (found.symm.trans ft)
  rw [user] at carries
  rcases carries with nope | ⟨_,nope⟩ | ⟨_,nope⟩ <;> contradiction

/-- Copy of `Pid1Entries.openCut`, from the source facts, with the quiet edges of the call's
interval in the conclusion. -/
theorem openCut {callPc retPc : Nat} {chain : List Nat}
    (sites : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 = retPc → row.1 = callPc ∧ row.2.1 = 0x30001240)
    (gate : 0x400000 ≤ retPc ∧ retPc < 0x407000) (notStop : callPc ≠ 0x400083)
    (lengthFive : gateCallLength callPc = some 5)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (external : Control.LiveCrypto h s)
    (selected : s.external.current = some pid1) (step : Engine.step P s (.run i) = .next u es)
    (pc : u.RIP.toNat = retPc) (chainH : callPc :: chain <+: callSites h) :
    ∃ (pre : List Edge) (call : Edge) (post : List Edge) (cursor : Cursor),
      h ++ [⟨s,.run i,u,es⟩] = pre ++ call :: post ∧
      Invariant installed pre call.before cursor ∧ SourceFacts pre call.before ∧
      CryptoCall .aesGcm call retPc ∧ call.before.RIP.toNat = callPc ∧
      chain <+: callSites pre ∧
      (∀ e ∈ post, ¬ (ParentUser e.before ∧ e.before.RIP.toNat = retPc ∧
        reg e.before .rsp = reg call.before .rsp)) ∧
      (ParentUser u ∧ u.RIP.toNat = retPc ∧ reg u .rsp = reg call.before .rsp) ∧
      ∀ y ∈ call :: post, QuietEdge y := by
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
  have retPC : ret = retPc := c.returnPC.symm.trans ((congrArg BitVec.toNat done.pc).symm.trans pc)
  subst ret
  obtain ⟨caller,callee⟩ := sites _ issued.call rfl
  have callAES : CryptoCall .aesGcm call retPc := ⟨issued.run,issued.events,issued.call,
    ⟨.openGcm,rfl,callee⟩,issued.saved,issued.stack⟩
  obtain ⟨old,atCall⟩ := inv.prefix pre.length call (by simp [split])
  rw [split, show (pre ++ call :: xs).take pre.length = pre by simp] at atCall
  -- Every intervening source belongs to this certified invocation.
  have window : ∀ x ∈ xs, Sub.SealSite.InWindow x.before := by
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
        c c.path c.entry solo0 ready0 event0 (Sub.SealSite.edges_upto suf edges) notRet1
    refine ⟨solo, ?_⟩
    obtain ⟨bytes, hsite, _⟩ := c.formBytes (c.cert.covered live' solo.current)
    have hrip : r'.RIP = x.before.RIP := (c.active live' solo.current).1.rip
    rw [← hrip]
    exact Census.LiveCryptoDF.crypto_site_not_reached im hsite
  let avoids (k : KernelState) := k.external.current = some pid1 →
    ¬ (k.RIP = c.boundary.rip ∧ k.regValue .rsp = c.boundary.rsp)
  have preStates := before_each (P := avoids) edges (c.inside c.entry) inside
  have off {k} (skip : avoids k) :
      ¬ (ParentUser k ∧ k.RIP.toNat = retPc ∧ reg k .rsp = reg call.before .rsp) := by
    rintro ⟨active,ip,sp⟩
    exact skip active.1 ⟨BitVec.toNat_inj.mp (ip.trans c.returnPC.symm),
      (BitVec.toNat_inj.mp sp).trans c.returnSP.symm⟩
  have first : ∀ z ∈ xs ++ [⟨s,.run i,u,es⟩], ¬ (ParentUser z.before ∧ z.before.RIP.toNat = retPc ∧
      reg z.before .rsp = reg call.before .rsp) := by
    intro z hz
    rcases List.mem_append.mp hz with old | last
    · exact off (preStates z old)
    · obtain rfl := List.mem_singleton.mp last
      exact off (c.inside live)
  have returned := And.intro user (And.intro pc (congrArg BitVec.toNat (done.sp.trans c.returnSP)))
  obtain ⟨solo0, ready0, event0⟩ := (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
    ProvableZdr.Gate.Proof.Census.LiveCryptoDF.cryptoCall_after_state) atCall issued
  obtain ⟨_, _, _, keepStack, _⟩ := (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
    ProvableZdr.Gate.Proof.Census.LiveCryptoDF.liveCrypto_suffix_state) c c.path c.entry solo0 ready0 event0 edges inside
  have push : stackChange call = .push ⟨call,5⟩ := by
    obtain ⟨j, choice, ordinary⟩ := issued.run
    have noEvents := issued.events
    have source := cryptoCall_selected issued
    cases call with
    | mk a d b events =>
      dsimp only at choice noEvents source caller ordinary
      subst d; subst events
      unfold stackChange
      simp [source, ordinary, show a.RIP.toNat ≠ 0x400083 by omega,
        show gateCallLength a.RIP.toNat = some 5 by rw [caller]; exact lengthFive]
  have stkh : callStack h = ⟨call,5⟩ :: callStack pre := by
    rw [split, ← List.singleton_append, ← List.append_assoc,
      (privconst% ProvableZdr.Gate.Census.LiveCryptoDF ProvableZdr.Gate.Proof.Census.LiveCryptoDF.callStack_append_keep)
        _ xs keepStack, callStack_snoc, push]; rfl
  have ch : chain <+: callSites pre := by
    simp only [callSites, stkh, List.map_cons, List.cons_prefix_cons] at chainH
    exact chainH.2
  have full : h ++ [⟨s,.run i,u,es⟩] = pre ++ call :: (xs ++ [⟨s,.run i,u,es⟩]) := by rw [split]; simp
  have quiet : ∀ y ∈ call :: (xs ++ [⟨s,.run i,u,es⟩]), QuietEdge y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · obtain ⟨n,dec,_⟩ := callAES.run
      exact fun c call _ => (no_call_of_run dec call).elim
    rcases List.mem_append.mp mem with mem | last
    · exact soloQuiet (src.prefixMachine y
        (split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem))) (window y mem).solo
    · obtain rfl := List.mem_singleton.mp last
      exact fun c call _ => (no_call_of_run rfl call).elim
  exact ⟨pre, call, _, old, full, atCall, src_prefix src split, callAES, caller, ch, first, returned,
    quiet⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
