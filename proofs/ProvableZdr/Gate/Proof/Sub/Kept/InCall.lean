import ProvableZdr.Gate.Proof.Sub.Kept.Edge

/-! # Inside a live crypto call

`liveCrypto_window`: a live crypto call (`Control.LiveCrypto h s`) has a witness call edge `e` that
is the top live frame of `h`, and at the source of every edge after `e` at which PID 1 is
current, PID 1 is outside the measured gate text (its PC is not a release PC). The window is the
witness's own suffix: `LiveCryptoDF.liveCrypto_suffix_state` applies to each of its prefixes.
The first half is `Edge.crypto_step`'s. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Sub.Kept

/-- A prefix of a run of `CryptoBridge.Edges`. -/
theorem edges_upto {tid : Tid} {allow : KernelState → Decision → KernelState → Prop} :
    ∀ (pre : List Edge) {k : KernelState} {x : Edge} {rest : List Edge} {v : KernelState},
      CryptoBridge.Edges tid allow k (pre ++ x :: rest) v → CryptoBridge.Edges tid allow k pre x.before
  | [], _, _, _, _, run => by cases run; exact .nil
  | y :: pre, _, _, _, _, run => by
    cases run with
    | cons step allow tail => exact .cons step allow (edges_upto pre tail)

/-- The window of a live crypto call: its call edge is the top live frame, and PID 1 is outside
the release PCs wherever it is current after the call. -/
theorem liveCrypto_window {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (liveC : Control.LiveCrypto h s) :
    ∃ pre e suffix im ret, h = pre ++ e :: suffix ∧ CryptoCall im e ret ∧
      callStack h = ⟨e, 5⟩ :: callStack pre ∧
      ∀ suf x rest, suffix = suf ++ x :: rest → x.before.external.current = some pid1 →
        ReleasePC.reached x.before.RIP.toNat = false := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  obtain ⟨pre, e, suffix, im, ret, hsplit, call, c, edges, notRet, r, n, path, hlive⟩ := liveC
  have hget : h[pre.length]? = some e := by rw [hsplit]; simp
  obtain ⟨prior, invPre⟩ := inv.prefix pre.length e hget
  rw [hsplit, List.take_left] at invPre
  obtain ⟨hsolo0, hready0, hevent0⟩ :=
    (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
      ProvableZdr.Gate.Proof.Census.LiveCryptoDF.cryptoCall_after_state) invPre call
  obtain ⟨_, _, _, hkeepSuffix, -⟩ :=
    (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
      ProvableZdr.Gate.Proof.Census.LiveCryptoDF.liveCrypto_suffix_state)
      c c.path c.entry hsolo0 hready0 hevent0 edges notRet
  have row := of_decide_eq_true (List.all_eq_true.mp cryptoCalls_rows _ call.call)
  obtain ⟨loE, hiE, ne83E, _, len5E, _⟩ := row
  dsimp only at loE hiE ne83E len5E
  have hscE : stackChange e = .push ⟨e, 5⟩ := by
    obtain ⟨inputsE, hdecE, ordE⟩ := call.run
    have hevE := call.events
    rcases e with ⟨eb, ed, ea, ees⟩
    dsimp only at hdecE hevE ordE loE hiE ne83E len5E
    subst hdecE hevE
    have selE : Control.selected eb := by
      obtain ⟨refE, _, _⟩ := ordE
      exact ⟨refE.selected, by rw [TaskAt.lookup refE.toTaskAt]; exact refE.user⟩
    unfold CallSetup.stackChange
    simp [selE, ordE, ne83E, len5E]
  have hcsH : callStack h = ⟨e, 5⟩ :: callStack pre := by
    have h1 : h = (pre ++ [e]) ++ suffix := by simpa [List.append_assoc] using hsplit
    rw [h1, (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
        ProvableZdr.Gate.Proof.Census.LiveCryptoDF.callStack_append_keep) _ suffix hkeepSuffix,
      CallSetup.callStack_snoc, hscE]
    rfl
  refine ⟨pre, e, suffix, im, ret, hsplit, call, hcsH, fun suf x rest split hcur => ?_⟩
  subst split
  have edges1 := edges_upto suf edges
  have notRet1 : ∀ edge ∈ suf, edge.after.external.current = some pid1 →
      ¬ (edge.after.RIP = c.boundary.rip ∧ edge.after.regValue .rsp = c.boundary.rsp) :=
    fun edge mem => notRet edge (List.mem_append_left _ mem)
  obtain ⟨_, _, _, _, r', m', _, hlive'⟩ :=
    (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
      ProvableZdr.Gate.Proof.Census.LiveCryptoDF.liveCrypto_suffix_state)
      c c.path c.entry hsolo0 hready0 hevent0 edges1 notRet1
  have hform := c.cert.covered hlive' hcur
  obtain ⟨bytes, hsite, _⟩ := c.formBytes hform
  have hrip : r'.RIP = x.before.RIP := (c.active hlive' hcur).1.rip
  rw [← hrip]
  exact LiveCryptoDF.crypto_site_not_reached im hsite

/-- The call edge of a crypto call made by PID 1 is PID 1's own step from a selected state. -/
theorem cryptoCall_selected {im : CryptoImage} {e : Edge} {ret : Nat} (call : CryptoCall im e ret) :
    Control.selected e.before := by
  obtain ⟨inputsE, _, ordE⟩ := call.run
  obtain ⟨refE, _, _⟩ := ordE
  exact ⟨refE.selected, by rw [TaskAt.lookup refE.toTaskAt]; exact refE.user⟩

end Sub.Kept
end ProvableZdr.Gate.Proof
