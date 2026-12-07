import ProvableZdr.Gate.Proof.Pid1Prov.DecoderArguments
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Rsp

/-! The top-slot offset at a push or pop in Dec::head identifies its stack address once
the outer decoder's CALL is known. The nested Dec::take frame gives its caller's RSP too. -/
namespace ProvableZdr.Gate.Proof.Pid1Prov.Decoder
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept Sub.Pid1Stack

abbrev PastParts (h : List Edge) := ∀ {pre e tail}, h = pre ++ e :: tail → Parts pre e.before

private theorem slotPlusEight {h s w} (inv : Invariant installed h s w)
    (past : PastParts h) {f : CallFrame} (mem : f ∈ callStack h) :
    f.slot.toNat + 8 = (f.edge.before.regValue .rsp).toNat := by
  have hi := (frame_slot_bounds inv (fun cut => (past cut).frames.2.1) mem).2
  change (f.edge.before.regValue .rsp - 8).toNat + 8 ≤ 0x554728 at hi
  change (f.edge.before.regValue .rsp - 8).toNat + 8 = _
  bv_omega

private theorem stackAtCall {h s w} (inv : Invariant installed h s w)
    (past : PastParts h) {f : CallFrame} (mem : f ∈ callStack h) {c sp}
    (pc : f.edge.before.RIP.toNat = c) (row : rspIn c = (sp, sp)) :
    f.slot.toNat + 8 = sp := by
  obtain ⟨_, low, high⟩ := frame_source inv (fun cut => (past cut).frames.2.1) mem
  rw [pc, row] at low high
  exact (slotPlusEight inv past mem).trans (Nat.le_antisymm high low)

/-- RSP is the caller's stack pointer minus the return word and the current frame depth. -/
theorem rspAtCaller {h s w c sp d} (inv : Invariant installed h s w)
    (parts : Parts h s) (past : PastParts h) (on : Control.selected s)
    (chain : [c] <+: callSites h) (bounds : rspIn c = (sp, sp))
    (depth : topSpec s.RIP.toNat = .offs [d]) :
    (s.regValue .rsp).toNat + d + 8 = sp := by
  have top := parts.frames.2.2.1.visible _ (Control.activeContext on.1 on.2)
  change TopAt (topSpec s.RIP.toNat) (callStack h) (s.regValue .rsp).toNat at top
  rw [depth] at top
  obtain ⟨f,tail,stack,off,member,slot⟩ := top
  obtain rfl := List.mem_singleton.mp member
  have present : f ∈ callStack h := stack ▸ List.mem_cons_self
  simp only [callSites, stack, List.map_cons, List.cons_prefix_cons] at chain
  exact slot ▸ stackAtCall inv past present chain.1.symm bounds

/-- In Dec::take reached from the text decoder, the result buffer is the sixteen
bytes at the saved RSP of the take CALL in Dec::head. -/
theorem takeTextResult {h s w t} (inv : Invariant installed h s w)
    (parts : Parts h s) (past : PastParts h) (chain : [t,0x406073] <+: callSites h)
    (depth : topSpec t = .offs [40]) {f : CallFrame} (first : (callStack h)[0]? = some f) :
    (f.edge.before.regValue .rsp).toNat = 0x447960 := by
  cases stack : callStack h with
  | nil => simp [stack] at first
  | cons x tail =>
    have fx : x = f := by simpa [stack] using first
    subst x
    cases tail with
    | nil => simp [callSites, stack] at chain
    | cons g more =>
      simp only [callSites, stack, List.map_cons, List.cons_prefix_cons] at chain
      have gmem : g ∈ callStack h := stack ▸ List.mem_cons_of_mem _ List.mem_cons_self
      have fmem : f ∈ callStack h := stack ▸ List.mem_cons_self
      have upper := stackAtCall (sp := 0x447990) inv past gmem chain.2.1.symm (by decide +kernel)
      have linked := parts.frames.2.2.1.linked
      rw [stack] at linked
      obtain ⟨ds, spec, d, member, slot⟩ := linked.1
      rw [show callPC f = t from chain.1.symm, depth] at spec
      cases spec
      obtain rfl := List.mem_singleton.mp member
      have lower := slotPlusEight inv past fmem
      omega

end ProvableZdr.Gate.Proof.Pid1Prov.Decoder
