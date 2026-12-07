import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerInsn
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Words

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Caller
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup CryptoBridge Sub.Kept Pid1Entries.Phase

/-- The result slots, decoder and input at the first caller PC after a decoder RET. -/
structure Snapshot (u t : KernelState) : Prop where
  bytes (a : Nat) : DecodeBytes a → Control.gateByte t a = Control.gateByte u a
  rbx : t.regValue .rbx = u.regValue .rbx
  r14 : t.regValue .r14 = u.regValue .r14

def regions : List (Nat × Nat) := [(0x447a50, 0x447a69), (0x447b10, 0x447b20), (0x44e040, 0x451040)]

def retRow (site : Nat) (rets : List Nat) (first : BitVec 64) : Row where
  anchors := rets.map fun n => Span.at n (site :: ch)
  live := [Span.at first.toNat ch]
  regs := [.rbx, .r14]
  bytes := regions

theorem entry {site rets first} (closed : (retRow site rets first).closed = true)
    (quiet : (retRow site rets first).live.all (fun p => noSys p && noCrypto p) = true)
    (off : NoSyscall (retRow site rets first))
    {h t w} (iv : Invariant installed h t w) (sel : Control.selected t) (pc : t.RIP = first)
    (chain : ch <+: callSites h) : SegFrom site rets h (fun u => Snapshot u t) := by
  let r := retRow site rets first
  have on : ∃ p ∈ r.live, onSpan h (ctxOf t) p :=
    ⟨Span.at first.toNat ch, List.mem_singleton_self _, by change first.toNat ≤ t.RIP.toNat; rw [pc]; exact Nat.le_refl _,
      by change t.RIP.toNat ≤ first.toNat; rw [pc]; exact Nat.le_refl _, chain⟩
  have since := Caller.holds closed rfl rfl quiet iv (ctxOf t) (here_of sel) on
  apply SegC.seg_from (r := r) (by
    apply List.all_eq_true.mpr
    intro p m
    obtain ⟨n, mem, rfl⟩ := List.mem_map.mp m
    simp [Span.at, mem]) rfl off iv since
  intro pre e v rest i eq prior dec active ret regs bytes
  refine ⟨?_, regs .rbx (by simp [r, retRow]), regs .r14 (by simp [r, retRow])⟩
  intro a within
  apply bytes
  rcases within with m | m | m
  · exact ⟨(0x447a50, 0x447a69), by simp [r, retRow, regions], m⟩
  · exact ⟨(0x447b10, 0x447b20), by simp [r, retRow, regions], m⟩
  · exact ⟨(0x44e040, 0x451040), by simp [r, retRow, regions], m⟩

def StraightHistory (pcs : List (BitVec 64)) (first last : BitVec 64) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = last →
    ∃ pre more t v, h = pre ++ more ∧ Invariant installed pre t v ∧ Control.selected t ∧
      t.RIP = first ∧ callStack h = callStack pre ∧ Trace pcs t s ∧
      ∀ y ∈ more, Sub.SealSite.QuietEdge y

/-- Tie the first caller instruction to the actual decoder return, then extend
the witness along exactly the measured instruction sequence. -/
theorem after_return {site rets pcs first last} (hist : StraightHistory pcs first last)
    (enter : ∀ {h t w}, Invariant installed h t w → Control.selected t → t.RIP = first →
      ch <+: callSites h → SegFrom site rets h (fun u => Snapshot u t))
    {h s w} (iv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = last)
    (chain : ch <+: callSites h) {F : KernelState → Prop}
    (result : ∀ {pre t v}, Invariant installed pre t v → Control.selected t →
      Trace pcs t s → ∀ u, Snapshot u t → F u) : SegFrom site rets h F := by
  obtain ⟨pre, more, t, v, cut, prior, active, atPC, stack, walk, quiet⟩ := hist iv sel pc
  have chain' : ch <+: callSites pre := by simpa only [callSites, stack] using chain
  obtain ⟨p, e, c, tail, i, eq, invE, decE, activeE, ret, chE, q, snap⟩ :=
    enter prior active atPC chain'
  rw [cut]
  apply seg_append _ quiet
  exact ⟨p,e,c,tail,i,eq,invE,decE,activeE,ret,chE,q,result prior active walk e.after snap⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Caller
