import ProvableZdr.Gate.Proof.Pid1Prov.DecoderSaveRows
import ProvableZdr.Gate.Census.Rows.F405e70
import ProvableZdr.Gate.Census.Rows.F406060
import ProvableZdr.Gate.Census.Rows.F4062b0
import ProvableZdr.Gate.Census.Rows.F406310

/-! Recover the value of each outer decoder pointer from its assignment, its saved
word in Dec::head, and the matching POP on the return path. -/
namespace ProvableZdr.Gate.Proof.Pid1Prov.Decoder.SavedPointer
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax CallSetup Census Census.Prov Sub.Kept
open LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs Sub.Pid1Stack
open PhaseSrc (effectAt anchor_step selected_after)

private theorem singletonAnchor {r : Row} {pc chain pre e}
    (start : r.anchors = [Span.at pc chain]) (returns : r.returns = [])
    (a : r.Anchored pre e) : e.before.RIP.toNat = pc ∧ chain <+: callSites pre := by
  rcases a with ⟨_, p, mem, lo, hi, ch⟩ | ⟨p, mem, _⟩
  · rw [start, List.mem_singleton] at mem
    subst p
    exact ⟨Nat.le_antisymm hi lo, ch⟩
  · simp [returns] at mem

private theorem moved (p : SavedPointer) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (ip : s.RIP.toNat = p.move)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue p.reg = p.value := by
  cases p with
  | textResult =>
    have pc := SlotLoops.ripOf ip (by decide)
    have put := (effectAt F406060.row40606b inv sel step pc).writes
    change u.regValue .rbx = s.regValue .rdi at put
    exact put.trans (resultAt inv src sel (by rw [ip]; decide +kernel))
  | textCursor =>
    have pc := SlotLoops.ripOf ip (by decide)
    have put := (effectAt F406060.row406068 inv sel step pc).writes
    change u.regValue .r14 = s.regValue .rsi at put
    exact put.trans (cursorAt inv src sel (by rw [ip]; decide +kernel))
  | mapResult =>
    have pc := SlotLoops.ripOf ip (by decide)
    have put := (effectAt F4062b0.row4062b5 inv sel step pc).writes
    change u.regValue .rbx = s.regValue .rdi at put
    exact put.trans (resultAt inv src sel (by rw [ip]; decide +kernel))
  | bytesResult =>
    have pc := SlotLoops.ripOf ip (by decide)
    have put := (effectAt F406310.row40631a inv sel step pc).writes
    change u.regValue .rbx = s.regValue .rdi at put
    exact put.trans (resultAt inv src sel (by rw [ip]; decide +kernel))
  | bytesCursor =>
    have pc := SlotLoops.ripOf ip (by decide)
    have put := (effectAt F406310.row406317 inv sel step pc).writes
    change u.regValue .r14 = s.regValue .rsi at put
    exact put.trans (cursorAt inv src sel (by rw [ip]; decide +kernel))

private theorem atPush (p : SavedPointer) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (ip : s.RIP.toNat = p.push)
    (ch : [p.caller] <+: callSites h) : s.regValue p.reg = p.value := by
  have holds := SlotLoops.holds_of_src (r := p.beforePush) p.beforeClosed rfl rfl inv src
  have low : 0x405e70 ≤ p.push := by cases p <;> decide
  obtain ⟨pre,e,v,tail,j,cut,old,decision,active,anchor,regs,_⟩ :=
    holds _ (here_capture sel) ⟨⟨0x405e70,p.push,[p.caller]⟩, by simp [beforePush],
      (show 0x405e70 ≤ s.RIP.toNat by omega), (Nat.le_of_eq ip), ch⟩
  obtain ⟨rip,_⟩ := singletonAnchor (r := p.beforePush) (pc := p.move) (chain := []) rfl rfl anchor
  exact (regs p.reg (List.mem_singleton_self _)).trans
    (moved p old (src_prefix src cut) active rip (anchor_step inv cut decision))

private theorem pushEffect (p : SavedPointer) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (ip : s.RIP.toNat = p.push)
    (step : Engine.step P s (.run i) = .next u es) :
    memLoad u.external (s.regValue .rsp - 8) 64 = s.regValue p.reg ∧ Control.selected u := by
  cases hc : p.cursor <;> simp [push, hc] at ip <;> simp only [reg, hc, Bool.false_eq_true, ↓reduceIte]
  · have pc := SlotLoops.ripOf ip (by decide)
    exact ⟨(effectAt F405e70.row405e74 inv sel step pc).writes.2,
      selected_after F405e70.row405e74 inv sel step pc⟩
  · have pc := SlotLoops.ripOf ip (by decide)
    exact ⟨(effectAt F405e70.row405e72 inv sel step pc).writes.2,
      selected_after F405e70.row405e72 inv sel step pc⟩

private theorem popEffect (p : SavedPointer) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (ip : s.RIP.toNat = p.pop)
    (step : Engine.step P s (.run i) = .next u es) :
    u.regValue p.reg = memLoad s.external (s.regValue .rsp) 64 := by
  cases hc : p.cursor <;> simp [pop, hc] at ip <;> simp only [reg, hc, Bool.false_eq_true, ↓reduceIte]
  · exact (effectAt F405e70.row405fe9 inv sel step (SlotLoops.ripOf ip (by decide))).writes.1
  · exact (effectAt F405e70.row405fea inv sel step (SlotLoops.ripOf ip (by decide))).writes.1

private theorem stackWord {h s w} (p : SavedPointer) (isPop : Bool)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (ip : s.RIP.toNat = if isPop then p.pop else p.push) (ch : [p.caller] <+: callSites h) :
    (if isPop then s.regValue .rsp else s.regValue .rsp - 8) = BitVec.ofNat 64 p.slot := by
  let d := (if p.cursor then 8 else 16 : Nat) + (if isPop then 8 else 0)
  have depth : Sub.Pid1Stack.topSpec s.RIP.toNat = .offs [d] := by
    rw [ip]; cases p <;> cases isPop <;> decide +kernel
  have sp := rspAtCaller inv (parts_of_src src) (past_of_src src) sel ch
    (show rspIn p.caller = (p.callerSP,p.callerSP) by cases p <;> decide +kernel) depth
  cases p <;> cases isPop <;> simp [d, callerSP, cursor, slot] at sp ⊢ <;> bv_omega

def SavesWord (p : SavedPointer) := ∀ pc ∈ p.savedWord.byHand, OwnStepKeeps p.savedWord pc

private theorem atPop (p : SavedPointer) (hand : p.SavesWord) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (ip : s.RIP.toNat = p.pop) (ch : [p.caller] <+: callSites h)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue p.reg = p.value := by
  have holds := p.savedWord.holds_src p.savedClosed hand
    (fun span mem => PhaseSrc.calls_quiet (p.savedQuiet span mem).1 (p.savedQuiet span mem).2)
    (fun _ mem => by cases mem) inv src
  let lo := if p.cursor then 0x405e74 else 0x405e75
  have low : lo ≤ p.pop := by cases p <;> decide
  obtain ⟨pre,e,v,tail,j,cut,old,decision,active,anchor,_,bytes,_⟩ :=
    holds _ (here_capture sel) ⟨⟨lo,p.pop,[p.caller]⟩, by simp [savedWord, lo],
      (show lo ≤ s.RIP.toNat by omega), (Nat.le_of_eq ip), ch⟩
  obtain ⟨rip,chain⟩ := singletonAnchor (r := p.savedWord) (pc := p.push) (chain := [p.caller])
    rfl rfl anchor
  have prior := src_prefix src cut
  obtain ⟨push,afterSel⟩ := pushEffect p old active rip (anchor_step inv cut decision)
  have pushAddr : e.before.regValue .rsp - 8 = BitVec.ofNat 64 p.slot :=
    stackWord p false old prior active rip chain
  rw [pushAddr] at push
  have bounds : 0x408000 ≤ p.slot ∧ p.slot + 8 ≤ 0x554728 := by cases p <;> decide
  have address : (BitVec.ofNat 64 p.slot).toNat = p.slot := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨_,after⟩ := PhaseSrc.after_inv inv cut
  have keep : memLoad s.external (BitVec.ofNat 64 p.slot) 64 =
      memLoad e.after.external (BitVec.ofNat 64 p.slot) 64 :=
    Receive.memLoad_of_gateByte_eq after.endpoint.refined.machine afterSel inv.endpoint.refined.machine
      sel (by omega) (by omega) (by decide) (fun k lt => bytes _ ⟨(p.slot, p.slot + 8),
        List.mem_singleton_self _, by dsimp; omega, by dsimp; change k < 8 at lt; omega⟩)
  have pop := popEffect p inv sel ip step
  have popAddr : s.regValue .rsp = BitVec.ofNat 64 p.slot := stackWord p true inv src sel ip ch
  rw [popAddr] at pop
  exact pop.trans (keep.trans (push.trans (atPush p old prior active rip chain)))

theorem restoredAt (p : SavedPointer) (hand : p.SavesWord) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (live : covers p.afterPop.live s.RIP.toNat [] = true) : s.regValue p.reg = p.value := by
  have holds := SlotLoops.holds_of_src (r := p.afterPop) p.afterClosed rfl rfl inv src
  obtain ⟨span,mem,lo,hi,ch⟩ := covers_sound live (List.nil_prefix : [] <+: callSites h)
  obtain ⟨pre,e,v,tail,j,cut,old,decision,active,anchor,regs,_⟩ :=
    holds _ (here_capture sel) ⟨span,mem,lo,hi,ch⟩
  obtain ⟨rip,chain⟩ := singletonAnchor (r := p.afterPop) (pc := p.pop)
    (chain := [p.caller]) rfl rfl anchor
  exact (regs p.reg (List.mem_singleton_self _)).trans
    (atPop p hand old (src_prefix src cut) active rip chain (anchor_step inv cut decision))

end ProvableZdr.Gate.Proof.Pid1Prov.Decoder.SavedPointer
