import ProvableZdr.Gate.Proof.Sub.KfSigkill.CryptoHistory
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxPartsBase
import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Census.Prov.CleanupFrames

/-! # Reading the issue operands from their actual CALLs and register assignments -/

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept SessionRbxParts

theorem caller {h s w f} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (head : (callStack h).head? = some f) :
    ∃ pre v, Invariant installed pre f.edge.before v ∧ CryptoParts pre f.edge.before ∧
      Control.selected f.edge.before := by
  obtain ⟨mem, _, _, sel, _, _⟩ := callStack_origin (List.mem_of_head? head)
  obtain ⟨pre, tail, cut⟩ := List.append_of_mem mem
  obtain ⟨v, prior⟩ := inv.prefix pre.length f.edge (by simp [cut])
  exact ⟨pre, v, by simpa [cut] using prior, CryptoHistory.earlier src cut, sel⟩

theorem frameArchive {h s} (src : CryptoParts h s) : FrameArchive h :=
  fun _ _ _ cut => ⟨(src.past cut).machine, (src.past cut).liveFrames, (src.past cut).stack.toSS⟩

theorem fixedRsp {h s pc value} (parts : Parts h s) (sel : Control.selected s)
    (loc : s.RIP.toNat = pc) (point : Sub.Pid1Stack.rspIn pc = (value, value)) :
    s.regValue .rsp = BitVec.ofNat 64 value := by
  have bounds := rsp_in parts.frames.2.1 sel
  rw [loc, point] at bounds
  rw [← show (s.regValue .rsp).toNat = value from Nat.le_antisymm bounds.2 bounds.1]
  simp

def regRow (anchor : Nat) (live : List Span) (regs : List X86.Syntax.Reg) : Row where
  anchors := [Span.at anchor]
  live := live
  regs := regs

/-- Read the last assignment at the unique anchor of a closed register row. -/
theorem regAnchor {anchor : Nat} {live regs} {h s w} (inv : Invariant installed h s w)
    (src : CryptoParts h s) (sel : Control.selected s)
    (closed : (regRow anchor live regs).closed = true)
    (on : ∃ p ∈ live, onSpan h (ctxOf s) p) :
    ∃ pre e v tail i, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ e.before.RIP.toNat = anchor ∧
      Engine.step P e.before (.run i) = .next e.after e.events ∧
      ∀ r ∈ regs, s.regValue r = e.after.regValue r := by
  obtain ⟨pre,e,v,tail,i,cut,prior,dec,active,anch,kept,_⟩ :=
    Row.holds_of_regs _ closed (by simp [regRow]) rfl (by simp [regRow])
      inv src.current src.past _ (here_of sel) on
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,mem,_⟩
  · obtain rfl : p = Span.at anchor := List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = anchor := Nat.le_antisymm hi lo
    exact ⟨pre,e,v,tail,i,cut,prior,active,ip,anchor_step inv cut dec,kept⟩
  · simp [regRow] at mem

theorem onPlain {h : List Edge} {s : KernelState} {lo hi pc : Nat} (atPC : s.RIP.toNat = pc)
    (fit : lo ≤ pc ∧ pc ≤ hi) : onSpan h (ctxOf s) ⟨lo,hi,[]⟩ :=
  ⟨atPC ▸ fit.1, atPC ▸ fit.2, List.nil_prefix⟩

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue
