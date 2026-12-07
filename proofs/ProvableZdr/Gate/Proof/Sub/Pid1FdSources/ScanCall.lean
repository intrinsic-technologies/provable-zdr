import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.AfterAnchor
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
import ProvableZdr.Gate.Contracts.Receive.ReadFrameSyscall
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Words

/-! # The iterator state across an optional close in each descriptor scan -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 CallSetup Census Census.Prov Sub.Kept

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

inductive Loop where
  | request | stop | overflow
  deriving DecidableEq

def Loop.caller : Loop → Nat
  | .request => 0x4004c7
  | .stop => 0x4006a7
  | .overflow => 0x403a28

def savedRegs : List Syntax.Reg := [.rbx,.rbp,.r12,.r13,.r14,.r15]

private def callRow (l : Loop) : Row where
  anchors := [Span.at l.caller]
  live := [Span.at (l.caller+5), ⟨0x400220,0x400234,[l.caller]⟩]
  regs := savedRegs

private theorem closed (l : Loop) : (callRow l).closed = true := by
  cases l <;> kept_closed callRow

/-- An iterator that calls close recovers its saved registers and all six words.
The close reply affects the ledger; only the BSS frame is used here. -/
theorem Loop.after_close (l : Loop) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = l.caller+5) :
    ∃ pre e tail, h = pre ++ e :: tail ∧ Control.selected e.before ∧ e.before.RIP.toNat = l.caller ∧
      (∀ r ∈ savedRegs, s.regValue r = e.before.regValue r) ∧
      ∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte e.before a := by
  let row := callRow l
  obtain ⟨pre,e,v,tail,i,cut,prior,run,sel,anchor,regs,_,stays,_⟩ :=
    Row.holds_of_regs row (closed l) (by simp [row,callRow]) rfl (by simp [row,callRow])
      inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) _ (here_capture on)
      ⟨Span.at (l.caller+5),List.mem_cons_self,Nat.le_of_eq pc.symm,Nat.le_of_eq pc,List.nil_prefix⟩
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,never,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = l.caller := Nat.le_antisymm hi lo
    have step := run ▸ step_at inv cut
    have free : writerFree (row.live ++ row.anchors) = true := by cases l <;> decide +kernel
    have off : (row.live ++ row.anchors).all (fun p => !(p.has 0x400115)) = true := by
      cases l <;> decide +kernel
    refine ⟨pre,e,tail,cut,sel,ip,fun r mem => (regs r mem).trans (reg_kept (pc := l.caller) ?_ prior sel ip step),?_⟩
    · simp only [savedRegs,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> cases l <;> decide +kernel
    · apply after_anchor (C := fun _ t => ∀ a, BssFdAddress a → Control.gateByte t a = Control.gateByte e.before a) inv cut
      · exact bss prior (src_at src cut) step (fun _ _ _ writer => by
          have hit := List.mem_map_of_mem (f := BitVec.toNat) writer
          rw [ip] at hit
          cases l <;> exact absurd hit (by decide +kernel)) (fun _ _ no => nomatch no)
      · intro beforeX x post split old a address
        have sp : h = (pre ++ e :: beforeX) ++ x :: post := by simp [cut,split]
        obtain ⟨_,atX⟩ := inv_at inv sp
        have path : StaysOn (row.live ++ row.anchors) (pre ++ e :: beforeX) x.before :=
          fun c shown reach => stays beforeX x post split c shown reach
        refine (bss atX (src_at src sp) (step_at inv sp) (fun _ _ act => not_writer free path act) ?_ a address).trans (old a address)
        intro _ call _ _ nr
        have issue := (PipeSlots.pending_caller atX (src_at src sp) call nr).1
        obtain ⟨p,pm,span⟩ := path _ (here_pending call) (by rw [issue]; decide +kernel)
        have hit := has_of_on span
        rw [issue] at hit
        have miss := List.all_eq_true.mp off _ pm
        simp [hit] at miss
  · cases never

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan
