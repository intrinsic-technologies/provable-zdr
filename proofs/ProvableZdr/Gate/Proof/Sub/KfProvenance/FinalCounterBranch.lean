import ProvableZdr.Gate.Proof.Sub.KfProvenance.FinalCounterStep
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.AfterAnchor

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Machine X86Proofs
open Sub.Kept Pid1FdSources Receive CallSetup FinalCounter

private def counterRow : Row where
  anchors := [Span.at 0x40320e, Span.at 0x403115]
  live := [⟨0x403214,0x403221,[]⟩,⟨0x40311b,0x403128,[]⟩]

private theorem counter_closed : counterRow.closed = true := by kept_closed counterRow

/-- On the last chunk the measured increment and comparison force the JNE to fall through. -/
theorem final_counter_fallthrough (load : FinalCounterLoad) {h s w kw keys j i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x403221) (writing : (monAt installed h).session.phase = .writing kw keys j)
    (last : j + 1 = chunkCount) (step : Engine.step P s (.run i) = .next u es) : u.RIP = 0x403227 := by
  have live : ∃ p ∈ counterRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_,List.mem_cons_self,by change 0x403214 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x403221; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,_,tail,k,cut,prior,dec,active,anchor,_,_,stay,_⟩ :=
    Row.holds_regs_src counterRow counter_closed (fun _ m => nomatch m) rfl
      (fun _ m => nomatch m) inv src _ (here_capture on) live
  have atLoad : e.before.RIP = 0x40320e ∨ e.before.RIP = 0x403115 := by
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · change p ∈ [Span.at 0x40320e,Span.at 0x403115] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact .inl (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo))
      · exact .inr (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo))
    · cases bad
  have measured : exitPCs.all (fun ip => ReleasePC.reached ip.toNat) = true := by decide +kernel
  have disjoint : (counterRow.live ++ counterRow.anchors).all
      (fun q => exitPCs.all (fun ip => !q.has ip.toNat)) = true := by decide +kernel
  have trace : CounterTrace h s := by
    apply after_anchor (C := CounterTrace) inv cut (counter_step load prior (src_at src cut) ⟨active,.load atLoad⟩
      (by rcases atLoad with a | a <;> rw [a] <;> decide) (step_at inv cut))
    intro p x t split old
    have atX : h = (g ++ e :: p) ++ x :: t := by simp [cut,split]
    obtain ⟨_,atInv⟩ := inv_at inv atX
    refine counter_step load atInv (src_at src atX) old ?_ (step_at inv atX)
    intro off
    have reached : ReleasePC.reached (ThreadContext.capture x.before).RIP.toNat = true := by
      change ReleasePC.reached x.before.RIP.toNat = true
      exact List.all_eq_true.mp measured _ off
    obtain ⟨span,member,pos⟩ := stay p x t split _ (here_capture old.1) reached
    have has := has_of_on pos
    change span.has x.before.RIP.toNat = true at has
    have outside := List.all_eq_true.mp (List.all_eq_true.mp disjoint _ member) _ off
    simp [has] at outside
  obtain rfl : j = 6828 := by unfold chunkCount at last; omega
  have flag : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
    have tag := trace.2
    rw [pc] at tag
    cases tag with
    | branch _ flag => exact flag ⟨kw,keys,writing⟩
    | exit off => exact absurd off (by decide)
    | early other _ => exact absurd other (by decide)
    | load other => exact absurd other (by decide)
    | _ other _ => exact absurd other (by decide)
  have dest := (weights_jcc_exact (pc := 0x403221) (f := .jcc32 5 0xfffff9b1)
    (List.getElem_mem (l := weightsJumps) (n := 32) (by decide)) inv.endpoint.refined.machine on pc step).2.2.2.2
  dsimp only at dest
  rw [flag] at dest
  exact dest

end ProvableZdr.Gate.Proof.Sub.KfProvenance
