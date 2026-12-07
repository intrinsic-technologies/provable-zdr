import ProvableZdr.Gate.Proof.Sub.Pid1Table.CloseSites

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude Census Census.Prov CallSetup
open Sub.Pid1FdSources Sub.Pid1OpenSites Sub.Kept

/-- From the gate_phase indexed jump through successful decryption and the optional
model-header comparison. There is no descriptor syscall on the way to the fd load. -/
private def loadLane : Row where
  anchors := [Span.at 0x4011c0]
  live := [⟨0x40133a,0x4013a2,[]⟩, ⟨0x403111,0x403122,[]⟩, ⟨0x40312d,0x4031cb,[]⟩,
    ⟨0x4066d0,0x406714,[0x40313f]⟩,⟨0x406720,0x4067ef,[0x4031bd]⟩,
    ⟨0x406820,0x40698e,[0x406789,0x4031bd]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem loadLane_closed : loadLane.closed = true := by kept_closed loadLane

theorem weights_load_origin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4031cb) :
    ∃ pre e tail v i, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      SourceFacts pre e.before ∧ e.decision = .run i ∧ Control.selected e.before ∧
      e.before.RIP = 0x4011c0 ∧ e.before.regValue .rax = 2 ∧
      e.after.RIP = 0x40133a ∧ ∀ x ∈ tail, ∀ n, ¬ ClosedSlot n x := by
  have site : ∃ p ∈ loadLane.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x40312d,0x4031cb,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,v,tail,i,cut,prior,dec,active,anch,_,_,stay,_⟩ :=
    Row.holds_of_regs loadLane loadLane_closed (by simp [loadLane]) rfl (by simp [loadLane]) inv
      (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) _ (here_capture on) site
  rcases anch with ⟨_,p,pm,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp pm
    have ip : e.before.RIP = 0x4011c0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have source := src_at src cut
    have run := step_at inv cut
    rw [dec] at run
    obtain ⟨effect,_,next⟩ := SpecialRows.step4011c0 prior active ip run
    have bound := source.extra.stack.toSS.switch.bound active .phase ip
    have dest := (next.2 bound).1
    change e.after.RIP = rodataTarget (0x78 + 8 * (e.before.regValue .rax).toNat) at dest
    change (e.before.regValue .rax).toNat < 6 at bound
    have targets : ∀ j ∈ List.range 6, ReleasePC.reached (rodataTarget (0x78+8*j)).toNat = true := by decide +kernel
    have member := List.mem_range.mpr bound
    have selected : Control.selected e.after := ⟨effect.current.trans active.1, effect.task ▸ active.2⟩
    obtain ⟨_,q,qm,pos⟩ := anchor_after inv (here_capture on) site cut stay selected
      (by rw [dest]; exact targets _ member)
    have has := has_of_on pos
    change q.has e.after.RIP.toNat = true at has
    rw [dest] at has
    have hits : ∀ j ∈ List.range 6, ∀ q ∈ loadLane.live ++ loadLane.anchors,
        q.has (rodataTarget (0x78+8*j)).toNat = true → j = 2 := by decide +kernel
    have idx := hits _ member q qm has
    refine ⟨g,e,tail,v,i,cut,prior,source,dec,active,ip,BitVec.eq_of_toNat_eq idx,?_,?_⟩
    · rw [dest,idx]; decide +kernel
    · intro x mem n close
      obtain ⟨pre,post,split⟩ := List.append_of_mem mem
      have full : h = (g ++ e :: pre) ++ x :: post := by simp [cut,split]
      obtain ⟨_,ix⟩ := inv_at inv full
      obtain ⟨_,_,call,_,_,rip,_,_⟩ := close_site_of_event ix (src_at src full) close
      obtain ⟨p,pm,pos⟩ := stay pre x post split _ (here_pending call) (by rw [rip]; decide +kernel)
      have hp := has_of_on pos
      rw [rip] at hp
      have no := List.all_eq_true.mp (by decide +kernel :
        (loadLane.live ++ loadLane.anchors).all (fun p => !p.has 0x400232) = true) _ pm
      change p.has 0x400232 = true at hp
      change !p.has 0x400232 = true at no
      simp [hp] at no
  · cases bad

end ProvableZdr.Gate.Proof.Sub.Pid1Table
