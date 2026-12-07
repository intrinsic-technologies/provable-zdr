import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsTag
import ProvableZdr.Gate.Proof.ReceiveWeightsWord

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude Census Census.Prov CallSetup X86Proofs
open Sub.Kept Sub.Pid1FdSources

private def mainWeights : Row where
  anchors := [Span.at 0x400d21]
  live := [⟨0x400d9e,0x400db6,[]⟩]

private def stateIndex : Row where
  anchors := [Span.at 0x400d10]
  live := [⟨0x400d17,0x400d21,[]⟩]
  regs := [.rax]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mainWeights_closed : mainWeights.closed = true := by kept_closed mainWeights

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stateIndex_closed : stateIndex.closed = true := by kept_closed stateIndex

private theorem weights_switch {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400db6) :
    CloseFreeOrigin (fun t => t.RIP = 0x400d21 ∧ t.regValue .rax = 2) h := by
  have site : ∃ p ∈ mainWeights.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400d9e,0x400db6,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,v,tail,i,cut,prior,dec,active,anch,_,_,stay,_⟩ :=
    Row.holds_of_regs mainWeights mainWeights_closed (by simp [mainWeights]) rfl (by simp [mainWeights])
      inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) _ (here_capture on) site
  rcases anch with ⟨_,p,pm,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp pm
    have ip : e.before.RIP = 0x400d21 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have run := step_at inv cut
    rw [dec] at run
    have sf := src_at src cut
    obtain ⟨effect,_,next⟩ := SpecialRows.step400d21 prior active ip run
    have bound := sf.extra.stack.toSS.switch.bound active .mainPhase ip
    have dest := (next.2 bound).1
    change e.after.RIP = rodataTarget (0x58 + 8 * (e.before.regValue .rax).toNat) at dest
    change (e.before.regValue .rax).toNat < 4 at bound
    have targets : ∀ j ∈ List.range 4, ReleasePC.reached (rodataTarget (0x58+8*j)).toNat = true := by decide +kernel
    have member := List.mem_range.mpr bound
    have selected : Control.selected e.after := ⟨effect.current.trans active.1,effect.task ▸ active.2⟩
    obtain ⟨_,q,qm,pos⟩ := anchor_after inv (here_capture on) site cut stay selected
      (by rw [dest]; exact targets _ member)
    have has := has_of_on pos
    change q.has e.after.RIP.toNat = true at has
    rw [dest] at has
    have hit : ∀ j ∈ List.range 4, ∀ q ∈ mainWeights.live ++ mainWeights.anchors,
        q.has (rodataTarget (0x58+8*j)).toNat = true → j = 2 := by decide +kernel
    exact ⟨g,e,tail,v,i,cut,prior,sf,dec,active,⟨ip,BitVec.eq_of_toNat_eq (hit _ member _ qm has)⟩,
      closeFree_of_row_suffix inv src cut stay (by decide +kernel)⟩
  · cases bad

private theorem state_byte_read {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400d21) (idx : s.regValue .rax = 2) :
    CloseFreeOrigin (fun t => t.RIP = 0x400d10 ∧ Control.gateByte t 0x5510e0 = some 2) h := by
  have site : ∃ p ∈ stateIndex.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400d17,0x400d21,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,v,tail,i,cut,prior,dec,active,anch,regs,_,stay,_⟩ :=
    Row.holds_of_regs stateIndex stateIndex_closed (by simp [stateIndex]) rfl (by simp [stateIndex])
      inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) _ (here_capture on) site
  rcases anch with ⟨_,p,pm,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp pm
    have ip : e.before.RIP = 0x400d10 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have run := step_at inv cut
    rw [dec] at run
    have moved := (F400980P1.row400d10.step prior.endpoint.refined.machine active ip run).1.writes
    change e.after.regValue .rax = (memLoad e.before.external ((0x400d10 + BitVec.ofNat 64 7 : BitVec 64) +
      (Img.place_f_400980.rel32 Img.Fn.f_400980.code 27).signExtend 64) 8).setWidth 64 at moved
    have rel : (0x400d10 + BitVec.ofNat 64 7 : BitVec 64) +
        (Img.place_f_400980.rel32 Img.Fn.f_400980.code 27).signExtend 64 = 0x5510e0 := by decide +kernel
    rw [rel] at moved
    have endReg : s.regValue .rax = e.after.regValue .rax := regs .rax (by decide)
    rw [endReg,moved] at idx
    have narrowed := congrArg (BitVec.setWidth 8) idx
    have read : memLoad e.before.external 0x5510e0 8 = 2 := by simpa using narrowed
    have byte := Receive.weights_bss_word_byte prior.endpoint.refined.machine active 0x5510e0 (2 : BitVec 8)
      read 0 (by decide) (by decide) (by decide)
    exact ⟨g,e,tail,v,i,cut,prior,src_at src cut,dec,active,⟨ip,byte⟩,
      closeFree_of_row_suffix inv src cut stay (by decide +kernel)⟩
  · cases bad

/-- Every WEIGHTS fd load follows a read of physical state 2. No close occurs
between that read and the fd load, including across both indirect jumps. -/
theorem weights_state_origin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4031cb) :
    CloseFreeOrigin (fun t => t.RIP = 0x400d10 ∧ Control.gateByte t 0x5510e0 = some 2) h :=
  ((weights_caller_origin inv src on pc).bind weights_switch).bind
    (fun iv sf sel hit => state_byte_read iv sf sel hit.1 hit.2)

end ProvableZdr.Gate.Proof.Sub.Pid1Table
