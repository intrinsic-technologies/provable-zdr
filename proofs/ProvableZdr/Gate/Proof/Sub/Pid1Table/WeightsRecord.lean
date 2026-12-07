import ProvableZdr.Gate.Proof.Sub.Pid1Table.StateTransport
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsStateOrigin
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Carrier
import ProvableZdr.Gate.Proof.Files.PreLoadCalls

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude CallSetup Census Census.Prov
open Sub.Kept Sub.Pid1FdSources Pid1Entries.State

private def readLoop : Row where
  anchors := [Span.at 0x400b5d]
  live := [⟨0x400b66,0x400d10,[]⟩,⟨0x4000c0,0x4000d0,[0x400b79]⟩,
    ⟨0x4000c0,0x4000d0,[0x400ceb]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem readLoop_closed : readLoop.closed = true := by kept_closed readLoop

private def stateMemory : Row where
  anchors := []
  live := []
  bytes := [(stateAddr,stateAddr+1)]

private theorem stateIn : stateMemory.Q stateAddr :=
  ⟨_,List.mem_singleton_self _,Nat.le_refl _,Nat.lt_succ_self _⟩

private def clearStore (x : BitVec 64 × WriteCensus.WriteKind) : Bool :=
  !(readLoop.live ++ readLoop.anchors).any (fun p => p.has x.1.toNat) || writeOK stateMemory x.1.toNat x.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem storesClear : WriteCensus.All.allEntries.all clearStore = true := by decide +kernel

private theorem read_keeps {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (reached : ReleasePC.reached s.RIP.toNat = true)
    (site : ∃ p ∈ readLoop.live ++ readLoop.anchors, p.has s.RIP.toNat = true)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.gateByte u stateAddr = Control.gateByte s stateAddr := by
  obtain ⟨p,mem,contains⟩ := site
  apply own_bytes_of_ok (r := stateMemory) inv (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) on reached _ step _ stateIn
  intro wk listed
  have ck := List.all_eq_true.mp storesClear _ listed
  have has : (readLoop.live ++ readLoop.anchors).any (fun a => a.has s.RIP.toNat) = true :=
    List.any_eq_true.mpr ⟨p,mem,contains⟩
  simpa [clearStore,has] using ck

/-- The physical dispatch byte is the byte of the preceding read-frame record.
PID 1 has no descriptor close while acquiring and checking this frame. -/
theorem weights_record_before_read (spill : SlotCalls.OutputSpill) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x400d10) (two : Control.gateByte s stateAddr = some 2) :
    ∃ g e tail v i kw keys j, h = g ++ e :: tail ∧ Invariant installed g e.before v ∧
      SourceFacts g e.before ∧ e.decision = .run i ∧ Control.selected e.before ∧
      e.before.RIP = 0x400b5d ∧ (monAt installed g).session.phase = .weights kw keys j ∧
      ∀ x ∈ tail, ∀ n, ¬ ClosedSlot n x := by
  have site : ∃ p ∈ readLoop.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400b66,0x400d10,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,v,tail,i,cut,prior,dec,active,anch,_,_,stay,_⟩ :=
    Row.holds_of_regs readLoop readLoop_closed (by simp [readLoop]) rfl (by simp [readLoop])
      inv (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ (here_capture on) site
  rcases anch with ⟨reached,p,pm,atPC⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp pm
    have ip : e.before.RIP = 0x400b5d := BitVec.eq_of_toNat_eq (Nat.le_antisymm atPC.2.1 atPC.1)
    have original := src_at src cut
    have run := step_at inv cut
    rw [dec] at run
    have kept := read_keeps prior original active reached
      ⟨.at 0x400b5d,by decide,has_of_on atPC⟩ run
    have tailKept := state_since spill (cut ▸ inv) (cut ▸ src) (by
      intro a x b sp j decX selX reachedX
      have full : h = (g ++ e :: a) ++ x :: b := by simp [cut,sp]
      obtain ⟨_,iv⟩ := inv_at inv full
      have rs := step_at inv full
      rw [decX] at rs
      obtain ⟨span,mem,pos⟩ := stay a x b sp _ (here_capture selX) reachedX
      exact read_keeps iv (src_at src full) selX reachedX ⟨span,mem,has_of_on pos⟩ rs)
    have state : Control.gateByte e.before stateAddr = some 2 := (tailKept.trans kept).symm.trans two
    have record := prior.endpoint.memory.record ⟨active.1,active.2,ip⟩
    obtain ⟨kw,keys,j,phase,_⟩ := Pid1Entries.record_weights record state
    exact ⟨g,e,tail,v,i,kw,keys,j,cut,prior,original,dec,active,ip,phase,
      closeFree_of_row_suffix inv src cut stay (by decide +kernel)⟩
  · cases bad

theorem weights_record_origin (spill : SlotCalls.OutputSpill) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4031cb) :
    ∃ g e tail v i kw keys j, h = g ++ e :: tail ∧ Invariant installed g e.before v ∧
      SourceFacts g e.before ∧ e.decision = .run i ∧ Control.selected e.before ∧
      e.before.RIP = 0x400b5d ∧ (monAt installed g).session.phase = .weights kw keys j ∧
      ∀ x ∈ tail, ∀ n, ¬ ClosedSlot n x := by
  obtain ⟨pre,k,rest,_,j,split,iv,sf,ran,sel,⟨ip,two⟩,later⟩ := weights_state_origin inv src on pc
  obtain ⟨g,e,tail,v,i,kw,keys,idx,cut,prior,old,dec,active,atRecord,phase,early⟩ :=
    weights_record_before_read spill iv sf sel ip two
  refine ⟨g,e,tail ++ k :: rest,v,i,kw,keys,idx,by simp [split,cut],prior,old,dec,active,atRecord,phase,?_⟩
  intro x mem n
  rcases List.mem_append.mp mem with m | m
  · exact early x m n
  · rcases List.mem_cons.mp m with rfl | m
    · rintro ⟨c,seen,_⟩
      simp [Edge.call,ran] at seen
    · exact later x m n

end ProvableZdr.Gate.Proof.Sub.Pid1Table
