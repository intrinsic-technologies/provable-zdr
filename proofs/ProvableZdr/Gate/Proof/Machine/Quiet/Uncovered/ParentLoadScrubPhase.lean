import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadReturn
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadIndex
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateStore

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Census Sub.Kept Sub.Pid1FdSources

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private def acceptedRow : Row where
  anchors := [.at 0x400ff3]
  live := [⟨0x400ff9,0x401000,[]⟩]
  regs := [.rax]

private theorem accepted_at_jump {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x401000) : 0 ≤ (s.regValue .rax).toInt := by
  obtain ⟨pre,e,_,tail,i,cut,prior,dec,on,anchor,regs,_⟩ := Row.holds_regs_src acceptedRow
    (by decide +kernel) (by simp [acceptedRow]) rfl (by simp [acceptedRow]) inv src _ (here_capture sel)
    ⟨⟨0x400ff9,0x401000,[]⟩,by decide,by change 0x400ff9 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x401000; rw [pc]; decide,List.nil_prefix⟩
  have ip : e.before.RIP = 0x400ff3 := by
    rcases anchor with ⟨_,a,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · obtain rfl := List.mem_singleton.mp mem; exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · simp [acceptedRow] at bad
  have kept : s.regValue .rax = e.after.regValue .rax := regs .rax (by decide)
  rw [kept,reg_kept (pc := 0x400ff3) (by decide +kernel) prior on
    (congrArg BitVec.toNat ip) (PhaseSrc.anchor_step inv cut dec)]
  exact (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateStore
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.accepted) prior (src_prefix src cut) on ip

private def returnedRow : Row where
  anchors := [.at 0x4003c8]
  live := [⟨0x400fe1,0x401000,[]⟩]
  regs := [.rax]

/-- The successful LOAD arm enters the scrub in the first WEIGHTS phase. -/
theorem scrub_phase {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x401000) : FirstWeights h := by
  obtain ⟨pre,e,_,tail,i,cut,prior,dec,on,anchor,regs,_,stay,_⟩ := Row.holds_regs_src returnedRow
    (by decide +kernel) (by simp [returnedRow]) rfl (by simp [returnedRow]) inv src _ (here_capture sel)
    ⟨⟨0x400fe1,0x401000,[]⟩,by decide,by change 0x400fe1 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x401000; rw [pc]; decide,List.nil_prefix⟩
  have ip : e.before.RIP = 0x4003c8 := by
    rcases anchor with ⟨_,a,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · obtain rfl := List.mem_singleton.mp mem; exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · simp [returnedRow] at bad
  have rax := (regs .rax (by decide)).trans (reg_kept (pc := 0x4003c8) (by decide +kernel)
    prior on (congrArg BitVec.toNat ip) (PhaseSrc.anchor_step inv cut dec))
  have old := at_return prior (src_prefix src cut) on ip (rax ▸ accepted_at_jump inv src sel pc)
  apply old.quiet inv src cut
  intro x mem c seen pid
  rcases List.mem_cons.mp mem with rfl | rest
  · change x.call = some c at seen
    unfold Edge.call at seen
    rw [dec] at seen
    cases seen
  · obtain ⟨visited,post,whole⟩ := List.append_of_mem rest
    have split : h = (pre ++ e :: visited) ++ x :: post := by simp [cut,whole]
    have sf := src_prefix src split
    obtain ⟨task,entry,found,held,_⟩ := Pid1Entries.carried_of_call seen pid
    have census : Coverage.syscallRows.all (fun row => ReleasePC.reached row.1) = true := by decide +kernel
    have row := PhaseSrc.saved_row sf.machine found held
    obtain ⟨p,member,onp⟩ := stay visited x post whole (Pid1Prov.savedIssueContext entry)
      (.inr ⟨_,_,found,held,rfl⟩) (List.all_eq_true.mp census
        ((Pid1Prov.savedIssueContext entry).RIP.toNat,(Engine.syscallNumber entry.context).toNat) row)
    have clear : (returnedRow.live ++ returnedRow.anchors).all PhaseSrc.noSys = true := by decide +kernel
    exact PhaseSrc.sys_off (List.all_eq_true.mp clear _ member) sf.machine found held onp

private theorem creating_unique {a b : List Edge} {x k y l} (ext : a <+: b)
    (left : (monAt installed a).session.phase = .creating x k)
    (right : (monAt installed b).session.phase = .creating y l) : x = y ∧ k = l := by
  obtain ⟨tail,rfl⟩ := ext
  have both := (ModelOpen.creating_prefix a tail (right ▸ trivial)).2 _ _ left
  exact Phase.creating.inj (both.symm.trans right)

/-- At the LOAD scrub, the monitor and the received transcript agree on both
key values and chunk zero. The physical key stores are traced to the creating CALL. -/
theorem scrub_keys {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x401000) :
    ∃ pre e tail v kw keys rest, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ e.before.RIP = 0x400fdc ∧
      (monAt installed pre).session.phase = .creating kw keys ∧
      (monAt installed h).session.phase = .weights kw keys 0 ∧
      kw.size = 16 ∧ loadKeys (rxAt installed h) = some (kw,keys,rest) ∧ w.next = 0 ∧
      (keysAt e.before keys → bytesAt e.before 0x4510a0 kw → keysAt s keys ∧ bytesAt s 0x4510a0 kw) := by
  obtain ⟨kw',keys',base,suffix,split,creating,weights⟩ := scrub_phase inv src sel pc
  obtain ⟨pre,e,tail,v,kw,keys,rest,cut,prior,on,openAt,phase,size,inputs,stored⟩ := scrub_create_keys inv src sel pc
  have pair : kw' = kw ∧ keys' = keys := by
    rcases List.append_eq_append_iff.mp (split.symm.trans cut) with ⟨middle,before,_⟩ | ⟨middle,before,_⟩
    · exact creating_unique ⟨middle,before.symm⟩ creating phase
    · obtain ⟨a,b⟩ := creating_unique ⟨middle,before.symm⟩ phase creating
      exact ⟨a.symm,b.symm⟩
  obtain ⟨rfl,rfl⟩ := pair
  have index : w.next = 0 := by
    rcases inv.index.next 0 (by rw [weights]; rfl) with ok | ⟨_,_,sending,_⟩
    · exact ok
    · rw [weights] at sending; cases sending
  exact ⟨pre,e,tail,v,kw',keys',rest,cut,prior,on,openAt,phase,weights,size,inputs,index,stored⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
