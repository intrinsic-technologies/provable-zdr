import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentChunkLoad

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census Sub.Kept

private abbrev loadChain : List Nat := [0x400020,0x400fce]

private def tagRow : Row where
  anchors := [.at 0x400fc6]
  live := [⟨0x400fcb,0x400fce,[]⟩,⟨0x400014,0x400020,[0x400fce]⟩,⟨0x4011a0,0x4011b4,loadChain⟩]
  regs := [.rdx]

private def indexRow : Row where
  anchors := [.at 0x4011b4 loadChain]
  live := [⟨0x4011b7,0x4011c0,loadChain⟩]
  regs := [.rax]

set_option maxRecDepth 65536 in
private theorem tag_closed : tagRow.closed = true := by kept_closed tagRow

set_option maxRecDepth 65536 in
private theorem index_closed : indexRow.closed = true := by kept_closed indexRow

private theorem tag_at_lea {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (earlier : Attest.Earlier h) (sel : Control.selected s) (pc : s.RIP.toNat = 0x4011b4) (under : loadChain <+: callSites h) :
    s.regValue .rdx = 4 := by
  obtain ⟨pre,e,_,rest,i,split,inv0,dec,on,anch,regs,_⟩ := Row.holds_of_regs tagRow tag_closed
    (by simp [tagRow]) rfl (by simp [tagRow]) inv parts earlier _ (Or.inl (Control.activeContext sel.1 sel.2))
    ⟨⟨0x4011a0,0x4011b4,loadChain⟩,by decide, by change 0x4011a0 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x4011b4; omega,under⟩
  rcases anch with ⟨_,p,mem,lower,upper,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x400fc6 := BitVec.eq_of_toNat_eq (Nat.le_antisymm upper lower)
    have same : s.regValue .rdx = e.after.regValue .rdx := regs .rdx (by decide)
    exact same.trans (F400980P2.row400fc6.step inv0.endpoint.refined.machine on ip (PhaseSrc.anchor_step inv split dec)).1.writes
  · simp [tagRow] at bad

theorem load_index {h s w} (inv : Invariant installed h s w) (parts : Parts h s) (earlier : Attest.Earlier h)
    (sel : Control.selected s) (zone : 0x4011b7 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4011c0)
    (under : loadChain <+: callSites h) : s.regValue .rax = 3 := by
  obtain ⟨pre,e,v,rest,i,split,inv0,dec,on,anch,regs,_⟩ := Row.holds_of_regs indexRow index_closed
    (by simp [indexRow]) rfl (by simp [indexRow]) inv parts earlier _ (Or.inl (Control.activeContext sel.1 sel.2))
    ⟨_,List.mem_singleton_self _,zone.1,zone.2,under⟩
  rcases anch with ⟨_,p,mem,lower,upper,callers⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = 0x4011b4 := Nat.le_antisymm upper lower
    have old := tag_at_lea inv0 (earlier split) (fun {a x b} eq =>
      earlier (pre := a) (x := x) (tail := b ++ e :: rest) (by simp [split,eq])) on ip callers
    obtain ⟨_,changed,_⟩ := dispatcher_lea_effect inv0.endpoint.refined.machine on (BitVec.eq_of_toNat_eq ip)
      (PhaseSrc.anchor_step inv split dec)
    have same : s.regValue .rax = e.after.regValue .rax := regs .rax (by decide)
    rw [same,changed,old]; decide
  · simp [indexRow] at bad


private def writerRow : Row where
  anchors := [
    ⟨0x4011c0,0x4011c0,[0x400020,0x400fce]⟩]
  live := [
    ⟨0x40133a,0x4013a2,[0x400020,0x400fce]⟩,
    ⟨0x403111,0x403216,[0x400020,0x400fce]⟩,
    ⟨0x4066d0,0x406714,[0x40313f,0x400020,0x400fce]⟩,
    ⟨0x406720,0x4067ef,[0x4031bd,0x400020,0x400fce]⟩,
    ⟨0x400160,0x400170,[0x4031e9,0x400020,0x400fce]⟩,
    ⟨0x406820,0x40698e,[0x406789,0x4031bd,0x400020,0x400fce]⟩]

set_option maxRecDepth 65536 in
private theorem writer_closed : writerRow.closed = true := by kept_closed writerRow

/-- The LOAD caller selects table entry 3. Reaching the chunk increment would require the WEIGHTS entry. -/
theorem no_load_increment {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x403216) (under : loadChain <+: callSites h) : False := by
  have here := here_capture sel
  have pos : ∃ p ∈ writerRow.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨⟨0x403111,0x403216,loadChain⟩,by decide,by change 0x403111 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x403216; rw [pc]; decide,under⟩
  obtain ⟨pre,e,v,tail,i,split,old,dec,on,anchor,_,_,stay⟩ := Row.holds_regs_src writerRow writer_closed
    (by simp [writerRow]) rfl (by simp [writerRow]) inv src _ here pos
  rcases anchor with ⟨_,p,mem,lo,hi,callers⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x4011c0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have oldSrc := src_prefix src split
    have idx := load_index old (parts_of_src oldSrc) (past_of_src oldSrc) on (by rw [ip]; decide) callers
    have step := PhaseSrc.anchor_step inv split dec
    have dest := (dispatcher_jump_row old on ip ⟨3,by decide⟩ (by rw [idx]; rfl) step).1
    have numeric : e.after.RIP.toNat = 0x401dc5 := dest.trans (by decide +kernel)
    have selU := Receive.selected_of_tables on (dispatcher_jump_frame old.endpoint.refined.machine on ip step).1
    obtain ⟨g,p,mem,pon⟩ := after_anchor_on inv here pos split stay.1 selU (by rw [numeric]; decide +kernel)
    exact not_on_of_all (L := writerRow.live ++ writerRow.anchors) (pc := 0x401dc5) (by decide)
      (by show e.after.RIP.toNat = _; rw [numeric]) ⟨p,mem,pon⟩
  · simp [writerRow] at bad

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
