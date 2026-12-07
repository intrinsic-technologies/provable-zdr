import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ArmReadRows
import ProvableZdr.Gate.Census.Rows.F4011a0P09

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Sub.Kept CallSetup Census

/-- The clock dispatcher supplies the session pointer before fork. The parent and every
wrapper it calls preserve RBX through the two loads of pipe descriptors. -/
def readerBaseRow : Row where
  anchors := [⟨0x403761, 0x403761, []⟩]
  live := [⟨0x403764, 0x403910, []⟩, ⟨0x400200, 0x400216, [0x4037a5]⟩,
    ⟨0x400220, 0x400234, [0x4037d9]⟩, ⟨0x400220, 0x400234, [0x4037fd]⟩,
    ⟨0x400220, 0x400234, [0x403821]⟩, ⟨0x400330, 0x40034b, [0x403849]⟩,
    ⟨0x400280, 0x400297, [0x403860]⟩, ⟨0x400260, 0x400272, [0x403895]⟩,
    ⟨0x4000c0, 0x4000d0, [0x4038d7]⟩, ⟨0x4066d0, 0x406714, [0x40390a]⟩]
  regs := [.rbx]

def markerAddressRow : Row where
  anchors := [⟨0x4038b2, 0x4038b2, []⟩]
  live := [⟨0x4038b9, 0x4038b9, []⟩]
  regs := [.rax]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem readerBaseRow_closed : readerBaseRow.closed = true := by kept_closed readerBaseRow
theorem markerAddressRow_closed : markerAddressRow.closed = true := by kept_closed markerAddressRow

private theorem readerBase {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (sel : Control.selected s)
    (lo : 0x403764 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x403910) : s.regValue .rbx = 0x44e040 := by
  have on : onSpan h (ThreadContext.capture s) ⟨0x403764, 0x403910, []⟩ := ⟨lo,hi,List.nil_prefix⟩
  obtain ⟨pre,e,_,_,i,split,before,run,active,anchor,regs,_⟩ :=
    readerBaseRow.holds_of_regs readerBaseRow_closed (by simp [readerBaseRow]) rfl
      (by simp [readerBaseRow]) inv parts past _ (.inl (Control.activeContext sel.1 sel.2))
      ⟨_,List.mem_cons_self,on⟩
  have accepted := (CallSetup.last_segment (e := e) (split ▸ inv.reached)).1
  rw [run] at accepted
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,mem,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = 0x403761 := Nat.le_antisymm hi lo
    have base := before.endpoint.refined.machine.dispatcher.clockSession _ (Control.activeContext active.1 active.2)
        (Or.inl (by change 0x4036d3 ≤ e.before.RIP.toNat ∧ e.before.RIP.toNat ≤ 0x403761; rw [ip]; decide))
    have same := RegRows.R4011a0P09.reg403761 before active ip accepted .rbx (by decide)
    exact (regs .rbx (by decide)).trans (same.trans (BitVec.eq_of_toNat_eq base))
  · cases mem

private theorem markerAddress {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (sel : Control.selected s)
    (pc : s.RIP = 0x4038b9) : s.regValue .rax = 0x451090 := by
  have on : onSpan h (ThreadContext.capture s) ⟨0x4038b9,0x4038b9,[]⟩ := by
    change 0x4038b9 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4038b9 ∧ _; rw [pc]
    exact ⟨by decide,by decide,List.nil_prefix⟩
  obtain ⟨pre,e,_,rest,i,split,before,run,active,anchor,regs,_⟩ :=
    markerAddressRow.holds_of_regs markerAddressRow_closed (by simp [markerAddressRow]) rfl
      (by simp [markerAddressRow]) inv parts past _ (.inl (Control.activeContext sel.1 sel.2))
      ⟨_,List.mem_cons_self,on⟩
  have accepted := (CallSetup.last_segment (e := e) (split ▸ inv.reached)).1
  rw [run] at accepted
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,mem,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = 0x4038b2 := Nat.le_antisymm hi lo
    have base := readerBase before (past split) (fun {p x t} cut =>
      past (pre := p) (x := x) (tail := t ++ e :: rest) (by rw [split,cut]; simp))
      active (by rw [ip]; decide) (by rw [ip]; decide)
    have eff := (F4011a0P10.row4038b2.step before.endpoint.refined.machine active (BitVec.eq_of_toNat_eq ip) accepted).1
    have addr : e.after.regValue .rax = e.before.regValue .rbx + (0x3050 : BitVec 32).signExtend 64 := eff.writes
    rw [base] at addr
    exact (regs .rax (by decide)).trans addr
  · cases mem

/-- The low 32 bits passed to Linux equal the selected descriptor word, even when its sign bit is set. -/
theorem readerWord_loaded {h s w i u es} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (sel : Control.selected s)
    (pc : s.RIP = 0x4038b9 ∨ s.RIP = 0x403910) (step : Engine.step P s (.run i) = .next u es) :
    (u.regValue .r15).setWidth 32 = memLoad s.external (if s.RIP = 0x4038b9 then 0x451090 else 0x451088) 32 := by
  have narrow (word : BitVec 32) : (word.signExtend 64).setWidth 32 = word := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_signExtend, hi]
    omega
  rcases pc with ip | ip
  · have eff := (F4011a0P10.row4038b9.step inv.endpoint.refined.machine sel ip step).1
    have val : u.regValue .r15 = (memLoad s.external (s.regValue .rax) 32).signExtend 64 := by
      have v : u.regValue .r15 = (memLoad s.external (s.regValue .rax + 0) 32).signExtend 64 := eff.writes
      have addr (a : BitVec 64) : a + 0 = a := BitVec.add_zero a
      rwa [addr] at v
    rw [val, markerAddress inv parts past sel ip, ip]
    simp [narrow]
  · have eff := (F4011a0P10.row403910.step inv.endpoint.refined.machine sel ip step).1
    have val : u.regValue .r15 =
        (memLoad s.external (s.regValue .rbx + (0x3048 : BitVec 32).signExtend 64) 32).signExtend 64 := eff.writes
    have base := readerBase inv parts past sel (by rw [ip]; decide) (by rw [ip]; decide)
    rw [val, base, ip]
    simp [narrow]

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
