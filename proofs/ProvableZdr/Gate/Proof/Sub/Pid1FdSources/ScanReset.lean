import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelWordStep
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ReaderWords

/-! # The old fd and the four new bytes at a cleanup store -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.WordClose
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

private theorem bounds {a : BitVec 64} (slot : SlotAddress a) :
    0x408000 ≤ a.toNat ∧ a.toNat + 4 ≤ 0x554728 ∧ ∀ j < 4, BssFdAddress (a.toNat+j) := by
  rcases slot with rfl | ⟨k,hk,atWord⟩
  · refine ⟨by decide,by decide,fun j hj => .inr (.inr ?_)⟩
    change 0x5510dc ≤ 0x5510dc+j ∧ 0x5510dc+j < 0x5510e0
    omega
  · rw [atWord]
    exact ⟨by omega,by omega,fun j hj => .inr (.inl ⟨by omega,by omega⟩)⟩

/-- The register at the clear holds the value of that same dword in its current
source state, even if PID 1 was scheduled away after loading it. -/
theorem reset_operand (bss : BssFdStepSrc) (c : WordClose) {h s w fd}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = c.reset) (word : WordAt s (c.address s).toNat fd) (fits : fd < 2^32) :
    s.regValue .rdi = (BitVec.ofNat 32 fd).signExtend 64 := by
  obtain ⟨pre,e,tail,i,cut,run,sel,loaded,shown,idle⟩ :=
    setter_own (Q := [c.load]) inv src on (by rw [pc]; cases c <;> decide +kernel)
      (by rw [pc]; cases c <;> decide +kernel)
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  have st := run ▸ step_at inv cut
  have ip := List.mem_singleton.mp loaded
  have active : Control.selected e.after := by
    rcases pid1_run_row_or_syscall prior sel st with row | ⟨_,_,_,_,issue⟩
    · exact ⟨row.current.trans sel.1,row.task ▸ sel.2⟩
    · have hit : e.before.RIP.toNat ∈ syscallPCs.map BitVec.toNat := List.mem_map_of_mem issue.site
      rw [ip] at hit
      cases c <;> exact absurd hit (by decide +kernel)
  have cap := Option.some.inj ((Control.activeContext active.1 active.2).symm.trans shown)
  have regs (r : Syntax.Reg) : s.regValue r = e.after.regValue r :=
    congrArg (fun ctx : ThreadContext => ctx.get r) cap.symm
  have kept (r : Syntax.Reg) (which : r = .rax ∨ r = .rbx) :
      s.regValue r = e.before.regValue r := (regs r).trans (reg_kept (pc := c.load)
        (by rcases which with rfl | rfl <;> cases c <;> decide +kernel) prior sel ip st)
  have eq : c.address s = c.address e.before := by
    cases c <;> simp only [address,kept .rax (.inl rfl),kept .rbx (.inr rfl)]
  obtain ⟨where_,operand⟩ := c.load_effect prior old sel ip st
  obtain ⟨_,hi,tag⟩ := bounds (AddressAt.slot where_)
  have preserved := bss prior old st (fun _ _ _ writer => by
    have hit : e.before.RIP.toNat ∈ bssFdWriterPCs.map BitVec.toNat := List.mem_map_of_mem writer
    rw [ip] at hit
    cases c <;> exact absurd hit (by decide +kernel)) (fun _ _ no => nomatch no)
  have idleBytes := idle_words bss inv src cut idle (Control.activeContext on.1 on.2)
  have before : WordAt e.before (c.address e.before).toNat fd := wordAt_of_eq tag
    (fun a bw => ((idleBytes a bw).trans (preserved a bw)).symm) (eq ▸ word)
  exact (regs .rdi).trans (operand.trans (congrArg (BitVec.signExtend 64) (before.load32 sel (by omega) fits)))

/-- The reset sets its four bytes to the sentinel and keeps each byte of the
other five pipe words. The old descriptor is still in RDI after the store. -/
theorem reset_bytes (c : WordClose) {h s w i u es g} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = c.reset)
    (run : Engine.step P s (.run i) = .next u es) (after : Control.MachineControl g u) :
    (∀ j < 4, Control.gateByte u ((c.address s).toNat+j) = some 255) ∧
    (∀ k < 6, (c.address s).toNat ≠ 0x451080+4*k → ∀ j < 4,
      Control.gateByte u (0x451080+4*k+j) = Control.gateByte s (0x451080+4*k+j)) ∧
    u.regValue .rdi = s.regValue .rdi := by
  have slot := AddressAt.slot (c.at_reset inv src on pc).1
  obtain ⟨lo,hi,_⟩ := bounds slot
  have rip : s.RIP = BitVec.ofNat 64 c.reset := by
    apply BitVec.eq_of_toNat_eq
    rw [pc]; cases c <;> decide
  have selected := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelWordStep
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.selected_writer) inv on
    (by rw [rip]; cases c <;> decide) run
  have fill := descriptor_clear inv on (rip ▸ c.clear_row) run after selected
  refine ⟨fun j lt => (fill _ (by omega) (by omega)).1 ((c.mayWrite s _).mpr ⟨j,lt,?_⟩),?_,
    reg_kept (pc := c.reset) (by cases c <;> decide +kernel) inv on pc run⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro k hk ne j hj
    apply (fill _ (by omega) (by omega)).2
    rintro hit
    obtain ⟨l,hl,eq⟩ := (c.mayWrite s _).mp hit
    rw [BitVec.toNat_add,BitVec.toNat_ofNat] at eq
    rcases slot with model | ⟨n,hn,atWord⟩
    · rw [model] at eq
      change 0x451080 + 4*k+j = (0x5510dc + l % 2^64) % 2^64 at eq
      omega
    · omega

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.WordClose
