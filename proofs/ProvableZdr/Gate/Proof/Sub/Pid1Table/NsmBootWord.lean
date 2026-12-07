import ProvableZdr.Gate.Proof.Sub.Pid1Table.PrevInstruction
import ProvableZdr.Gate.Census.Prov.WordMemory

/-! The descriptor returned by the boot NSM open is the value written to CONFIG. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude
open Census Census.Prov CallSetup Sub.Kept Sub.Pid1FdSources Sub.Pid1OpenSites X86Proofs

private theorem boot_nsm_slot (frame : Pid1FdsFrame) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400a9f) : NsmOnly (pid1FdLedger h) :=
  boot_claim frame inv src .df (here_capture sel)
    ⟨⟨0x400a9f,0x400aa7,[]⟩, by simp [BootRow.row,bootDF],
      by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩

private theorem boot_nsm_choice (frame : Pid1FdsFrame) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400a99) : Opened NsmOnly (s.regValue .rax) (pid1FdLedger h) := by
  change BootRow.claim .r3 (pid1FdLedger h) (ThreadContext.capture s).get
  exact boot_claim (ctx := ThreadContext.capture s) frame inv src .r3 (here_capture sel)
    ⟨⟨0x400a8d,0x400a99,[]⟩, by simp [BootRow.row,bootR3],
      by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩

private theorem nsm_choice_incoming : incomingOnly 0x400a9f [0x400a99] = true := by decide +kernel

theorem boot_nsm_result (frame : Pid1FdsFrame) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400a9f) : s.regValue .rax = 0 := by
  have held := boot_nsm_slot frame inv src sel pc
  obtain ⟨pre,e,_,_,_,_,prior,source,_,on,ip,step,cap,ledger,_⟩ :=
    prev_instruction (q := 0x400a99) inv src sel pc nsm_choice_incoming (by decide +kernel) (by decide +kernel) (by decide)
  have result := boot_nsm_choice frame prior source on ip
  rcases result with ⟨_, empty⟩ | ⟨zero, _⟩
  · obtain ⟨f, slot, _⟩ := held.1
    rw [ledger, empty 0] at slot
    contradiction
  · have kept := reg_kept (pc := 0x400a99) (reg := .rax) (by decide +kernel) prior on
      (congrArg BitVec.toNat ip) step
    exact (congrArg (fun c : ThreadContext => c.get .rax) cap).trans (kept.trans zero)

theorem nsm_register_saved (frame : Pid1FdsFrame) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x400a9f) (step : Engine.step P s (.run i) = .next u es) : u.regValue .r14 = 0 := by
  have moved : u.regValue .r14 = s.regValue .rax :=
    (F400980P0.row400a9f.step inv.endpoint.refined.machine on pc step).1.writes
  exact moved.trans (boot_nsm_result frame inv src on pc)

end ProvableZdr.Gate.Proof.Sub.Pid1Table
