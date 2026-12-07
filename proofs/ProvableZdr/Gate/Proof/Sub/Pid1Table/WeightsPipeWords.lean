import ProvableZdr.Gate.Proof.Sub.Pid1Table.PipeCloseBytes
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsCloseWindow
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ResetStores
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P2

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open Census Census.Prov CallSetup WriteCensus Sub.Pid1OpenSites Sub.Pid1FdSources Sub.Kept

def PipeBytesExcludeTwo (s : KernelState) : Prop :=
  ∀ a, 0x451080 ≤ a → a < 0x451098 → Control.gateByte s a ≠ some 2

/-- During the lifetime of slot two the pipe fields cannot acquire its number.
The explicit store cases account for descriptor resets, initialisation and the
different model-file word. -/
theorem pipe_bytes_step_at_reply_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w d u es g}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (run : Engine.step P s d = .next u es)
    (next : Control.MachineControl g u)
    (held : ∀ ans call, d = .reply ans → s.external.pendingSyscall? pid1 = some call →
      Engine.syscallNumber call.entry.context = 293 → (pid1FdLedger h 2).isSome = true)
    (before : ∀ i, d = .run i → Control.selected s → s.RIP ≠ 0x4000a7)
    (old : PipeBytesExcludeTwo s) : PipeBytesExcludeTwo u := by
  intro a lo hi
  by_cases stores : ∃ i, d = .run i ∧ Control.selected s ∧ s.RIP ∈ bssFdWriterPCs
  · obtain ⟨i,rfl,on,writer⟩ := stores
    have away (base len : Nat) (disj : base + len ≤ 0x451080 ∨ 0x451098 ≤ base)
        (bound : base + len < 2^64) : ¬ (WriteKind.const (BitVec.ofNat 64 base) len).MayWrite s a := by
      rintro ⟨j,hj,eq⟩
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq
      omega
    by_cases active : s.RIP = 0x400b56
    · rw [(W400980P0.write400b56 inv on active run).1 a (away 0x44e001 1 (.inl (by decide)) (by decide))]
      exact old _ lo hi
    by_cases model : s.RIP = 0x400ff3
    · rw [(W400980P2.write400ff3 inv on model run).1 a (away 0x5510dc 4 (.inr (by decide)) (by decide))]
      exact old _ lo hi
    have covers : ∀ p ∈ bssFdWriterPCs, p ≠ 0x4000a7 → p ≠ 0x400ff3 → p ≠ 0x400b56 →
        p ∈ descriptorClears.map Prod.fst := by decide +kernel
    obtain ⟨⟨p,k⟩,clear,ip⟩ := List.mem_map.mp (covers _ writer (before i rfl on) model active)
    change p = s.RIP at ip
    rw [ip] at clear
    have selected : Control.selected u := by
      rcases pid1_run_row_or_syscall inv on run with row | ⟨_,_,_,_,call⟩
      · exact ⟨row.current.trans on.1,row.task ▸ on.2⟩
      · exact (of_decide_eq_true (List.all_eq_true.mp
          (show bssFdWriterPCs.all (fun p => decide (p ∉ syscallPCs)) = true from by decide +kernel) _ writer) call.site).elim
    obtain ⟨fill,keep⟩ := descriptor_clear inv on clear run next selected a (by omega) (by omega)
    by_cases hit : k.MayWrite s a
    · rw [fill hit]; decide
    · rw [keep hit]; exact old _ lo hi
  by_cases pipe : ∃ ans call, d = .reply ans ∧ s.external.pendingSyscall? pid1 = some call ∧
      Engine.syscallNumber call.entry.context = 293
  · obtain ⟨_,_,rfl,pending,nr⟩ := pipe
    exact pipe_reply_keeps_byte_ne_two_of_agreement agree inv src pending nr run (held _ _ rfl pending nr)
      (by unfold Pid1BssAddress; omega) (old _ lo hi)
  rw [bss inv src run (fun i eq on hit => stores ⟨i,eq,on,hit⟩)
    (fun ans ref eq got nr => pipe ⟨ans,ref,eq,got,nr⟩) a (.inr (.inl ⟨lo,hi⟩))]
  exact old _ lo hi

end ProvableZdr.Gate.Proof.Sub.Pid1Table
