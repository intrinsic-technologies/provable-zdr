import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LowBytes
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P2

/-! # Preservation of the seven descriptor low bytes at one machine step -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude
open X86Proofs CallSetup Census Sub.Kept Sub.Pid1OpenSites WriteCensus

private theorem file_stored {s : KernelState} {g} (machine : Control.MachineControl g s)
    (on : Control.selected s) (word : memLoad s.external 0x5510dc 32 = 2) :
    Control.gateByte s 0x5510dc = some 2 := by
  obtain ⟨ref,_,_⟩ := machine.user on
  obtain ⟨b,got⟩ := Option.isSome_iff_exists.mp (machine.images.gateBssReadable (Option.get_mem ref.present)
    (addr := 0x5510dc) (by decide) (by decide))
  have byte := Launch.selected_gateByte_memByte on (a := 0x5510dc) got
  have eq := storedByte_memLoad s.external 0x5510dc 0 (n := 32) (by decide)
  rw [word] at eq
  have same : b = 2 := byte.symm.trans eq.symm
  exact same ▸ got

/-- The ACTIVE store touches the control byte and preserves all seven word values. -/
theorem activated_low {s h w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400b56) (step : Engine.step P s (.run i) = .next u es) : LowBytes u := by
  intro a mem
  have addr := fdWord_byte mem
  have away : ¬ (WriteKind.const 0x44e001 1).MayWrite s a := by
    rintro ⟨j,small,rfl⟩
    obtain rfl : j = 0 := by omega
    rcases addr with h | h <;> revert h <;> decide
  exact ⟨255,(W400980P0.write400b56 inv on pc step).1 a away |>.trans
    (init_fd_bytes inv src on (congrArg BitVec.toNat pc) _ addr),by decide⟩

/-- Apart from the terminal wipe, every listed writer restores -1, stores the
verified model descriptor 2, or updates the separate ACTIVE byte. -/
private theorem writer_low_of_agreement (agree : SourceAgreement) {h s w i u es g}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (writer : s.RIP ∈ bssFdWriterPCs) (before : s.RIP ≠ 0x4000a7)
    (run : Engine.step P s (.run i) = .next u es) (after : Control.MachineControl g u)
    (old : LowBytes s) : LowBytes u := by
  have notSys : s.RIP ∉ syscallPCs := of_decide_eq_true (List.all_eq_true.mp
    (show bssFdWriterPCs.all (fun p => decide (p ∉ syscallPCs)) = true from by decide +kernel) _ writer)
  have selected : Control.selected u := by
    rcases pid1_run_row_or_syscall inv on run with row | ⟨_,_,_,_,issued⟩
    · exact ⟨row.current.trans on.1,row.task ▸ on.2⟩
    · exact (notSys issued.site).elim
  by_cases active : s.RIP = 0x400b56
  · exact activated_low inv src on active run
  intro a mem
  obtain ⟨b,got,low⟩ := old _ mem
  have addr := fdWord_byte mem
  by_cases create : s.RIP = 0x400ff3
  · by_cases model : a = 0x5510dc
    · exact ⟨2,model ▸ file_stored after selected (ModelOpen.create_word_stored_of_agreement agree inv src on create run),by decide⟩
    · have away : ¬ (WriteKind.const 0x5510dc 4).MayWrite s a := by
        rintro ⟨j,small,eq⟩
        simp only [fdWords,List.mem_cons,List.not_mem_nil,or_false] at mem
        rw [BitVec.toNat_add,BitVec.toNat_ofNat] at eq
        change a = (0x5510dc + j % 2^64) % 2^64 at eq
        omega
      exact ⟨b,((W400980P2.write400ff3 inv on create run).1 a away).trans got,low⟩
  have cover : ∀ p ∈ bssFdWriterPCs, p ≠ 0x4000a7 → p ≠ 0x400ff3 → p ≠ 0x400b56 →
      p ∈ descriptorClears.map Prod.fst := by decide +kernel
  obtain ⟨⟨p,k⟩,clear,eq⟩ := List.mem_map.mp (cover _ writer before create active)
  change p = s.RIP at eq
  rw [eq] at clear
  have lower : 0x408000 ≤ a := by rcases addr with h | h <;> omega
  have upper : a < 0x554728 := by rcases addr with h | h <;> omega
  obtain ⟨fill,unchanged⟩ := descriptor_clear inv on clear run after selected a lower upper
  by_cases hit : k.MayWrite s a
  · exact ⟨255,fill hit,by decide⟩
  · exact ⟨b,(unchanged hit).trans got,low⟩

theorem lowBytes_step_of_pipe_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w d u es g}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (after : Control.MachineControl g u)
    (before : ∀ i, d = .run i → Control.selected s → s.RIP ≠ 0x4000a7)
    («slots» : ∀ ans call, d = .reply ans → s.external.pendingSyscall? pid1 = some call →
      Engine.syscallNumber call.entry.context = 293 →
      (pid1FdLedger h 0).isSome = true ∧ (pid1FdLedger h 1).isSome = true)
    (old : LowBytes s) : LowBytes u := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s ∧ s.RIP ∈ bssFdWriterPCs
  · obtain ⟨i,rfl,on,writer⟩ := own
    exact writer_low_of_agreement agree inv src on writer (before i rfl on) step after old
  by_cases pipe : ∃ ans call, d = .reply ans ∧ s.external.pendingSyscall? pid1 = some call ∧
      Engine.syscallNumber call.entry.context = 293
  · obtain ⟨_,_,rfl,pending,nr⟩ := pipe
    obtain ⟨zero,one⟩ := «slots» _ _ rfl pending nr
    exact lowBytes_pipe_of_agreement agree inv src pending nr step zero one old
  intro a mem
  obtain ⟨b,got,bound⟩ := old _ mem
  exact ⟨b,(bss inv src step (fun i eq on hit => own ⟨i,eq,on,hit⟩)
    (fun ans call eq pend nr => pipe ⟨ans,call,eq,pend,nr⟩) a (.inr (fdWord_byte mem))).trans got,bound⟩

theorem lowBytes_step_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w d u es g}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (after : Control.MachineControl g u)
    (before : ∀ i, d = .run i → Control.selected s → s.RIP ≠ 0x4000a7)
    (zero : (pid1FdLedger h 0).isSome = true) (one : (pid1FdLedger h 1).isSome = true)
    (old : LowBytes s) : LowBytes u :=
  lowBytes_step_of_pipe_of_agreement agree bss inv src step after before (fun _ _ _ _ _ => ⟨zero,one⟩) old

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
