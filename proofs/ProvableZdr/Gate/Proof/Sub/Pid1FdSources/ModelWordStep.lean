import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ResetOperands
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateStore
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PreparedPair

/-! # The model dword through ordinary instructions and descriptor replies -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86Proofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites WriteCensus

def ModelBytes (s : KernelState) (v : BitVec 32) : Prop :=
  ∀ j < 4, Control.gateByte s (0x5510dc + j) = some (storedByte v j)

theorem ModelBytes.read {s v} (bytes : ModelBytes s v) (on : Control.selected s) :
    memLoad s.external 0x5510dc 32 = v := by
  apply storedByte_injective (by decide)
  intro j hj
  have small : j < 4 := hj
  have addr : ((0x5510dc : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x5510dc + j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; change (0x5510dc + j % 2^64) % 2^64 = _; omega
  exact (storedByte_memLoad s.external 0x5510dc j hj).trans
    (Launch.selected_gateByte_memByte on (addr ▸ bytes j small))

private theorem selected_writer {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (writer : s.RIP ∈ bssFdWriterPCs) (run : Engine.step P s (.run i) = .next u es) : Control.selected u := by
  rcases pid1_run_row_or_syscall inv on run with row | ⟨_,_,_,_,issue⟩
  · exact ⟨row.current.trans on.1,row.task ▸ on.2⟩
  · exact (of_decide_eq_true (List.all_eq_true.mp
      (show bssFdWriterPCs.all (fun p => decide (p ∉ syscallPCs)) = true from by decide +kernel) _ writer) issue.site).elim

theorem create_model_bytes_of_agreement (agree : SourceAgreement) {h s w i u es g} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x400ff3)
    (step : Engine.step P s (.run i) = .next u es) (after : Control.MachineControl g u) : ModelBytes u 2 := by
  have active := selected_writer inv on (by rw [pc]; decide) step
  intro j lt
  exact Receive.weights_bss_word_byte after active 0x5510dc 2 (create_word_stored_of_agreement agree inv src on pc step)
    j lt (by change 0x408000 ≤ 0x5510dc + j; omega) (by change 0x5510dc + j < 0x554728; omega)

private def pipeClears : List WordClose := [.requestLoop,.stopLoop,.inputWrite,.inputRead,.outputWrite,.markerWrite,.overflowLoop]

private theorem pipe_clear_away {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) {c : WordClose} (pipe : c ∈ pipeClears) (pc : s.RIP.toNat = c.reset)
    {j} (lt : j < 4) : ¬ c.kind.MayWrite s (0x5510dc + j) := by
  have boundOf (a : BitVec 64) (addr : c.AddressAt a) : a.toNat ≤ 0x451094 := by
    simp only [pipeClears,List.mem_cons,List.not_mem_nil,or_false] at pipe
    rcases pipe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [WordClose.AddressAt] at addr
    all_goals first | (rcases addr with ⟨k,hk,eq⟩; omega) | (subst a; decide)
  have bound := boundOf _ (c.at_reset inv src on pc).1
  rintro hit
  obtain ⟨k,hk,eq⟩ := (c.mayWrite s _).mp hit
  rw [BitVec.toNat_add,BitVec.toNat_ofNat] at eq
  omega

/-- Only creating the descriptor, clearing the model word, and the terminal
wipe may change these four bytes. This includes partial copies on pipe errors. -/
theorem model_bytes_keep (bss : BssFdStepSrc) {h s w d u es g}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (after : Control.MachineControl g u)
    (outside : ∀ i, d = .run i → Control.selected s →
      s.RIP.toNat ∉ [0x4000a7,0x4006e8,0x400b20,0x400ff3,0x40329e]) :
    ∀ j < 4, Control.gateByte u (0x5510dc+j) = Control.gateByte s (0x5510dc+j) := by
  intro j lt
  have tag : BssFdAddress (0x5510dc+j) := .inr (.inr ⟨by omega,by omega⟩)
  by_cases own : ∃ i, d = .run i ∧ Control.selected s ∧ s.RIP ∈ bssFdWriterPCs
  · obtain ⟨i,rfl,on,writer⟩ := own
    have ex := outside i rfl on
    have split : ∀ p ∈ bssFdWriterPCs.map BitVec.toNat, p ∉ [0x4000a7,0x4006e8,0x400b20,0x400ff3,0x40329e] →
        p ∈ [0x400b2a,0x400b35,0x400b40,0x400b56] ∨
        ∃ c ∈ pipeClears, p = c.reset := by decide +kernel
    rcases split _ (List.mem_map_of_mem writer) ex with init | ⟨c,member,pc⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at init
      have away (base width : Nat) (low : base + width < 0x5510dc) :
          ¬ (WriteKind.const (BitVec.ofNat 64 base) width).MayWrite s (0x5510dc + j) := by
        rintro ⟨k,hk,eq⟩
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq
        omega
      rcases init with pc | pc | pc | pc
      · exact (W400980P0.write400b2a inv on (BitVec.eq_of_toNat_eq pc) step).1 _ (away 0x451080 8 (by decide))
      · exact (W400980P0.write400b35 inv on (BitVec.eq_of_toNat_eq pc) step).1 _ (away 0x451088 8 (by decide))
      · exact (W400980P0.write400b40 inv on (BitVec.eq_of_toNat_eq pc) step).1 _ (away 0x451090 8 (by decide))
      · exact (W400980P0.write400b56 inv on (BitVec.eq_of_toNat_eq pc) step).1 _ (away 0x44e001 1 (by decide))
    · have ip : s.RIP = BitVec.ofNat 64 c.reset := by
        apply BitVec.eq_of_toNat_eq
        rw [pc]; cases c <;> decide
      exact (descriptor_clear inv on (ip ▸ c.clear_row) step after (selected_writer inv on writer step)
        _ (by omega) (by omega)).2 (pipe_clear_away inv src on member pc lt)
  by_cases pipe : ∃ ans call, d = .reply ans ∧ s.external.pendingSyscall? pid1 = some call ∧
      Engine.syscallNumber call.entry.context = 293
  · obtain ⟨_,call,rfl,pending,nr⟩ := pipe
    obtain ⟨_,which,_,ready,_⟩ := PipeSlots.pending_allocation inv src call nr
    obtain ⟨ref,pend,_,buf,_⟩ := ready.call
    cases Option.some.inj (pending.symm.trans pend)
    apply pipe2_keeps src step pending nr _ tag
    right
    rw [buf]
    exact Nat.le_trans (m := 0x5510dc) (by cases which <;> decide) (Nat.le_add_right _ _)
  exact bss inv src step (fun i eq on hit => own ⟨i,eq,on,hit⟩)
    (fun ans call eq pend nr => pipe ⟨ans,call,eq,pend,nr⟩) _ tag

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
