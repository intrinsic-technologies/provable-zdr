import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelWordStep
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelTransfer

/-! # Clearing the model dword hands its descriptor to the guarded close -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem model_operand (bss : BssFdStepSrc) (c : WordClose)
    (which : c = .stopFile ∨ c = .weightsFile) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = c.reset) (bytes : ModelBytes s 2) : s.regValue .rdi = 2 := by
  obtain ⟨pre,e,tail,i,cut,run,sel,loaded,shown,idle⟩ :=
    setter_own (Q := [c.load]) inv src on (by rw [pc]; rcases which with rfl | rfl <;> decide +kernel)
      (by rw [pc]; rcases which with rfl | rfl <;> decide +kernel)
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  have st := run ▸ step_at inv cut
  have ip := List.mem_singleton.mp loaded
  have preserved := bss prior old st (fun j _ _ hit => by
    have member : e.before.RIP.toNat ∈ bssFdWriterPCs.map BitVec.toNat := List.mem_map_of_mem hit
    rw [ip] at member
    rcases which with rfl | rfl <;> exact absurd member (by decide +kernel)) (fun _ _ never => nomatch never)
  have idleBytes := idle_words bss inv src cut idle (Control.activeContext on.1 on.2)
  have before : ModelBytes e.before 2 := by
    intro j lt
    have tag : BssFdAddress (0x5510dc+j) := .inr (.inr ⟨by omega,by omega⟩)
    rw [← preserved _ tag,← idleBytes _ tag]
    exact bytes j lt
  obtain ⟨address,reg⟩ := c.load_effect prior old sel ip st
  have addr : c.address e.before = 0x5510dc := by rcases which with rfl | rfl <;> exact address
  rw [addr,before.read sel] at reg
  have active : Control.selected e.after := by
    rcases pid1_run_row_or_syscall prior sel st with row | ⟨_,_,_,_,issue⟩
    · exact ⟨row.current.trans sel.1,row.task ▸ sel.2⟩
    · have member : e.before.RIP.toNat ∈ syscallPCs.map BitVec.toNat := List.mem_map_of_mem issue.site
      rw [ip] at member
      rcases which with rfl | rfl <;> exact absurd member (by decide +kernel)
  have cap := Option.some.inj ((Control.activeContext active.1 active.2).symm.trans shown)
  exact (congrArg (fun ctx : ThreadContext => ctx.get .rdi) cap.symm).trans reg

/-- On either clear, a stored descriptor 2 is present in RDI as control reaches
the sign test. The new dword already contains the -1 sentinel. -/
theorem model_clear (bss : BssFdStepSrc) {h s w i u es g} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = 0x4006e8 ∨ s.RIP = 0x40329e) (after : Control.MachineControl g u) :
    ModelBytes u 0xffffffff ∧ (ModelBytes s 2 → ModelTransfer u) := by
  have build (c : WordClose) (which : c = .stopFile ∨ c = .weightsFile) (q : TransferPoint)
      (ip : s.RIP.toNat = c.reset) (row : Pid1Phase.RunRow s u) (next : u.RIP = q.pc)
      (rdi : q.reg = .rdi) (plain : q.guard (ThreadContext.capture u)) :
      ModelBytes u 0xffffffff ∧ (ModelBytes s 2 → ModelTransfer u) := by
    have active : Control.selected u := ⟨row.current.trans on.1,row.task ▸ on.2⟩
    have addr := (c.at_reset inv src on ip).1
    have addr : c.address s = 0x5510dc := by rcases which with rfl | rfl <;> exact addr
    have rip : s.RIP = BitVec.ofNat 64 c.reset := by
      apply BitVec.eq_of_toNat_eq
      rw [ip]; rcases which with rfl | rfl <;> decide
    constructor
    · intro j lt
      have hit := (descriptor_clear inv on (rip ▸ c.clear_row) run after active (0x5510dc+j)
        (by omega) (by omega)).1 ((c.mayWrite s _).mpr ⟨j,lt,by
          rw [addr,BitVec.toNat_add,BitVec.toNat_ofNat]
          change 0x5510dc + j = (0x5510dc + j % 2^64) % 2^64
          omega⟩)
      have ones : ∀ n < 4, storedByte (0xffffffff : BitVec 32) n = 255 := by decide
      rwa [ones _ lt]
    · intro bytes ctx here
      obtain rfl := here_selected active here
      refine ⟨q,next,?_,plain⟩
      rw [rdi]
      exact (reg_kept (pc := c.reset) (by rcases which with rfl | rfl <;> decide +kernel) inv on ip run).trans
        (model_operand bss c which inv src on ip bytes)
  rcases pc with stop | weights
  · have st := F4005f0.step4006e8 inv on stop run
    exact build .stopFile (.inl rfl) .stopTest (congrArg BitVec.toNat stop) st.1 st.2.2.1 rfl trivial
  · have st := F4011a0P08.step40329e inv on weights run
    exact build .weightsFile (.inr rfl) .weightsTest (congrArg BitVec.toNat weights) st.1 st.2.2.1 rfl trivial

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
