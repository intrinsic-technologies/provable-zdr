import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupWrappers

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine
open CryptoBridge Kept CallSetup Census Census.Prov Pid1Prov Pid1OpenSites.NoChild X86Proofs

private theorem afterReturn (k : PrepCall) (atCall : AtPC k.caller) {h s w pre e idle v i f pc target retPC}
    (inv : Invariant installed h s w) (cut : h = pre ++ e :: idle) (prior : Invariant installed pre e.before v)
    (run : e.decision = .run i) (on : Control.selected e.before)
    (ran : Engine.step P e.before (.run i) = .next e.after e.events) (head : (callStack pre).head? = some f)
    (cont : f.continuation.toNat = k.caller + 5) (quiet : ∀ x ∈ idle, idleAt x target)
    (solo : Solo pid1 e.before) (ip : e.before.RIP = pc)
    (ret : pc = 0x400117 ∨ pc = 0x400170 ∨ pc = 0x400234) (site : pc.toNat = k.issue + 2)
    (rsp : e.before.regValue .rsp = 0x4479c8) (slot : Launch.SlotWord e.before retPC)
    (good : GoodResult k.number (s.regValue .rax).toInt) : ActiveSetupPassed h := by
  obtain ⟨su,_,_,regs,_,_,_⟩ := Launch.wrapper_ret_step prior solo ret ip rsp slot ran
  obtain ⟨_,view,_⟩ := passive_path (last_segment (e := e) (cut ▸ inv.reached)).2 su (fun x m => (quiet x m).1)
  have reg : e.after.regValue .rax = e.before.regValue .rax := regs 0 (by decide)
  rw [Receive.register_view view,reg] at good
  rw [cut]; apply carry _ (k.atReturn atCall prior on (ip ▸ site) head cont good)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | m
  · apply safe_of_other; simp [Edge.call,run]
  · obtain ⟨ctx,shown,_⟩ := (quiet x m).2.1
    exact safe_of_other (fun c seen who => (SealSite.no_call_of_shown shown seen who).elim)

/-- At each pipe continuation a nonnegative RAX is the successful result of that specific allocation. -/
theorem pipeCont (k : PrepCall) (isPipe : k = .inputPipe ∨ k = .outputPipe ∨ k = .statusPipe)
    (atCall : AtPC k.caller) {h s w target} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = target) (after : target.toNat = k.caller + 5) (sign : (s.regValue .rax).msb = false) :
    ActiveSetupPassed h := by
  have mem : target.toNat ∈ [0x402c1b,0x402c33,0x402c44] := by
    rw [after]; rcases isPipe with rfl | rfl | rfl <;> decide
  have valid := (by decide : ∀ n ∈ [0x402c1b,0x402c33,0x402c44], n ∈ prepSyscallContinuations) _ mem
  obtain ⟨front,r,idle,_,_,f,older,cut,before,run,sel,ran,_,op,stack,_,cont,quiet⟩ :=
    lastPrepReturn_of_table inv inv.sourceFacts valid ⟨_,Control.activeContext on.1 on.2,pc⟩
  have head : (callStack front).head? = some f := by rw [stack]; rfl
  have atCaller : f.continuation.toNat ∈ [0x402c1b,0x402c33,0x402c44] := cont ▸ mem
  cases pipeFrameStage_of_table (preparationHistory_of_source inv inv.sourceFacts cut) head atCaller with
  | before _ _ _ st _ _ =>
    have absent := (by decide +kernel : ∀ n ∈ [0x400100,0x400105,0x400107,0x40010a,0x40010d,0x400110,0x400115],
      Qemu.image.byte (0x23000+(n-0x400000)) ≠ 0xc3) _ (List.mem_map_of_mem (f := BitVec.toNat) st.pc)
    exact (absent op.2.2).elim
  | pending _ _ pend =>
    obtain ⟨c,_⟩ := pend.call
    exact (pwNotSelected sel c).elim
  | returned solo ip rsp sw =>
    have site : (0x400117 : BitVec 64).toNat = k.issue + 2 := by
      rcases isPipe with rfl | rfl | rfl <;> rfl
    apply afterReturn k atCall inv cut before run sel ran head (cont ▸ after) quiet solo ip (.inl rfl) site rsp sw
    have nonneg := BitVec.toInt_nonneg_of_msb_false sign
    rcases isPipe with rfl | rfl | rfl <;> simp [GoodResult,PrepCall.number,nonneg]

/-- The input write must have transferred a positive number of bytes. -/
theorem writeCont (atCall : AtPC 0x403379) {h s w} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x40337e) (value : 0 < (s.regValue .rax).toInt) : ActiveSetupPassed h := by
  obtain ⟨front,r,idle,_,_,f,older,cut,before,run,sel,ran,_,op,stack,_,cont,quiet⟩ :=
    lastPrepReturn_of_table (target := 0x40337e) inv inv.sourceFacts (by decide)
      ⟨_,Control.activeContext on.1 on.2,pc⟩
  have head : (callStack front).head? = some f := by rw [stack]; rfl
  cases writeFrameStage_of_table (preparationHistory_of_source inv inv.sourceFacts cut) head cont with
  | before _ pcs =>
    have absent := (by decide +kernel : ∀ n ∈ [0x400160,0x400163,0x400166,0x400169,0x40016e],
      Qemu.image.byte (0x23000+(n-0x400000)) ≠ 0xc3) _ (List.mem_map_of_mem (f := BitVec.toNat) pcs)
    exact (absent op.2.2).elim
  | pending _ _ _ _ pend =>
    obtain ⟨c,_⟩ := pend.call
    exact (pwNotSelected sel c).elim
  | returned solo ip rsp sw =>
    exact afterReturn .inputWrite atCall inv cut before run sel ran head (by rw [cont]; rfl) quiet solo ip
      (.inr (.inl rfl)) rfl rsp sw (by simp [GoodResult,PrepCall.number,value])

end ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
