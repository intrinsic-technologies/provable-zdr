import ProvableZdr.Gate.Proof.ReadyPreludeRows
import ProvableZdr.Gate.Proof.PhaseCallerFrames
import ProvableZdr.Gate.Proof.SealTraceIncoming

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser CallSetup

/-- The measured path from gate_phase entry to the READY seal call. -/
def readySealPath : InstructionPath := ⟨fun j => readyPrepPC (9+j),27⟩

private theorem ready_jump_away {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x4012a8)
    (step : Engine.step P s (.run i) = .next u es) : ¬ parentAt u 0x4012ad := by
  have mem : ((0x4012a8 : BitVec 64),JumpForm.jmp32 0x4530) ∈ Receive.reqEndJumps := by simp [Receive.reqEndJumps]
  obtain ⟨on,_,_,jump | ⟨no,_⟩⟩ := Receive.reqEnd_jump_step mem inv.endpoint.refined.machine sel pc step
  · rintro ⟨ctx,found,atPC⟩
    cases Option.some.inj ((Control.activeContext on.1 on.2).symm.trans found)
    have next : u.RIP = 0x4057dd := jump
    change u.RIP = 0x4012ad at atPC
    rw [next] at atPC
    contradiction
  · cases no

set_option maxRecDepth 8192 in
private theorem ready_seal_incoming (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv) :
    NoExceptionalIncoming readySealPath := by
  let prev (j : Fin 27) := if j.val = 10 then 0x4012a8 else (readySealPath.pc j.val).toNat
  apply seal_trace_incoming coverage machine readySealPath prev (by unfold SealTraceRows; decide +kernel)
  intro j h s w i u es inv sel before step arrived
  by_cases special : j.val = 10
  · have wrong : s.RIP = 0x4012a8 := BitVec.toNat_inj.mp (by simpa [prev,special] using before)
    have target : readySealPath.pc (j.val+1) = 0x4012ad := by rw [special]; rfl
    exact (ready_jump_away inv sel wrong step (target ▸ arrived)).elim
  · exact BitVec.toNat_inj.mp (by simpa [prev,special] using before)

/-- Reverse the actual READY path across the dispatcher's taken branch. Every
parent instruction in the suffix is in the measured prologue or seal setup. -/
theorem ready_seal_entry_history (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401319) :
    ∃ past body, h = past ++ body ∧ body.filterMap parentInstruction = (List.range 27).map readySealPath.pc ∧
      ∀ e ∈ body, ∃ addr, parentAt e.before addr := by
  have away : ∀ j : Fin 27, readySealPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  exact NoExceptionalIncoming.visible_history (p := readySealPath) (ready_seal_incoming coverage machine) inv (fun n lt => away ⟨n,lt⟩)
    (k := 27) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩

private theorem phase_caller_trace_history (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (pcs : List (BitVec 64)) (firstPC : pcs = 0x4011a0 :: pcs.tail)
    (keeps : ∀ addr ∈ pcs, gateKeepsFrames addr.toNat = true)
    {h s w} (inv : Invariant installed h s w)
    (history : ∃ past dispatch, h = past ++ dispatch ∧ dispatch.filterMap parentInstruction = pcs ∧
      ∀ e ∈ dispatch, ∃ addr, parentAt e.before addr) :
    ∃ (site : PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction =
        ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
          pcs ∧
      (∀ x ∈ body, ∃ addr, parentAt x.before addr) ∧
      [0x400025,(site.callPC + 5).toNat] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  obtain ⟨past,dispatch,split,trace,visible⟩ := history
  have consTrace : dispatch.filterMap parentInstruction =
      0x4011a0 :: pcs.tail := trace.trans firstPC
  obtain ⟨idle,e,rest,parts,_,first,later⟩ := List.filterMap_eq_cons_iff.mp consTrace
  have cut : h = (past ++ idle) ++ e :: rest := by rw [split,parts,List.append_assoc]
  have dst := cut ▸ inv
  obtain ⟨v,archive⟩ := dst.prefix (past ++ idle).length e (by simp)
  have src : Invariant installed (past ++ idle) e.before v := by
    simpa only [List.take_append_of_le_length (Nat.le_refl _),List.take_length] using archive
  obtain ⟨_,_,on,atEntry⟩ := parentInstruction_source first
  obtain ⟨site,pre,mainBody,mainCut,mainTrace,mainVisible⟩ :=
    (gate_phase_session_history coverage src ⟨_,Control.activeContext on.1 on.2,atEntry⟩).resolve_right
      (Receive.phaseEntryVisible_of_machine machine src on atEntry)
  have joined : h = pre ++ (mainBody ++ e :: rest) := by rw [cut,mainCut,List.append_assoc]
  have recorded : (mainBody ++ e :: rest).filterMap parentInstruction =
      ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
        pcs := by
    rw [List.filterMap_append,mainTrace,List.filterMap_cons,first,later]
    exact congrArg (_ ++ ·) firstPC.symm
  refine ⟨site,pre,mainBody ++ e :: rest,joined,recorded,?_,?_⟩
  · intro x mem
    exact (List.mem_append.mp mem).elim (mainVisible x)
      (fun inBody => visible x (parts ▸ List.mem_append_right idle inBody))
  · rw [joined]
    apply phase_caller_frames_of_trace site (pcs) (joined ▸ inv) recorded
    exact keeps

/-- At the READY AES call, the measured main caller and both outstanding
continuations come from the same execution suffix. -/
theorem ready_seal_caller_history (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401319) :
    ∃ (site : PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction =
        ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
          (List.range 27).map readySealPath.pc ∧
      (∀ x ∈ body, ∃ addr, parentAt x.before addr) ∧
      [0x400025,(site.callPC + 5).toNat] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  apply phase_caller_trace_history coverage machine _ rfl _ inv (ready_seal_entry_history coverage machine inv sel pc)
  exact List.all_eq_true.mp (by decide +kernel)

/-- The REP opcode branch is reached through the same measured prologue, with
the actual main caller still on the stack. -/
theorem reply_guard_caller_history (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4012b3) :
    ∃ (site : PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction =
        ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
          (List.range 12).map readySealPath.pc ∧
      (∀ x ∈ body, ∃ addr, parentAt x.before addr) ∧
      [0x400025,(site.callPC + 5).toNat] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  let pcs := (List.range 12).map readySealPath.pc
  have keeps : ∀ addr ∈ pcs, gateKeepsFrames addr.toNat = true :=
    List.all_eq_true.mp (by decide +kernel)
  apply phase_caller_trace_history coverage machine pcs rfl keeps inv
  have away : ∀ j : Fin 27, readySealPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  exact NoExceptionalIncoming.visible_history (p := readySealPath) (ready_seal_incoming coverage machine) inv
    (fun n lt => away ⟨n,lt⟩) (k := 12) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩

/-! ## The same histories from one history's transfers and earlier machine invariants -/

set_option maxRecDepth 8192 in
theorem ready_seal_incoming_on {h s w} (transfers : PriorTransfers h)
    (machine : ∀ x ∈ h, MachineInv x.before) (inv : Invariant installed h s w) :
    ¬ ExceptionalIncoming h readySealPath := by
  let prev (j : Fin 27) := if j.val = 10 then 0x4012a8 else (readySealPath.pc j.val).toNat
  refine seal_trace_incoming_on readySealPath prev (by unfold SealTraceRows; decide +kernel) ?_
    transfers machine inv
  intro j h s w i u es inv sel before step arrived
  by_cases special : j.val = 10
  · have wrong : s.RIP = 0x4012a8 := BitVec.toNat_inj.mp (by simpa [prev,special] using before)
    have target : readySealPath.pc (j.val+1) = 0x4012ad := by rw [special]; rfl
    exact (ready_jump_away inv sel wrong step (target ▸ arrived)).elim
  · exact BitVec.toNat_inj.mp (by simpa [prev,special] using before)

private theorem phase_caller_trace_history_on
    (pcs : List (BitVec 64)) (firstPC : pcs = 0x4011a0 :: pcs.tail)
    (keeps : ∀ addr ∈ pcs, gateKeepsFrames addr.toNat = true)
    {h s w} (transfers : PriorTransfers h) (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w)
    (history : ∃ past dispatch, h = past ++ dispatch ∧ dispatch.filterMap parentInstruction = pcs ∧
      ∀ e ∈ dispatch, ∃ addr, parentAt e.before addr) :
    ∃ (site : PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction =
        ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
          pcs ∧
      (∀ x ∈ body, ∃ addr, parentAt x.before addr) ∧
      [0x400025,(site.callPC + 5).toNat] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  obtain ⟨past,dispatch,split,trace,visible⟩ := history
  have consTrace : dispatch.filterMap parentInstruction =
      0x4011a0 :: pcs.tail := trace.trans firstPC
  obtain ⟨idle,e,rest,parts,_,first,later⟩ := List.filterMap_eq_cons_iff.mp consTrace
  have cut : h = (past ++ idle) ++ e :: rest := by rw [split,parts,List.append_assoc]
  have dst := cut ▸ inv
  obtain ⟨v,archive⟩ := dst.prefix (past ++ idle).length e (by simp)
  have src : Invariant installed (past ++ idle) e.before v := by
    simpa only [List.take_append_of_le_length (Nat.le_refl _),List.take_length] using archive
  have whole : PriorTransfers ((past ++ idle) ++ e :: rest) := by rw [←cut]; exact transfers
  have priorT : PriorTransfers (past ++ idle) := by
    exact @PriorTransfers.prefix (past ++ idle) (e :: rest) whole
  have priorM : ∀ x ∈ past ++ idle, MachineInv x.before := fun x mem =>
    machine x (by rw [cut]; exact List.mem_append_left _ mem)
  obtain ⟨_,_,on,atEntry⟩ := parentInstruction_source first
  obtain ⟨site,pre,mainBody,mainCut,mainTrace,mainVisible⟩ :=
    (gate_phase_session_history_on priorT src ⟨_,Control.activeContext on.1 on.2,atEntry⟩).resolve_right
      (Receive.phaseEntryVisible_on priorM src)
  have joined : h = pre ++ (mainBody ++ e :: rest) := by rw [cut,mainCut,List.append_assoc]
  have recorded : (mainBody ++ e :: rest).filterMap parentInstruction =
      ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
        pcs := by
    rw [List.filterMap_append,mainTrace,List.filterMap_cons,first,later]
    exact congrArg (_ ++ ·) firstPC.symm
  refine ⟨site,pre,mainBody ++ e :: rest,joined,recorded,?_,?_⟩
  · intro x mem
    exact (List.mem_append.mp mem).elim (mainVisible x)
      (fun inBody => visible x (parts ▸ List.mem_append_right idle inBody))
  · rw [joined]
    apply phase_caller_frames_of_trace site (pcs) (joined ▸ inv) recorded
    exact keeps

/-- `reply_guard_caller_history` from one history's transfers and earlier machine invariants. -/
theorem reply_guard_caller_history_on {h s w} (transfers : PriorTransfers h)
    (machine : ∀ x ∈ h, MachineInv x.before) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x4012b3) :
    ∃ (site : PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction =
        ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
          (List.range 12).map readySealPath.pc ∧
      (∀ x ∈ body, ∃ addr, parentAt x.before addr) ∧
      [0x400025,(site.callPC + 5).toNat] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  let pcs := (List.range 12).map readySealPath.pc
  have keeps : ∀ addr ∈ pcs, gateKeepsFrames addr.toNat = true :=
    List.all_eq_true.mp (by decide +kernel)
  apply phase_caller_trace_history_on pcs rfl keeps transfers machine inv
  have away : ∀ j : Fin 27, readySealPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  exact noExceptional_visible_history (ready_seal_incoming_on transfers machine inv) inv
    (fun n lt => away ⟨n,lt⟩) (k := 12) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩

end ProvableZdr.Gate.Proof
