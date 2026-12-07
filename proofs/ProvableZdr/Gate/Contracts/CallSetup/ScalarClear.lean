import ProvableZdr.Gate.Contracts.CallSetup.ScalarCopyGuard
import ProvableZdr.Gate.Contracts.CallSetup.CensusPath

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Receive Census

private def clearPath : InstructionPath :=
  ⟨fun j => if j ≤ 73 then BitVec.ofNat 64 (0x401591 + 8*j) else 0x4017db,74⟩

private def branchPath : InstructionPath := ⟨fun j => if j = 0 then 0x4017db else 0x4017f0,1⟩

private def clearOp (j : Nat) : LoadOp :=
  .movM8Imm8 (.sib 4 none 0 (.d32 (BitVec.ofNat 32 (0x1e0+j)))) 0

set_option maxRecDepth 8192 in
private theorem clearStore (j : Fin 73) {h s i u es} (m : Control.MachineControl h s)
    (act : Control.selected s) (ip : s.RIP = clearPath.pc j.val)
    (step : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.regValue .rax = s.regValue .rax ∧
    ∀ n < 32, Control.gateByte u (0x447a50+n) = Control.gateByte s (0x447a50+n) := by
  have stk : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (m.dispatcher.stack _ (Control.activeContext act.1 act.2) (.inl (by
      change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4
      rw [ip]
      exact (by decide +kernel : ∀ n : Fin 73, 0x4011b1 ≤ (clearPath.pc n.val).toNat ∧
        (clearPath.pc n.val).toNat ≤ 0x4057e4) j)))
  let a : BitVec 64 := s.regValue .rsp + (BitVec.ofNat 32 (0x1e0+j.val)).signExtend 64
  have addr : a.toNat = 0x447bb0+j.val := by
    dsimp only [a]
    rw [stk]
    exact (by decide +kernel : ∀ n : Fin 73,
      ((0x4479d0 : BitVec 64) + (BitVec.ofNat 32 (0x1e0+n.val)).signExtend 64).toNat = 0x447bb0 + n.val) j
  have safe : (clearOp j.val).memPre (clearPath.pc j.val) s := by
    change 0x408000 ≤ a.toNat ∧ a.toNat + 1 ≤ 0x554728
    omega
  obtain ⟨_,_,tables,holds,ext⟩ := LoadOp.step m act (clearPath.pc j.val) (clearOp j.val) ((by decide +kernel : ∀ k : Fin 73, checkLoadInsn (clearPath.pc k.val).toNat (clearOp k.val) = true) j) ip safe step
  have bp : u.regValue .rax = s.regValue .rax :=
    holds.agrees.agree (.reg 0) (by
      simp [clearOp,LoadOp.effect,movM8Imm8Effect,storeEffect,Effect.components,Write.component,Operand.component]) rfl
  refine ⟨tables,bp,fun n hn => ?_⟩
  have write : u.external = (applyWrites s [⟨(Operand.mem a : Operand 8), 0⟩]).external := ext
  exact gateByte_outside_single_mem m act write (by omega) (Or.inl (by omega))

private def skipped (j : Nat) (s : KernelState) : Prop :=
  if j ≤ 73 then (s.regValue .rax).setWidth 8 ≠ 0 else (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false

private theorem afterClear {h s w} (cover : GateTransferCoverage)
    (entry : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401591 →
      CopiedScalar h s 0x447a50 ∨ (s.regValue .rax).setWidth 8 ≠ 0)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4017db) :
    CopiedScalar h s 0x447a50 ∨ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := by
  let F j h s := CopiedScalar h s 0x447a50 ∨ skipped j s
  have incoming : NoExceptionalIncoming clearPath := NoExceptionalIncoming.of_transfers
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cover
  refine (historyField_of_path_steps_when (b := clearPath) (fun _ => True) (fun _ => trivial)
    (fun _ => incoming) 0 F (by decide +kernel) ?_ ?_ trivial inv (k := 74) (by decide) (by decide)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  · intro j hist e view old
    exact old.imp (fun ok => ValidatorSite.Copied.quiet (k := .scalar) ok [_] view)
      (fun bad => by unfold skipped at *; rw [view.cpu]; exact bad)
  · intro j _ hist t c i u es v _ prior act ip prev run after _
    have old : F j.val hist t := by
      by_cases start : j.val = 0
      · rw [start] at ip ⊢
        exact entry prior act ip
      · exact prev (by omega)
    by_cases store : j.val < 73
    · obtain ⟨tables,ax,bytes⟩ := clearStore ⟨j.val,store⟩ prior.endpoint.refined.machine act ip run
      have actU : Control.selected u := by unfold Control.selected; rw [tables]; exact act
      refine ⟨tables,old.imp (fun ok => ValidatorSite.Copied.append (k := .scalar) ok [_] ?_)
        (fun bad => by simpa [skipped,show j.val ≤ 73 by omega,show j.val+1 ≤ 73 by omega,ax] using bad)⟩
      intro b size rb
      apply bytesAt_of_gateBytes after.endpoint.refined.machine actU
      intro n
      change b.size = 32 at size
      rw [bytes n.val (size ▸ n.isLt)]
      exact gateByte_of_bytesAt rb n.val n.isLt
    · have last : j.val = 73 := by have lim : j.val < 74 := j.isLt; omega
      rw [last] at ip old ⊢
      obtain ⟨_,_,tables,hold,ext⟩ := LoadOp.step prior.endpoint.refined.machine act 0x4017d9
        (.testR8R8 0xc0) (by decide +kernel) ip trivial run
      change u.external = t.external at ext
      refine ⟨tables,old.imp (fun ok => ValidatorSite.Copied.append (k := .scalar) ok [_]
        (fun b _ data => by simpa only [bytesAt,Spec.Gate.memory,ext] using data)) (fun bad => ?_)⟩
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          (((t.regValue .rax).setWidth 8 &&& (t.regValue .rax).setWidth 8) == 0) := hold.flags.2.2.2.1
      rw [BitVec.and_self] at zf
      exact zf.trans (beq_eq_false_iff_ne.mpr bad)

set_option maxRecDepth 32768 in
private theorem branchRows : ∀ j : Fin branchPath.steps, All.allEntries.all (pathRowCheck branchPath j) = true := by
  decide +kernel

/-- The taken JE excludes every skipped copy because the clear preserves AL
until TEST. The success arm retains the complete scalar copy history. -/
theorem scalarAtPublicSetupOfClear (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds)
    (entry : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401591 →
      CopiedScalar h s 0x447a50 ∨ (s.regValue .rax).setWidth 8 ≠ 0)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4017f0) :
    CopiedScalar h s 0x447a50 := by
  have inc : NoExceptionalIncoming branchPath := NoExceptionalIncoming.of_rows (p := branchPath) rmi sb (by decide +kernel) branchRows
  refine (historyField_of_path_steps_when (b := branchPath) (fun _ => True) (fun _ => trivial)
    (fun _ => inc) 0 (fun _ hist t => CopiedScalar hist t 0x447a50) (by decide +kernel)
    (fun e view ok => ValidatorSite.Copied.quiet (k := .scalar) ok [e] view) ?_
    trivial inv (k := 1) (by decide) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  intro j _ hist t c i u es v _ prior active ip _ run after hit
  have zero : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  rw [zero] at ip hit
  change t.RIP = 0x4017db at ip
  obtain ⟨_,ext,_,next⟩ := jumpForm_step_exact (.jcc8 4 0x13) prior.endpoint.refined.machine active
    (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) run
  have actU : Control.selected u := by simpa only [Control.selected,ext] using active
  have endPC : u.RIP = 0x4017f0 := (parentAt_selected_eq actU hit).symm
  refine ⟨by unfold KernelTables; rw [ext],?_⟩
  obtain ok | bad := afterClear cover entry prior active ip
  · exact ValidatorSite.Copied.append (k := .scalar) ok [_] (fun b _ rb => by
      simpa only [bytesAt,Spec.Gate.memory,ext] using rb)
  · change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS t.RFLAGS) then (JumpForm.jcc8 4 0x13).target t.RIP else t.RIP.add 2) at next
    rw [endPC,ip] at next
    simp [condHolds,bad] at next

private def orPath : InstructionPath := ⟨fun j => if j = 0 then 0x40155d else 0x40155f,1⟩

private theorem skipNonzero (cover : GateTransferCoverage) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x40155f) :
    (StatusFlags.ofRFLAGS s.RFLAGS).ZF = ((s.regValue .rax).setWidth 8 == 0) := by
  have inc : NoExceptionalIncoming orPath := NoExceptionalIncoming.of_transfers
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cover
  let F (_ : Nat) (t : KernelState) := (StatusFlags.ofRFLAGS t.RFLAGS).ZF = ((t.regValue .rax).setWidth 8 == 0)
  refine (field_of_path_steps inc 0 F (by decide +kernel) (fun view old => by
    unfold F at *; rw [view.cpu]; exact old) ?_ inv (k := 1) (by decide) (by decide)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  intro j _ hist t c i u es prior act ip _ run
  have zero : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  rw [zero] at ip
  obtain ⟨_,_,tables,hold,_⟩ := LoadOp.step prior.endpoint.refined.machine act 0x40155d (.orR8R8 0xc8)
    (by decide +kernel) ip trivial run
  have result : u.regValue .rax = mergeGPR 8 ((t.regValue .rax).setWidth 8 ||| (t.regValue .rcx).setWidth 8)
      (t.regValue .rax) := hold.writes
  have lo (v : BitVec 8) (old : BitVec 64) : (mergeGPR 8 v old).setWidth 8 = v := by
    rw [← storedByte_zero_eq_setWidth8,storedByte_mergeGPR8]
    simp only [↓reduceIte]
    exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt v.isLt)
  refine ⟨tables,?_⟩
  unfold F
  rw [result,lo]
  exact hold.flags.2.2.2.1

set_option maxRecDepth 32768 in
private theorem clearPredecessors : All.allEntries.all (fun r =>
    r.1 == 0x40155f || r.1 == 0x401589 || !(rowTargets r.1 r.2).contains 0x401591) = true := by decide +kernel

private theorem clearEntrySource (sb : SwitchBounds) {h s w i u es v} (fr : FramesAt (h ++ [⟨s,.run i,u,es⟩]))
    (inv : Invariant installed h s w) (act : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) (hit : parentAt u 0x401591) :
    s.RIP = 0x40155f ∨ s.RIP = 0x401589 := by
  rcases inv.endpoint.refined.machine.control act with gate | live
  · apply (gateSourceProperty_or_return sb (fun ip => ip = 0x40155f ∨ ip = 0x401589)
      inv gate act step hit (fun row mem dest => by
        have good := List.all_eq_true.mp clearPredecessors row mem
        have choices : (row.1 = 0x40155f ∨ row.1 = 0x401589) ∨ (0x401591 : BitVec 64) ∉ rowTargets row.1 row.2 := by
          simpa using good
        exact choices.resolve_right (fun absent => absent dest))).elim id
    rintro ⟨ret,word⟩
    obtain ⟨f,tail,head,top,saved⟩ := fr (pre := h) (e := ⟨s,.run i,u,es⟩) (tail := []) rfl act ret
    have member : f ∈ callStack h := head ▸ List.mem_cons_self
    have present := live_frame_continuation member
    rw [← saved.stackTop_eq act top,word] at present
    have absent : savedContinuation (0x401591 : BitVec 64).toNat = false := by decide +kernel
    rw [absent] at present
    contradiction
  · obtain ⟨ctx,seen,pos⟩ := hit
    have activeU := (LiveCryptoDF.liveCrypto_step_stack inv live act step).2.2.1
    obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext activeU.1 activeU.2))
    change u.RIP = 0x401591 at pos
    obtain ⟨_,_,_,_,ret,_,_,_,call,retPC,_,_⟩ :=
      cryptoReturnHistory live act.1 step after (by rw [pos]; decide) (by rw [pos]; decide)
    have checked : ReleasePC.cryptoCalls.all (fun r => r.2.2 != 0x401591) = true := by decide +kernel
    have absent : ret ≠ 0x401591 := by simpa using List.all_eq_true.mp checked _ call.call
    exact (absent (retPC.symm.trans (congrArg BitVec.toNat pos))).elim

/-- Classify entry to the scratch erasure by the two measured predecessors.
The failed validator skips the word stores with AL nonzero. -/
theorem scalarClearEntry (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    (ptr : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401561 → s.regValue .r13 = 0x447bb8)
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401591) :
    CopiedScalar h s 0x447a50 ∨ (s.regValue .rax).setWidth 8 ≠ 0 := by
  let obs (h : List Edge) (t : KernelState) (_ : Machine.ThreadContext) :=
    Solo pid1 t ∧ (CopiedScalar h t 0x447a50 ∨ (t.regValue .rax).setWidth 8 ≠ 0)
  have source : obs h s (Machine.ThreadContext.capture s) := by
    apply visibleHistory_of_runs (target := 0x401591) obs rmi handlers (by decide) _ _ _
      frames inv _ (Control.activeContext sel.1 sel.2) pc
    · intro site mem
      have checked : syscallPCs.all (fun ip => BitVec.add ip 2 != 0x401591) = true := by decide +kernel
      simpa using List.all_eq_true.mp checked site mem
    · intro hist t d u es ctx _ _ other step old
      obtain ⟨solo,archive⟩ := old
      obtain ⟨task,present,user⟩ := solo.user
      have active : Control.selected t := ⟨solo.current,by simp [present,user,Task.Phase.isUser]⟩
      obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (other i eq active).elim) step
      · refine ⟨view.solo solo,archive.imp (fun ok => ValidatorSite.Copied.quiet (k := .scalar) ok [_] view) ?_⟩
        simpa only [Receive.register_view view .rax] using (id : (t.regValue .rax).setWidth 8 ≠ 0 → _)
      · contradiction
    · intro hist src c i u es v fr prior act step after ctx seen pos
      have hit : parentAt u 0x401591 := ⟨ctx,seen,pos⟩
      rcases clearEntrySource sb fr prior act step after hit with skip | store
      · obtain ⟨_,ext,regs,next⟩ := jumpForm_step_exact (.jcc8 5 0x30) prior.endpoint.refined.machine act
          (by rw [skip]; decide) (by rw [skip]; decide) (by rw [skip]; decide +kernel) step
        have on : Control.selected u := by simpa only [Control.selected,ext] using act
        have ip : u.RIP = 0x401591 := (parentAt_selected_eq on hit).symm
        refine ⟨dispatcher_solo after.endpoint on (by rw [ip]; decide),Or.inr ?_⟩
        have ax : u.regValue .rax = src.regValue .rax := by simp [State.regValue,regs]
        rw [ax]
        intro zero
        have zf := skipNonzero cover prior act skip
        rw [zero] at zf
        change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS src.RFLAGS) then (JumpForm.jcc8 5 0x30).target src.RIP else src.RIP.add 2) at next
        rw [ip,skip] at next
        simp [condHolds,zf] at next
      · obtain ⟨_,_,ext⟩ := F4011a0P01.row401589.step prior.endpoint.refined.machine act store step
        have on : Control.selected u := by simpa only [Control.selected,KernelData.task?,ext] using act
        have ip : u.RIP = 0x401591 := (parentAt_selected_eq on hit).symm
        exact ⟨dispatcher_solo after.endpoint on (by rw [ip]; decide), Or.inl
          (scalarCopiedBeforeClear rmi cover sb handlers fr.prefix (fun _ _ => ptr) prior act store step after)⟩
  exact source.2


private theorem afterClear_when {Q : List Edge → Prop} (L : LateFacts Q) {h s w} (q : Q h)
    (entry : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x401591 →
      CopiedScalar h s 0x447a50 ∨ (s.regValue .rax).setWidth 8 ≠ 0)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4017db) :
    CopiedScalar h s 0x447a50 ∨ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := by
  let F j h s := CopiedScalar h s 0x447a50 ∨ skipped j s
  have incoming : ∀ {g t c}, Q g → Invariant installed g t c → ¬ ExceptionalIncoming g clearPath :=
    fun q prior => (L.past q).incoming prior (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)
  refine (historyField_of_path_steps_when (b := clearPath) Q (fun q => L.trunc q)
    incoming 0 F (by decide +kernel) ?_ ?_ q inv (k := 74) (by decide) (by decide)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  · intro j hist e view old
    exact old.imp (fun ok => ValidatorSite.Copied.quiet (k := .scalar) ok [_] view)
      (fun bad => by unfold skipped at *; rw [view.cpu]; exact bad)
  · intro j _ hist t c i u es v qt prior act ip prev run after _
    have old : F j.val hist t := by
      by_cases start : j.val = 0
      · rw [start] at ip ⊢
        exact entry qt prior act ip
      · exact prev (by omega)
    by_cases store : j.val < 73
    · obtain ⟨tables,ax,bytes⟩ := clearStore ⟨j.val,store⟩ prior.endpoint.refined.machine act ip run
      have actU : Control.selected u := by unfold Control.selected; rw [tables]; exact act
      refine ⟨tables,old.imp (fun ok => ValidatorSite.Copied.append (k := .scalar) ok [_] ?_)
        (fun bad => by simpa [skipped,show j.val ≤ 73 by omega,show j.val+1 ≤ 73 by omega,ax] using bad)⟩
      intro b size rb
      apply bytesAt_of_gateBytes after.endpoint.refined.machine actU
      intro n
      change b.size = 32 at size
      rw [bytes n.val (size ▸ n.isLt)]
      exact gateByte_of_bytesAt rb n.val n.isLt
    · have last : j.val = 73 := by have lim : j.val < 74 := j.isLt; omega
      rw [last] at ip old ⊢
      obtain ⟨_,_,tables,hold,ext⟩ := LoadOp.step prior.endpoint.refined.machine act 0x4017d9
        (.testR8R8 0xc0) (by decide +kernel) ip trivial run
      change u.external = t.external at ext
      refine ⟨tables,old.imp (fun ok => ValidatorSite.Copied.append (k := .scalar) ok [_]
        (fun b _ data => by simpa only [bytesAt,Spec.Gate.memory,ext] using data)) (fun bad => ?_)⟩
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          (((t.regValue .rax).setWidth 8 &&& (t.regValue .rax).setWidth 8) == 0) := hold.flags.2.2.2.1
      rw [BitVec.and_self] at zf
      exact zf.trans (beq_eq_false_iff_ne.mpr bad)

theorem scalarAtPublicSetupOfClear_when {Q : List Edge → Prop} (L : LateFacts Q)
    (entry : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x401591 →
      CopiedScalar h s 0x447a50 ∨ (s.regValue .rax).setWidth 8 ≠ 0)
    {h s w} (q : Q h) (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4017f0) :
    CopiedScalar h s 0x447a50 := by
  have inc : ∀ {g t c}, Q g → Invariant installed g t c → ¬ ExceptionalIncoming g branchPath :=
    fun q prior => (L.past q).rows (p := branchPath) (by decide +kernel) branchRows prior
  refine (historyField_of_path_steps_when (b := branchPath) Q (fun q => L.trunc q)
    inc 0 (fun _ hist t => CopiedScalar hist t 0x447a50) (by decide +kernel)
    (fun e view ok => ValidatorSite.Copied.quiet (k := .scalar) ok [e] view) ?_
    q inv (k := 1) (by decide) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  intro j _ hist t c i u es v qt prior active ip _ run after hit
  have zero : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  rw [zero] at ip hit
  change t.RIP = 0x4017db at ip
  obtain ⟨_,ext,_,next⟩ := jumpForm_step_exact (.jcc8 4 0x13) prior.endpoint.refined.machine active
    (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) run
  have actU : Control.selected u := by simpa only [Control.selected,ext] using active
  have endPC : u.RIP = 0x4017f0 := (parentAt_selected_eq actU hit).symm
  refine ⟨by unfold KernelTables; rw [ext],?_⟩
  obtain ok | bad := afterClear_when L qt entry prior active ip
  · exact ValidatorSite.Copied.append (k := .scalar) ok [_] (fun b _ rb => by
      simpa only [bytesAt,Spec.Gate.memory,ext] using rb)
  · change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS t.RFLAGS) then (JumpForm.jcc8 4 0x13).target t.RIP else t.RIP.add 2) at next
    rw [endPC,ip] at next
    simp [condHolds,bad] at next

private theorem skipNonzero_when {Q : List Edge → Prop} (L : LateFacts Q) {h s w} (q : Q h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x40155f) :
    (StatusFlags.ofRFLAGS s.RFLAGS).ZF = ((s.regValue .rax).setWidth 8 == 0) := by
  have inc : ∀ {g t c}, Q g → Invariant installed g t c → ¬ ExceptionalIncoming g orPath :=
    fun q prior => (L.past q).incoming prior (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)
  let F (_ : Nat) (t : KernelState) := (StatusFlags.ofRFLAGS t.RFLAGS).ZF = ((t.regValue .rax).setWidth 8 == 0)
  refine (field_of_path_steps_when Q (fun q => L.trunc q) inc 0 F (by decide +kernel) (fun view old => by
    unfold F at *; rw [view.cpu]; exact old) ?_ q inv (k := 1) (by decide) (by decide)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  intro j _ hist t c i u es _ prior act ip _ run
  have zero : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  rw [zero] at ip
  obtain ⟨_,_,tables,hold,_⟩ := LoadOp.step prior.endpoint.refined.machine act 0x40155d (.orR8R8 0xc8)
    (by decide +kernel) ip trivial run
  have result : u.regValue .rax = mergeGPR 8 ((t.regValue .rax).setWidth 8 ||| (t.regValue .rcx).setWidth 8)
      (t.regValue .rax) := hold.writes
  have lo (v : BitVec 8) (old : BitVec 64) : (mergeGPR 8 v old).setWidth 8 = v := by
    rw [← storedByte_zero_eq_setWidth8,storedByte_mergeGPR8]
    simp only [↓reduceIte]
    exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt v.isLt)
  refine ⟨tables,?_⟩
  unfold F
  rw [result,lo]
  exact hold.flags.2.2.2.1

private theorem clearEntrySource_at {h s w i u es v} (fr : FramesAt (h ++ [⟨s,.run i,u,es⟩]))
    (inv : Invariant installed h s w) (bound : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count) (act : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) (hit : parentAt u 0x401591) :
    s.RIP = 0x40155f ∨ s.RIP = 0x401589 := by
  rcases inv.endpoint.refined.machine.control act with gate | live
  · apply (gateSourceProperty_or_return_at (fun ip => ip = 0x40155f ∨ ip = 0x401589) bound
      inv gate act step hit (fun row mem dest => by
        have good := List.all_eq_true.mp clearPredecessors row mem
        have choices : (row.1 = 0x40155f ∨ row.1 = 0x401589) ∨ (0x401591 : BitVec 64) ∉ rowTargets row.1 row.2 := by
          simpa using good
        exact choices.resolve_right (fun absent => absent dest))).elim id
    rintro ⟨ret,word⟩
    obtain ⟨f,tail,head,top,saved⟩ := fr (pre := h) (e := ⟨s,.run i,u,es⟩) (tail := []) rfl act ret
    have member : f ∈ callStack h := head ▸ List.mem_cons_self
    have present := live_frame_continuation member
    rw [← saved.stackTop_eq act top,word] at present
    have absent : savedContinuation (0x401591 : BitVec 64).toNat = false := by decide +kernel
    rw [absent] at present
    contradiction
  · obtain ⟨ctx,seen,pos⟩ := hit
    have activeU := (LiveCryptoDF.liveCrypto_step_stack inv live act step).2.2.1
    obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext activeU.1 activeU.2))
    change u.RIP = 0x401591 at pos
    obtain ⟨_,_,_,_,ret,_,_,_,call,retPC,_,_⟩ :=
      cryptoReturnHistory live act.1 step after (by rw [pos]; decide) (by rw [pos]; decide)
    have checked : ReleasePC.cryptoCalls.all (fun r => r.2.2 != 0x401591) = true := by decide +kernel
    have absent : ret ≠ 0x401591 := by simpa using List.all_eq_true.mp checked _ call.call
    exact (absent (retPC.symm.trans (congrArg BitVec.toNat pos))).elim

theorem scalarClearEntry_when {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    (ptr : ∀ {h s w}, Q h → FramesAt h → Invariant installed h s w → Control.selected s → s.RIP = 0x401561 →
      s.regValue .r13 = 0x447bb8)
    {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401591) :
    CopiedScalar h s 0x447a50 ∨ (s.regValue .rax).setWidth 8 ≠ 0 := by
  let obs (h : List Edge) (t : KernelState) (_ : Machine.ThreadContext) :=
    Solo pid1 t ∧ (CopiedScalar h t 0x447a50 ∨ (t.regValue .rax).setWidth 8 ≠ 0)
  have source : obs h s (Machine.ThreadContext.capture s) := by
    apply visibleHistory_of_runs_when (target := 0x401591) obs L handlers (by decide) _ _ _
      q frames inv _ (Control.activeContext sel.1 sel.2) pc
    · intro site mem
      have checked : syscallPCs.all (fun ip => BitVec.add ip 2 != 0x401591) = true := by decide +kernel
      simpa using List.all_eq_true.mp checked site mem
    · intro hist t d u es ctx _ _ other step old
      obtain ⟨solo,archive⟩ := old
      obtain ⟨task,present,user⟩ := solo.user
      have active : Control.selected t := ⟨solo.current,by simp [present,user,Task.Phase.isUser]⟩
      obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (other i eq active).elim) step
      · refine ⟨view.solo solo,archive.imp (fun ok => ValidatorSite.Copied.quiet (k := .scalar) ok [_] view) ?_⟩
        simpa only [Receive.register_view view .rax] using (id : (t.regValue .rax).setWidth 8 ≠ 0 → _)
      · contradiction
    · intro hist src c i u es v qs fr prior act step after ctx seen pos
      have hit : parentAt u 0x401591 := ⟨ctx,seen,pos⟩
      rcases clearEntrySource_at fr prior (L.bound (L.trunc qs) prior act) act step after hit with skip | store
      · obtain ⟨_,ext,regs,next⟩ := jumpForm_step_exact (.jcc8 5 0x30) prior.endpoint.refined.machine act
          (by rw [skip]; decide) (by rw [skip]; decide) (by rw [skip]; decide +kernel) step
        have on : Control.selected u := by simpa only [Control.selected,ext] using act
        have ip : u.RIP = 0x401591 := (parentAt_selected_eq on hit).symm
        refine ⟨dispatcher_solo after.endpoint on (by rw [ip]; decide),Or.inr ?_⟩
        have ax : u.regValue .rax = src.regValue .rax := by simp [State.regValue,regs]
        rw [ax]
        intro zero
        have zf := skipNonzero_when L (L.trunc qs) prior act skip
        rw [zero] at zf
        change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS src.RFLAGS) then (JumpForm.jcc8 5 0x30).target src.RIP else src.RIP.add 2) at next
        rw [ip,skip] at next
        simp [condHolds,zf] at next
      · obtain ⟨_,_,ext⟩ := F4011a0P01.row401589.step prior.endpoint.refined.machine act store step
        have on : Control.selected u := by simpa only [Control.selected,KernelData.task?,ext] using act
        have ip : u.RIP = 0x401591 := (parentAt_selected_eq on hit).symm
        exact ⟨dispatcher_solo after.endpoint on (by rw [ip]; decide), Or.inl
          (scalarCopiedBeforeClear_when L handlers (L.trunc qs) fr.prefix (fun _ q' fr' => ptr q' fr') prior act store step after)⟩
  exact source.2

end ProvableZdr.Gate.Proof.CallSetup
