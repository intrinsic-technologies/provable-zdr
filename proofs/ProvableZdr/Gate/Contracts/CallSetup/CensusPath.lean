import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Contracts.CallSetup.PhaseSessionMachine

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs Census

/-- Possible successor PCs of a selected instruction, apart from returns and syscall entry. -/
def rowTargets (src : BitVec 64) : StepKind → List (BitVec 64)
  | .sys | .ord _ .ret => []
  | .ord _ (.fall pc) | .ord _ (.callDirect pc) | .ord _ (.callIndirect pc) => [pc]
  | .ord _ (.branch pc fall) => pc :: fall.toList
  | .ord _ (.rep pc) => [src, pc]
  | .ord _ (.switch j) => (List.range j.count).map fun k => rodataTarget (j.offset + 8*k)

/-- Every linked row that can land at the next PC must start at the previous one. -/
def pathRowCheck (p : InstructionPath) (j : Fin p.steps) (row : BitVec 64 × StepKind) : Bool :=
  row.1 == p.pc j.val || !(rowTargets row.1 row.2).contains (p.pc (j.val+1))

/-- A gate instruction reaching gate text either belongs to a measured predecessor row or returns. -/
theorem gateSourceProperty_or_return_at (source : BitVec 64 → Prop) {h s w u es i want}
    (bound : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (inv : Invariant installed h s w) (gate : Control.GateInstruction s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u want)
    (unique : ∀ row ∈ All.allEntries, want ∈ rowTargets row.1 row.2 → source row.1) :
    source s.RIP ∨ (Pid1Phase.RetSuccessor s ∧ stackTop s = want) := by
  obtain ⟨kind, member, spec⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
  have actual := spec inv active rfl step
  cases kind with
  | sys =>
    obtain ⟨task, entry, found, phase, _⟩ := actual
    obtain ⟨ctx, seen, _⟩ := arrived
    simp [Control.scrubContext, found, phase, bind, Option.bind] at seen
  | ord se np =>
    have sel : Control.selected u := ⟨actual.1.current.trans active.1, by rw [actual.1.task]; exact active.2⟩
    have dest := (Census.parentAt_selected_eq sel arrived).symm
    have next := actual.2.2
    by_cases ret : np = .ret
    · subst np
      exact .inr ⟨next.1,next.2.symm.trans dest⟩
    left
    apply unique _ member
    cases np with
    | fall pc | callDirect pc | callIndirect pc =>
      exact List.mem_singleton.mpr (dest.symm.trans next.1)
    | branch pc fall =>
      rcases next.2.2.2.2 with hit | ⟨fl,rfl,hit,_⟩
      · exact List.mem_cons.mpr (.inl (dest.symm.trans hit))
      · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (dest.symm.trans hit)))
    | rep pc =>
      rcases next.2.2.2 with hit | hit
      · exact List.mem_cons.mpr (.inl (dest.symm.trans hit))
      · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (dest.symm.trans hit)))
    | switch j =>
      have lt := bound j next.1
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr lt, (next.2 lt).1.symm.trans dest⟩
    | ret => exact (ret rfl).elim

theorem gateSourceProperty_or_return (sb : SwitchBounds) (source : BitVec 64 → Prop) {h s w u es i want}
    (inv : Invariant installed h s w) (gate : Control.GateInstruction s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u want)
    (unique : ∀ row ∈ All.allEntries, want ∈ rowTargets row.1 row.2 → source row.1) :
    source s.RIP ∨ (Pid1Phase.RetSuccessor s ∧ stackTop s = want) :=
  gateSourceProperty_or_return_at source (sb inv active) inv gate active step arrived unique

/-- The switch bound at a state of a history, from that history's own transfers and
earlier machine invariants. -/
theorem switch_bound_on {h s w} (transfers : PriorTransfers h) (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w) (active : Control.selected s) :
    ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count :=
  fun j pc => Census.switch_bound_of_prior_local Receive.pid1VisibleKept_closed machine transfers inv active j pc

theorem gateSource_or_return_at {h s w u es i want src}
    (bound : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (inv : Invariant installed h s w) (gate : Control.GateInstruction s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u want)
    (unique : ∀ row ∈ All.allEntries, want ∈ rowTargets row.1 row.2 → row.1 = src) :
    s.RIP = src ∨ (Pid1Phase.RetSuccessor s ∧ stackTop s = want) :=
  gateSourceProperty_or_return_at (· = src) bound inv gate active step arrived unique

theorem gateSource_or_return (sb : SwitchBounds) {h s w u es i want src}
    (inv : Invariant installed h s w) (gate : Control.GateInstruction s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u want)
    (unique : ∀ row ∈ All.allEntries, want ∈ rowTargets row.1 row.2 → row.1 = src) :
    s.RIP = src ∨ (Pid1Phase.RetSuccessor s ∧ stackTop s = want) :=
  gateSourceProperty_or_return sb (· = src) inv gate active step arrived unique

/-- At a selected step landing in gate text, a row-table predecessor is exhaustive
once gate and crypto returns have been accounted for. -/
theorem rowSource_or_return_at {h s w u es i want src}
    (bound : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u want)
    (inText : 0x400000 ≤ want.toNat ∧ want.toNat < 0x407000)
    (unique : ∀ row ∈ All.allEntries, want ∈ rowTargets row.1 row.2 → row.1 = src) :
    s.RIP = src ∨ (Pid1Phase.RetSuccessor s ∧ stackTop s = want) ∨
      ∃ e im ret, CryptoCall im e ret ∧ (⟨e,5⟩ : CallFrame) ∈ callStack h ∧
        (⟨e,5⟩ : CallFrame).continuation = want := by
  rcases inv.endpoint.refined.machine.control active with gate | live
  · exact (gateSource_or_return_at bound inv gate active step arrived unique).imp_right Or.inl
  · obtain ⟨_,_,sel,inside | returned⟩ := LiveCryptoDF.liveCrypto_step_stack inv live active step
    · have outside := inside.2.1
      rw [← Census.parentAt_selected_eq sel arrived] at outside
      omega
    · obtain ⟨_,call,_,im,ret,_,issued,frames,cont,_,pc,_⟩ := returned
      exact .inr (.inr ⟨call,im,ret,issued,frames ▸ List.mem_cons_self,
        cont.trans (pc.symm.trans (Census.parentAt_selected_eq sel arrived).symm)⟩)

private theorem ordinary_source {h s w u es i want src}
    (bound : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (inv : Invariant installed h s w) (mi : MachineInv s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u want)
    (inText : 0x400000 ≤ want.toNat ∧ want.toNat < 0x407000)
    (notSaved : savedContinuation want.toNat = false)
    (unique : ∀ row ∈ All.allEntries, want ∈ rowTargets row.1 row.2 → row.1 = src) : s.RIP = src := by
  rcases rowSource_or_return_at bound inv active step arrived inText unique with src | ⟨⟨lo,hi,op⟩,word⟩ | ⟨_,_,_,_,mem,cont⟩
  · exact src
  · obtain ⟨pre,_,frames,aligned⟩ := mi.pid1Stack.frames
    obtain ⟨f,tail,stack,top⟩ := aligned active lo hi op
    have mem : f ∈ callStack pre := stack ▸ List.mem_cons_self
    have saved := live_frame_continuation mem
    rw [← (frames f mem).stackTop_eq active top,word,notSaved] at saved
    exact Bool.noConfusion saved
  · have saved := live_frame_continuation mem
    rw [cont,notSaved] at saved
    exact Bool.noConfusion saved

/-- Reconstruct a path, including taken direct branches and bounded jump-table entries,
by checking all possible predecessors in the linked image. -/
theorem NoExceptionalIncoming.of_rows {p : InstructionPath}
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s) (sb : SwitchBounds)
    (bounds : ∀ j : Fin p.steps, let target := (p.pc (j.val+1)).toNat
      0x400000 ≤ target ∧ target < 0x407000 ∧ savedContinuation target = false)
    (rows : ∀ j : Fin p.steps, All.allEntries.all (pathRowCheck p j) = true) :
    NoExceptionalIncoming p := by
  rintro h s w inv ⟨pre,e,post,c,split,source,j,atPC,bad⟩
  subst h
  have step := (last_segment (e := e) inv.reached).1
  obtain ⟨lo,hi,notSaved⟩ := bounds j
  apply bad
  cases record : parentInstruction e with
  | none => exact .inl ⟨record, parentAt_of_peer source (rmi source) step record atPC notSaved⟩
  | some pc =>
    obtain ⟨i,run,sel,ip⟩ := parentInstruction_source record
    rcases e with ⟨s,d,u,es⟩
    change d = .run i at run
    subst d
    have src := ordinary_source (sb source sel) source (rmi source) sel step atPC ⟨lo,hi⟩ notSaved
      (src := p.pc j.val) (fun row mem hit => by
        have yes := List.all_eq_true.mp (rows j) row mem
        simpa [pathRowCheck,hit] using yes)
    exact .inr ⟨record.trans (congrArg some (ip.symm.trans src)),_,Control.activeContext sel.1 sel.2,src⟩

/-- `NoExceptionalIncoming.of_rows` at one history, from its own transfers and earlier
machine invariants. -/
theorem noExceptional_of_rows {p : InstructionPath} {h s w} (transfers : PriorTransfers h)
    (machine : ∀ x ∈ h, MachineInv x.before)
    (bounds : ∀ j : Fin p.steps, let target := (p.pc (j.val+1)).toNat
      0x400000 ≤ target ∧ target < 0x407000 ∧ savedContinuation target = false)
    (rows : ∀ j : Fin p.steps, All.allEntries.all (pathRowCheck p j) = true)
    (inv : Invariant installed h s w) : ¬ ExceptionalIncoming h p := by
  rintro ⟨pre,e,post,c,split,source,j,atPC,bad⟩
  subst h
  have step := (last_segment (e := e) inv.reached).1
  obtain ⟨lo,hi,notSaved⟩ := bounds j
  have mi : MachineInv e.before := machine e (by simp)
  apply bad
  cases record : parentInstruction e with
  | none => exact .inl ⟨record, parentAt_of_peer source mi step record atPC notSaved⟩
  | some pc =>
    obtain ⟨i,run,sel,ip⟩ := parentInstruction_source record
    have bound := switch_bound_on transfers.prefix (fun x mem => machine x (List.mem_append_left _ mem)) source sel
    rcases e with ⟨s,d,u,es⟩
    change d = .run i at run
    subst d
    have src := ordinary_source bound source mi sel step atPC ⟨lo,hi⟩ notSaved
      (src := p.pc j.val) (fun row mem hit => by
        have yes := List.all_eq_true.mp (rows j) row mem
        simpa [pathRowCheck,hit] using yes)
    exact .inr ⟨record.trans (congrArg some (ip.symm.trans src)),_,Control.activeContext sel.1 sel.2,src⟩

/-- Classified transfers and machine invariants at every executed edge of a history. -/
def PastMachine (h : List Edge) : Prop := PriorTransfers h ∧ ∀ x ∈ h, MachineInv x.before

theorem PastMachine.trunc {a b : List Edge} (q : PastMachine (a ++ b)) : PastMachine a :=
  ⟨PriorTransfers.prefix q.1, fun x mem => q.2 x (List.mem_append_left b mem)⟩

theorem PastMachine.cut {h pre post : List Edge} {e : Edge} (q : PastMachine h)
    (split : h = pre ++ e :: post) : PastMachine pre ∧ MachineInv e.before := by
  subst split
  exact ⟨PastMachine.trunc q, q.2 e (List.mem_append_right pre List.mem_cons_self)⟩

theorem PastMachine.bound {h s w} (q : PastMachine h) (inv : Invariant installed h s w)
    (active : Control.selected s) : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count :=
  switch_bound_on q.1 q.2 inv active

theorem PastMachine.not_of_rows {p : InstructionPath}
    (bounds : ∀ j : Fin p.steps, let target := (p.pc (j.val+1)).toNat
      0x400000 ≤ target ∧ target < 0x407000 ∧ savedContinuation target = false)
    (rows : ∀ j : Fin p.steps, All.allEntries.all (pathRowCheck p j) = true)
    {h s w} (q : PastMachine h) (inv : Invariant installed h s w) : ¬ ExceptionalIncoming h p :=
  noExceptional_of_rows q.1 q.2 bounds rows inv

/-- The global premises give every history its past. -/
theorem PastMachine.of_global (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) {h s w} (inv : Invariant installed h s w) : PastMachine h := by
  refine ⟨cover.prior inv, ?_⟩
  intro x mem
  obtain ⟨pre, post, split⟩ := List.append_of_mem mem
  obtain ⟨v, before⟩ := inv.prefix pre.length x (by simp [split])
  have prior : Invariant installed pre x.before v := by rw [split] at before; simpa using before
  exact rmi prior

end ProvableZdr.Gate.Proof.CallSetup
