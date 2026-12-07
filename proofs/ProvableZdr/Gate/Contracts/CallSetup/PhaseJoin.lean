import ProvableZdr.Gate.Contracts.CallSetup.LastRelative
import ProvableZdr.Gate.Contracts.CallSetup.PhaseArgCode
import ProvableZdr.Gate.Contracts.CallSetup.VisibleChild
import ProvableZdr.Gate.Contracts.CallSetup.VisibleHistory
import ProvableZdr.Gate.Contracts.CallSetup.RegisterHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser

private def hiddenAt (target : BitVec 64) (e : Edge) : Prop :=
  parentAt e.after target ∧ parentInstruction e = none ∧ ¬ parentAt e.before target

def hiddenSuffix (h : List Edge) (target : BitVec 64) (pcs : List (BitVec 64)) : Prop :=
  ∃ pre e tail, h = pre ++ e :: tail ∧ hiddenAt target e ∧ tail.filterMap parentInstruction = pcs ∧
    e.before.RIP.toNat ∈ gateDirectSources target.toNat ∧ ∀ x ∈ tail, ∃ pc, parentAt x.before pc

/-- An edge entering either direct-call boundary without a recorded parent
instruction, with the precise remaining parent trace of this invocation. -/
def hiddenPhaseEntry (h : List Edge) : Prop :=
  hiddenSuffix h 0x4011a0 [] ∨ hiddenSuffix h 0x400014 [0x400014,0x400016,0x400019,0x400020]

private def visibleSuffix (h : List Edge) (pcs : List (BitVec 64)) : Prop :=
  ∃ pre body, h = pre ++ body ∧ body.filterMap parentInstruction = pcs ∧
    ∀ e ∈ body, ∃ pc, parentAt e.before pc

private theorem splice {h e tail before pc after} (old : visibleSuffix h before)
    (ran : parentInstruction e = some pc) (atPC : parentAt e.before pc)
    (trace : tail.filterMap parentInstruction = after) (vis : ∀ x ∈ tail, ∃ addr, parentAt x.before addr) :
    visibleSuffix (h ++ e :: tail) (before ++ pc :: after) := by
  obtain ⟨pre,body,rfl,oldTrace,seen⟩ := old
  refine ⟨pre,body ++ e :: tail,List.append_assoc ..,by simp [oldTrace,ran,trace],?_⟩
  intro x mem
  rcases List.mem_append.mp mem with past | rest
  · exact seen x past
  · rcases List.mem_cons.mp rest with rfl | inside
    · exact ⟨_,atPC⟩
    · exact vis x inside

private theorem recover_record {e target} (arrived : parentAt e.after target)
    (changed : ¬ (parentInstruction e = none ∧ parentAt e.before target)) :
    (parentInstruction e = some e.before.RIP ∧ parentAt e.before e.before.RIP) ∨ hiddenAt target e := by
  cases rec : parentInstruction e with
  | none => exact .inr ⟨arrived,rec,fun old => changed ⟨rec,old⟩⟩
  | some addr =>
    obtain ⟨_,_,sel,ip⟩ := parentInstruction_source rec
    exact .inl ⟨congrArg some ip.symm,_,Control.activeContext sel.1 sel.2,rfl⟩

private def recordPath : InstructionPath := ⟨fun j =>
  (#[0x400014,0x400016,0x400019,0x400020] : Array (BitVec 64))[j]?.getD 0,3⟩

set_option maxRecDepth 8192 in
private theorem record_path {h t w} (transfers : PriorTransfers h) (inv : Invariant installed h t w)
    (atCall : parentAt t 0x400020) : visibleSuffix h [0x400014,0x400016,0x400019] := by
  have safe : ¬ ExceptionalIncoming h recordPath := transfers.noExceptional inv
    (p := recordPath) (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)
  exact noExceptional_visible_history (p := recordPath) safe inv
    (fun j hj => (by decide +kernel : ∀ j : Fin 3, recordPath.pc (j.val+1) ≠ 0x400000) ⟨j,hj⟩)
    (Nat.le_refl 3) atCall

private theorem site_of_call {pc : BitVec 64}
    (valid : pc.toNat ∈ [0x400d48,0x400dbe,0x400e45,0x400e9d,0x400eca,0x400fce]) :
    ∃ site : PhaseCaller, pc = site.callPC := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with a | a | a | a | a | a
  · exact ⟨.attest,BitVec.toNat_inj.mp a⟩
  · exact ⟨.weights,BitVec.toNat_inj.mp a⟩
  · exact ⟨.ready,BitVec.toNat_inj.mp a⟩
  · exact ⟨.requestOrEnd,BitVec.toNat_inj.mp a⟩
  · exact ⟨.reply,BitVec.toNat_inj.mp a⟩
  · exact ⟨.load,BitVec.toNat_inj.mp a⟩

private theorem at_record {h t w} (transfers : PriorTransfers h) (inv : Invariant installed h t w)
    (seen : parentAt t 0x400014) :
    (∃ site : PhaseCaller, visibleSuffix h ((List.range 4).map site.path.pc ++ [site.callPC])) ∨ hiddenSuffix h 0x400014 [] := by
  obtain ⟨pre,e,idle,c,rfl,src,_,pos,changed,quiet,source⟩ := last_record_phase_source_on transfers inv seen
  rcases recover_record pos changed with ⟨record,here⟩ | hidden
  case inr =>
    refine .inr ⟨pre,e,idle,rfl,hidden,List.filterMap_eq_nil_iff.mpr (fun x mem => (quiet x mem).1),?_,fun x mem => ⟨_,(quiet x mem).2.1⟩⟩
    change e.before.RIP.toNat ∈ gateDirectSources 0x400014
    rwa [show gateDirectSources 0x400014 = [0x400d48,0x400dbe,0x400e45,0x400e9d,0x400eca,0x400fce] by decide +kernel]
  apply Or.inl
  obtain ⟨site,pc⟩ := site_of_call source
  have away : ∀ j : Fin 4, site.path.pc (j.val+1) ≠ 0x400000 := by cases site <;> decide +kernel
  have old := noExceptional_visible_history (p := site.path) (phase_caller_incoming_on site transfers.prefix src) src
    (fun j hj => away ⟨j,hj⟩) (Nat.le_refl 4) (show parentAt e.before site.callPC from pc ▸ here)
  exact ⟨site,splice old (record.trans (congrArg some pc)) (pc ▸ here)
    (List.filterMap_eq_nil_iff.mpr (fun x mem => (quiet x mem).1)) (fun x mem => ⟨_,(quiet x mem).2.1⟩)⟩

/-- Backward from gate_phase, trace the current invocation all the way to one
of the six session loads. The sole alternative identifies the precise unrecorded arrival and remaining PID-1
instructions at one of the two direct CALL boundaries of this invocation. -/
theorem gate_phase_session_history_on {h t w} (transfers : PriorTransfers h)
    (inv : Invariant installed h t w) (seen : parentAt t 0x4011a0) :
    (∃ (site : PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
       body.filterMap parentInstruction = (List.range 4).map site.path.pc ++
         [site.callPC,0x400014,0x400016,0x400019,0x400020] ∧
       ∀ e ∈ body, ∃ pc, parentAt e.before pc) ∨ hiddenPhaseEntry h := by
  obtain ⟨outer,call,idle,c,rfl,src,_,pos,changed,quiet,callerPC⟩ := last_gate_phase_source_on transfers inv seen
  have outerTransfers : PriorTransfers outer := transfers.prefix
  have noRuns : idle.filterMap parentInstruction = [] := List.filterMap_eq_nil_iff.mpr (fun x mem => (quiet x mem).1)
  rcases recover_record pos changed with ⟨record,atCaller⟩ | hidden
  case inr =>
    refine .inr (.inl ⟨outer,call,idle,rfl,hidden,noRuns,?_,fun x mem => ⟨_,(quiet x mem).2.1⟩⟩)
    rw [callerPC]
    decide +kernel
  obtain ⟨pre,body,split,trace,vis⟩ := record_path outerTransfers src (callerPC ▸ atCaller)
  obtain ⟨skip,first,rest,seg,_,firstPC,restPC⟩ := List.filterMap_eq_cons_iff.mp trace
  have shape : outer = (pre ++ skip) ++ first :: rest := by rw [split,seg,List.append_assoc]
  rw [shape] at src outerTransfers
  obtain ⟨w0,arch⟩ := src.prefix (pre ++ skip).length first (by simp)
  have initial : Invariant installed (pre ++ skip) first.before w0 := by
    simpa only [List.take_append_of_le_length (Nat.le_refl (pre ++ skip).length),List.take_length] using arch
  obtain ⟨_,_,sel,ip⟩ := parentInstruction_source firstPC
  have firstAt : parentAt first.before 0x400014 := ⟨_,Control.activeContext sel.1 sel.2,ip⟩
  rcases at_record outerTransfers.prefix initial firstAt with ⟨site,old⟩ | ⟨lower,e,wait,lowSplit,missing,empty,eSrc,lowVis⟩
  case inr =>
    refine Or.inr (Or.inr ?_)
    refine ⟨lower,e,wait ++ (first :: rest) ++ call :: idle,?_,missing,?_,eSrc,?_⟩
    · simp [shape,lowSplit,List.append_assoc]
    · simp [List.filterMap_append,empty,firstPC,restPC,record,callerPC,noRuns]
    · intro x mem
      rcases List.mem_append.mp mem with earlier | ending
      · rcases List.mem_append.mp earlier with inWait | inBody
        · exact lowVis x inWait
        · exact vis x (seg ▸ List.mem_append_right skip inBody)
      · rcases List.mem_cons.mp ending with rfl | other
        · exact ⟨_,atCaller⟩
        · exact ⟨_,(quiet x other).2.1⟩
  apply Or.inl
  have middle := splice old firstPC firstAt restPC (fun x mem =>
    vis x (seg ▸ List.mem_append_right skip (List.mem_cons_of_mem _ mem)))
  rw [←shape] at middle
  have full := splice middle (record.trans (congrArg some callerPC)) (callerPC ▸ atCaller)
    (List.filterMap_eq_nil_iff.mpr (fun x mem => (quiet x mem).1)) (fun x mem => ⟨_,(quiet x mem).2.1⟩)
  exact ⟨site,by simpa only [visibleSuffix,List.append_assoc,List.cons_append,List.nil_append] using full⟩

theorem gate_phase_session_history (coverage : GateTransferCoverage) {h t w}
    (inv : Invariant installed h t w) (seen : parentAt t 0x4011a0) :
    (∃ (site : PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
       body.filterMap parentInstruction = (List.range 4).map site.path.pc ++
         [site.callPC,0x400014,0x400016,0x400019,0x400020] ∧
       ∀ e ∈ body, ∃ pc, parentAt e.before pc) ∨ hiddenPhaseEntry h :=
  gate_phase_session_history_on (coverage.prior inv) inv seen

end ProvableZdr.Gate.Proof.CallSetup
