import ProvableZdr.Gate.Contracts.CallSetup.PhaseJoin
import ProvableZdr.Gate.Contracts.Receive.PhaseSession
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser CallSetup

private def phasePush (pc : BitVec 64) : Option Nat :=
  if gateCallLength pc.toNat = some 5 then some (pc + 5).toNat else none

private def phaseFrameRow (pc : BitVec 64) : Prop :=
  gateKeepsFrames pc.toNat = true ∨
    (gateCallLength pc.toNat = some 5 ∧ (relativeBranchAt pc.toNat).isSome = true)

private theorem phase_trace_frames (body : List Edge) {pre s w}
    (inv : Invariant installed (pre ++ body) s w)
    (rows : ∀ pc ∈ body.filterMap parentInstruction, phaseFrameRow pc) :
    (callStack (pre ++ body)).map (fun f => f.continuation.toNat) =
      ((body.filterMap parentInstruction).filterMap phasePush).reverse ++
        (callStack pre).map (fun f => f.continuation.toNat) := by
  induction body generalizing pre with
  | nil => simp
  | cons e body ih =>
    have shape : pre ++ e :: body = (pre ++ [e]) ++ body := by simp
    have tail := ih (pre := pre ++ [e]) (shape ▸ inv) (fun pc mem =>
      rows pc (List.mem_filterMap.mpr (by
        obtain ⟨x,hx,record⟩ := List.mem_filterMap.mp mem
        exact ⟨x,List.mem_cons_of_mem _ hx,record⟩)))
    rw [shape,tail]
    cases recorded : parentInstruction e with
    | none =>
      have keep : stackChange e = .keep := by
        cases e with
        | mk a d b es =>
          cases d <;> try rfl
          have other : ¬ Control.selected a := fun sel => by
            simp [parentInstruction,sel.1,sel.2] at recorded
          simp [stackChange,other]
      simp [recorded,callStack_snoc,keep,adjustStack]
    | some pc =>
      have row := rows pc (List.mem_filterMap.mpr ⟨e,List.mem_cons_self,recorded⟩)
      obtain ⟨i,choice,sel,ip⟩ := parentInstruction_source recorded
      rcases row with keep | ⟨direct,target⟩
      · have missing := keep
        simp only [gateKeepsFrames,Bool.and_eq_true,Option.isNone_iff_eq_none] at missing
        have empty : phasePush pc = none := by simp [phasePush,missing.1.2]
        have unchanged := stackChange_of_keepPC (e := e) (ip ▸ keep)
        simp [recorded,empty,callStack_snoc,unchanged,adjustStack]
      · obtain ⟨dest,encoded⟩ := Option.isSome_iff_exists.mp target
        obtain ⟨v,archive⟩ := inv.prefix pre.length e (by simp)
        have src : Invariant installed pre e.before v := by simpa using archive
        have step := (last_segment (e := e) inv.reached).1
        cases e with
        | mk a d b events =>
          change d = .run i at choice
          subst d
          obtain ⟨_,_,_,_,_,_,pushed⟩ := Receive.direct_call_exec src.endpoint.refined.machine sel
            (ip ▸ direct) (ip ▸ encoded) step
          change a.RIP = pc at ip
          change callStack (pre ++ [⟨a,.run i,b,events⟩]) =
            ⟨⟨a,.run i,b,[]⟩,5⟩ :: callStack pre at pushed
          have cont : (CallFrame.mk ⟨a,.run i,b,[]⟩ 5).continuation.toNat = (pc + 5).toNat := by
            change (a.RIP + 5).toNat = _
            rw [ip]
          simp [recorded,phasePush,direct,pushed,cont,List.append_assoc]

/-- A single direct CALL followed by frame-preserving instructions adds
exactly its continuation, including when non-parent steps interleave. -/
theorem direct_trace_caller_frames (pc : BitVec 64) (later : List (BitVec 64)) {pre body s w}
    (inv : Invariant installed (pre ++ body) s w) (trace : body.filterMap parentInstruction = pc :: later)
    (call : gateCallLength pc.toNat = some 5) (target : (relativeBranchAt pc.toNat).isSome = true)
    (keeps : ∀ addr ∈ later, gateKeepsFrames addr.toNat = true) :
    (callStack (pre ++ body)).map (fun f => f.continuation.toNat) =
      (pc + 5).toNat :: (callStack pre).map (fun f => f.continuation.toNat) := by
  have frames := phase_trace_frames body inv (fun addr mem => by
    rw [trace] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact .inr ⟨call,target⟩
    · exact .inl (keeps addr tail))
  have empty : later.filterMap phasePush = [] := List.filterMap_eq_nil_iff.mpr (fun addr mem => by
    have row := keeps addr mem
    simp only [gateKeepsFrames,Bool.and_eq_true,Option.isNone_iff_eq_none] at row
    simp [phasePush,row.1.2])
  simpa [trace,List.filterMap_cons,phasePush,call,empty] using frames

/-- Replay a measured main-to-phase call trace followed by instructions which
preserve frames. The caller in the trace determines the outer continuation. -/
theorem phase_caller_frames_of_trace (site : PhaseCaller) (later : List (BitVec 64))
    {pre body s w} (inv : Invariant installed (pre ++ body) s w)
    (trace : body.filterMap parentInstruction =
      ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++ later)
    (keeps : ∀ pc ∈ later, gateKeepsFrames pc.toNat = true) :
    [0x400025,(site.callPC + 5).toNat] <+: (callStack (pre ++ body)).map (fun f => f.continuation.toNat) := by
  have rows : ∀ p ∈ (List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020],
      phaseFrameRow p := by
    let pcs := (List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]
    have check : (pcs.map BitVec.toNat).all (fun n => gateKeepsFrames n ||
        (gateCallLength n == some 5 && (relativeBranchAt n).isSome)) = true := by
      cases site <;> decide +kernel
    intro p mem
    have ok := List.all_eq_true.mp check p.toNat (List.mem_map_of_mem mem)
    simpa [phaseFrameRow,Bool.or_eq_true,Bool.and_eq_true] using ok
  have frames := phase_trace_frames body inv (fun pc mem => by
    rw [trace] at mem
    exact (List.mem_append.mp mem).elim (rows pc) (fun inLater => Or.inl (keeps pc inLater)))
  have noPush : later.filterMap phasePush = [] := List.filterMap_eq_nil_iff.mpr (fun pc mem => by
    have row := keeps pc mem
    simp only [gateKeepsFrames,Bool.and_eq_true,Option.isNone_iff_eq_none] at row
    simp [phasePush,row.1.2])
  rw [trace,List.filterMap_append,noPush,List.append_nil] at frames
  have returns : (((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]).filterMap
      phasePush).reverse = [0x400025,(site.callPC + 5).toNat] := by cases site <;> decide +kernel
  exact ⟨_,by rw [frames,returns]⟩


end ProvableZdr.Gate.Proof
