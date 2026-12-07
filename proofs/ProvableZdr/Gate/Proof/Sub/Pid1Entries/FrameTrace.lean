import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Idle
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameRead
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkRunCore
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop

namespace ProvableZdr.Gate.Proof.Pid1Entries.FrameBoundary
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov Sub.Kept
open Contracts.Wire

/-- Only the source of a read-section step and its earlier sources enter the induction. -/
abbrev Earlier (h : List Edge) := ∀ {pre x tail}, h = pre ++ x :: tail →
  Parts pre x.before ∧ Extra.HeaderPrep pre x.before

private theorem range_checked : (mainPCs ++ [0x400b5d, 0x400b79, 0x400ceb]).all
    (fun pc => Sub.Pid1Stack.rspRange pc == some (0x44bfa0, 0x44bfa0)) = true := by decide

private theorem body_rsp {h : List Edge} {s : KernelState} (parts : Parts h s)
    (sel : Control.selected s) (inside : s.RIP.toNat ∈ mainPCs ++ [0x400b5d, 0x400b79, 0x400ceb]) :
    s.regValue .rsp = 0x44bfa0 := by
  have range := beq_iff_eq.mp (List.all_eq_true.mp range_checked _ inside)
  have bounds := (parts.frames.2.1.visible _ (Control.activeContext sel.1 sel.2)).1
    0x44bfa0 0x44bfa0 range
  apply BitVec.eq_of_toNat_eq
  exact Nat.le_antisymm bounds.2 bounds.1

private theorem top_of_parts {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (sel : Control.selected s) (ret : Pid1Phase.RetSuccessor s) :
    ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation := by
  obtain ⟨lo, hi, op⟩ := ret
  obtain ⟨f, tail, eq, slot⟩ := Sub.Pid1Stack.retAligned parts.stack.toSS inv sel lo hi op
  exact ⟨f, tail, eq, (parts.liveFrames f (eq ▸ List.mem_cons_self)).stackTop_eq sel slot⟩

private def mainCallOk (r : Nat × Flow) : Bool :=
  match r.2 with
  | .call t k => t != 0x400980 || k == 0x40000f
  | _ => true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem main_calls : successors.all mainCallOk = true := by decide +kernel

private theorem main_ret {h s w f tail} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : Earlier h) (sel : Control.selected s) (pc : s.RIP = 0x4009b4)
    (head : callStack h = f :: tail) : f.continuation = 0x40000f := by
  have flow := selected_top_frame_flow inv parts (fun split => (past split).1) sel
    (by rw [pc]; decide +kernel) head
  rw [pc] at flow
  have ok := List.all_eq_true.mp main_calls _ flow
  change (false || (Sub.Pid1Stack.callPC f + f.length == 0x40000f)) = true at ok
  have native : Sub.Pid1Stack.callPC f + f.length = 0x40000f := beq_iff_eq.mp ok
  have live : f ∈ callStack h := head ▸ List.mem_cons_self
  obtain ⟨row, _⟩ := Sub.Pid1Stack.frame_callTop inv live
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin live
  obtain ⟨_, bound⟩ := LiveCryptoDF.reached_bounds (Sub.Pid1Stack.reached_of_call len)
  exact BitVec.eq_of_toNat_eq ((Sub.Pid1Stack.cont_toNat row bound).trans native)

private theorem trace_step {h s w d u es} (inv : Invariant installed h s w) (parts : Parts h s)
    (prep : Extra.HeaderPrep h s) (past : Earlier h) (sk : Skel h s) (walk : Walk h s)
    (waits : Waits h s) (step : Engine.step P s d = .next u es) :
    Skel (h ++ [⟨s,d,u,es⟩]) u ∧ Walk (h ++ [⟨s,d,u,es⟩]) u ∧ Waits (h ++ [⟨s,d,u,es⟩]) u := by
  refine ⟨?_, ?_, waits_step inv parts.machine walk sk waits step⟩
  · by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i, rfl, sel⟩ := own
      exact Skel.run_of inv sel step (parts.stack.toSS.switch.bound sel) (top_of_parts inv parts sel)
        (main_ret inv parts past sel) sk
    · exact Skel.other_of inv parts.machine step (fun i eq active => own ⟨i, eq, active⟩) sk
  · by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i, rfl, sel⟩ := own
      apply Walk.run_of inv parts.machine sel step walk sk prep (body_rsp parts sel)
        (parts.stack.toSS.switch.bound sel) (top_of_parts inv parts sel)
      intro active target
      rcases lands_from_or_read_return sourcePCs walkPCs
        (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSkel ProvableZdr.Gate.Proof.Pid1Entries.allEntries_intoWalk)
        (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSkel ProvableZdr.Gate.Proof.Pid1Entries.allEntries_callWalk)
        (fun _ mem => (walk_reached mem).1) inv sel step (parts.stack.toSS.switch.bound sel)
        (top_of_parts inv parts sel) active target with src | ⟨f, tail, head, call, _⟩
      · exact src
      · have caller := readCaller_iff.mpr ⟨f, by rw [head]; rfl, call⟩
        exact wrapper_source (sk.inWrapper caller _ (Control.activeContext sel.1 sel.2))
    · have rsp : HeaderRsp h := fun {pre post issued} split sel pc => by
        have eq := body_rsp (past split).1 sel (by rw [pc]; decide)
        exact congrArg BitVec.toNat eq
      exact Walk.other_of idleFrame inv parts.machine sk (read_edge_at inv parts.machine rsp waits step)
        step (fun i eq active => own ⟨i, eq, active⟩) walk

/-- The walk and the scalar wait at every prefix, reconstructed solely from the archived
source fields and the executable transition at that prefix. -/
theorem trace {h s w} (inv : Invariant installed h s w) (past : Earlier h) : Walk h s := by
  have key : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → Earlier h →
      Skel h s ∧ Walk h s ∧ Waits h s := by
    intro n
    induction n with
    | zero =>
      intro h s w small inv _
      cases inv.reached with
      | boot _ loaded => exact ⟨Skel.boot loaded, Walk.boot loaded, waits_boot loaded⟩
      | snoc => simp at small
    | succ n ih =>
      intro h s w small inv past
      cases inv.reached with
      | boot _ loaded => exact ⟨Skel.boot loaded, Walk.boot loaded, waits_boot loaded⟩
      | @snoc hist src d _ es _ step =>
        let e := Edge.mk src d s es
        have short : hist.length ≤ n := by simp at small; omega
        obtain ⟨v, arch⟩ := inv.prefix hist.length e (by simp [e])
        have prior : Invariant installed hist src v := by simpa [e] using arch
        obtain ⟨parts, prep⟩ := past (pre := hist) (x := e) (tail := []) rfl
        have before : Earlier hist := fun {pre x tail} split =>
          past (pre := pre) (x := x) (tail := tail ++ [e]) (by rw [split]; simp [e])
        obtain ⟨sk, walk, waits⟩ := ih short prior before
        exact trace_step prior parts prep before sk walk waits step
  exact (key h.length (Nat.le_refl _) inv past).2.1

end ProvableZdr.Gate.Proof.Pid1Entries.FrameBoundary
