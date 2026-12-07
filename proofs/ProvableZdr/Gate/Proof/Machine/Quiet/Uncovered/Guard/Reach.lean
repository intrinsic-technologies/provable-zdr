import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Context
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Census.FrameTable

/-! # The successor of an ordinary run is a reached gate PC

Every census successor is reached (`allEntries_succReached`), except the targets of the
certified crypto CALLs. An indirect CALL or a jump-table jump lands in `indirectTargets`, all
reached. A RET pops the top frame to the continuation of its CALL. Twelve CALLs have an unreached
continuation; their callees have no RET (`allEntries_contReached`), while the function of the RET
is the target of the top frame's CALL (`Sub.Kept.fn_of_top`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs CallSetup Census

/-- The static successors of one census row are reached, except a crypto CALL's target. -/
def succReached (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .sys => true
  | .ord _ np =>
    match np with
    | .fall n => ReleasePC.reached n.toNat
    | .branch t fo => ReleasePC.reached t.toNat &&
        (match fo with | some f => ReleasePC.reached f.toNat | none => true)
    | .callDirect t => ReleasePC.reached t.toNat || ReleasePC.cryptoCalls.any (·.1 == p.1.toNat)
    | .callIndirect _ => true
    | .rep f => ReleasePC.reached f.toNat
    | .switch _ => true
    | .ret => true

/-- The functions holding a RET row (`allEntries_retListed`). -/
def retFns : List Nat := [
  0x400014, 0x400047, 0x4000c0, 0x4000e0, 0x400100, 0x400120, 0x400140, 0x400160, 0x400180,
  0x4001a0, 0x4001c0, 0x4001e0, 0x400200, 0x400220, 0x400240, 0x400260, 0x400280, 0x4002a0,
  0x4002c0, 0x4002e0, 0x400310, 0x400330, 0x400350, 0x400370, 0x400390, 0x4003b0, 0x4003d0,
  0x400400, 0x400510, 0x400560, 0x4005f0, 0x400980, 0x4011a0, 0x405e70, 0x406010, 0x406060,
  0x4062b0, 0x406310, 0x4063b0, 0x406410, 0x406520, 0x406580, 0x4065d0, 0x4066d0, 0x406720,
  0x4067f0, 0x406820]

/-- A RET row's function is listed. -/
def retListed (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .ord _ .ret => retFns.contains (Sub.Kept.fnOf p.1.toNat)
  | _ => true

/-- A CALL row's continuation is reached, or its static callee has no RET. -/
def contReached (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .ord (.callPush n) np =>
    ReleasePC.reached (p.1.toNat + n) ||
      (match np with
       | .callDirect t => !retFns.contains t.toNat
       | .callIndirect t => !retFns.contains t.toNat
       | _ => false)
  | _ => true

theorem all_flatten {α : Type} {P : α → Bool} {ls : List (List α)}
    (each : ∀ l ∈ ls, l.all P = true) : ls.flatten.all P = true :=
  List.all_eq_true.mpr fun x m =>
    let ⟨l, ml, mx⟩ := List.mem_flatten.mp m
    List.all_eq_true.mp (each l ml) x mx

/-! The successor check runs per census region: one kernel evaluation of the whole
`allEntries` does not fit the light memory cap. -/

set_option maxRecDepth 65536 in
theorem succReached_SpecialRows : SpecialRows.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400000 : F400000.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400014 : F400014.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400047 : F400047.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400083 : F400083.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4000c0 : F4000c0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4000e0 : F4000e0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400100 : F400100.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400120 : F400120.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400140 : F400140.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400160 : F400160.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400180 : F400180.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4001a0 : F4001a0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4001c0 : F4001c0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4001e0 : F4001e0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400200 : F400200.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400220 : F400220.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400240 : F400240.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400260 : F400260.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400280 : F400280.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4002a0 : F4002a0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4002c0 : F4002c0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4002e0 : F4002e0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400310 : F400310.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400330 : F400330.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400350 : F400350.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400370 : F400370.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400390 : F400390.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4003b0 : F4003b0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4003d0 : F4003d0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4003f0 : F4003f0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400400 : F400400.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400510 : F400510.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400560 : F400560.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4005f0 : F4005f0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400980P0 : F400980P0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400980P1 : F400980P1.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F400980P2 : F400980P2.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P00 : F4011a0P00.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P01 : F4011a0P01.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P02 : F4011a0P02.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P03 : F4011a0P03.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P04 : F4011a0P04.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P05 : F4011a0P05.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P06 : F4011a0P06.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P07 : F4011a0P07.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P08 : F4011a0P08.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P09 : F4011a0P09.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P10 : F4011a0P10.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P11 : F4011a0P11.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P12 : F4011a0P12.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P13 : F4011a0P13.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P14 : F4011a0P14.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P15 : F4011a0P15.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P16 : F4011a0P16.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P17 : F4011a0P17.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P18 : F4011a0P18.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P19 : F4011a0P19.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4011a0P20 : F4011a0P20.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F405e1f : F405e1f.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F405e30 : F405e30.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F405e40 : F405e40.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F405e49 : F405e49.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F405e60 : F405e60.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F405e70 : F405e70.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F406010 : F406010.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F406060 : F406060.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4062b0 : F4062b0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F406310 : F406310.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4063b0 : F4063b0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F406410 : F406410.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F406520 : F406520.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F406578 : F406578.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F406580 : F406580.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4065d0 : F4065d0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4066d0 : F4066d0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F406720 : F406720.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F4067f0 : F4067f0.entries.all succReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem succReached_F406820 : F406820.entries.all succReached = true := by decide +kernel

theorem allEntries_succReached : All.allEntries.all succReached = true := by
  apply all_flatten
  intro l m
  simp only [All.allRegions, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact succReached_SpecialRows
  · exact succReached_F400000
  · exact succReached_F400014
  · exact succReached_F400047
  · exact succReached_F400083
  · exact succReached_F4000c0
  · exact succReached_F4000e0
  · exact succReached_F400100
  · exact succReached_F400120
  · exact succReached_F400140
  · exact succReached_F400160
  · exact succReached_F400180
  · exact succReached_F4001a0
  · exact succReached_F4001c0
  · exact succReached_F4001e0
  · exact succReached_F400200
  · exact succReached_F400220
  · exact succReached_F400240
  · exact succReached_F400260
  · exact succReached_F400280
  · exact succReached_F4002a0
  · exact succReached_F4002c0
  · exact succReached_F4002e0
  · exact succReached_F400310
  · exact succReached_F400330
  · exact succReached_F400350
  · exact succReached_F400370
  · exact succReached_F400390
  · exact succReached_F4003b0
  · exact succReached_F4003d0
  · exact succReached_F4003f0
  · exact succReached_F400400
  · exact succReached_F400510
  · exact succReached_F400560
  · exact succReached_F4005f0
  · exact succReached_F400980P0
  · exact succReached_F400980P1
  · exact succReached_F400980P2
  · exact succReached_F4011a0P00
  · exact succReached_F4011a0P01
  · exact succReached_F4011a0P02
  · exact succReached_F4011a0P03
  · exact succReached_F4011a0P04
  · exact succReached_F4011a0P05
  · exact succReached_F4011a0P06
  · exact succReached_F4011a0P07
  · exact succReached_F4011a0P08
  · exact succReached_F4011a0P09
  · exact succReached_F4011a0P10
  · exact succReached_F4011a0P11
  · exact succReached_F4011a0P12
  · exact succReached_F4011a0P13
  · exact succReached_F4011a0P14
  · exact succReached_F4011a0P15
  · exact succReached_F4011a0P16
  · exact succReached_F4011a0P17
  · exact succReached_F4011a0P18
  · exact succReached_F4011a0P19
  · exact succReached_F4011a0P20
  · exact succReached_F405e1f
  · exact succReached_F405e30
  · exact succReached_F405e40
  · exact succReached_F405e49
  · exact succReached_F405e60
  · exact succReached_F405e70
  · exact succReached_F406010
  · exact succReached_F406060
  · exact succReached_F4062b0
  · exact succReached_F406310
  · exact succReached_F4063b0
  · exact succReached_F406410
  · exact succReached_F406520
  · exact succReached_F406578
  · exact succReached_F406580
  · exact succReached_F4065d0
  · exact succReached_F4066d0
  · exact succReached_F406720
  · exact succReached_F4067f0
  · exact succReached_F406820

set_option maxRecDepth 65536 in
theorem allEntries_contReached : All.allEntries.all contReached = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem allEntries_retListed : All.allEntries.all retListed = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem indirect_reached : indirectTargets.all ReleasePC.reached = true := by decide +kernel

theorem retFns_mem {pc : BitVec 64} {se : StackEffect}
    (mem : (pc, .ord se .ret) ∈ All.allEntries) :
    Sub.Kept.fnOf pc.toNat ∈ retFns := by
  have ok := List.all_eq_true.mp allEntries_retListed _ mem
  simpa [retListed] using ok

/-- The continuation of a live CALL frame is reached, or its callee has no RET (as
`Sub.Pid1Stack.cont_retOk`). -/
theorem cont_reached {h s w} (inv : Invariant installed h s w) {f : CallFrame}
    (member : f ∈ callStack h) :
    ReleasePC.reached f.continuation.toNat = true ∨
      ∃ t, Sub.Kept.callTarget (Sub.Pid1Stack.callPC f) = some t ∧ t ∉ retFns := by
  obtain ⟨np, mem⟩ := Sub.Pid1Stack.frame_row inv member
  obtain ⟨t, shape, target, _⟩ := Sub.Kept.call_row mem
  obtain ⟨_, _, _, cont⟩ := Sub.Kept.frame_fn inv member
  have ok := List.all_eq_true.mp allEntries_contReached _ mem
  simp only [contReached, Bool.or_eq_true] at ok
  rcases ok with done | callee
  · exact .inl (cont ▸ done)
  · refine .inr ⟨t.toNat, target, ?_⟩
    rcases shape with rfl | rfl <;> simpa using callee

/-- The successor of an ordinary run is a reached gate PC. -/
theorem RunAfter.reached' {h s w i u} (r : RunAfter h s w i u) :
    ReleasePC.reached u.RIP.toNat = true := by
  have pcS := Census.gate_reached_of_gateInstruction r.gate
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached pcS
  have spec := specFn r.inv r.on rfl r.step
  have ok := List.all_eq_true.mp allEntries_succReached _ mem
  cases kind with
  | sys =>
    obtain ⟨_, _, _, _, issued, _⟩ := spec
    exact (r.ordinary issued.site).elim
  | ord se np =>
    obtain ⟨_, holds, next⟩ := spec
    cases np with
    | fall n =>
      rw [next.1]
      exact ok
    | branch t fo =>
      simp only [succReached, Bool.and_eq_true] at ok
      obtain ⟨_, _, _, _, dest⟩ := next
      cases fo with
      | none =>
        rcases dest with d | ⟨_, bad, _⟩
        · rw [d]; exact ok.1
        · cases bad
      | some fl =>
        rcases dest with d | ⟨_, same, d, _⟩
        · rw [d]; exact ok.1
        · cases same
          rw [d]; exact ok.2
    | callDirect t =>
      simp only [succReached, Bool.or_eq_true] at ok
      rcases ok with ok | crypto
      · rw [next.1]; exact ok
      · obtain ⟨row, m, e⟩ := List.any_eq_true.mp crypto
        exact (r.notCall ⟨row, m, by simpa using e⟩).elim
    | callIndirect t =>
      rw [next.1]
      exact List.all_eq_true.mp indirect_reached _ next.2
    | rep fl =>
      rcases next.2.2.2 with d | d
      · rw [d]; exact pcS
      · rw [d]; exact ok
    | switch j =>
      obtain ⟨hripJ, hbound⟩ := next
      have hlt := r.src.extra.stack.toSS.switch.bound r.on j hripJ
      exact List.all_eq_true.mp indirect_reached _ (hbound hlt).2
    | ret =>
      have frOk := List.all_eq_true.mp FrameTable.allEntries_frameOk _ mem
      simp only [FrameTable.entryFrameOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at frOk
      have good : FrameTable.frameOf s.RIP.toNat = .rel 0 .main ∨
          FrameTable.frameOf s.RIP.toNat = .rel 0 .shared ∨
          FrameTable.frameOf s.RIP.toNat = .phaseEpi 0 := by
        rcases frOk.2 with (m | sh) | ⟨_, e⟩
        · exact .inl m
        · exact .inr (.inl sh)
        · exact .inr (.inr e)
      have shownS := Control.activeContext r.on.1 r.on.2
      obtain ⟨f, tail, hcs, hrsp, _⟩ :=
        Sub.Pid1Stack.ret_top (r.src.extra.stack.toSS.visible _ shownS) good
      have hrsp' : stackPtr s = f.slot := hrsp
      have member : f ∈ callStack h := hcs ▸ List.mem_cons_self
      have top : stackTop s = f.continuation :=
        (r.src.extra.liveFrames f member).stackTop_eq r.on hrsp'
      rw [next.2.trans top]
      rcases cont_reached r.inv member with done | ⟨t, target, out⟩
      · exact done
      · have fn := Sub.Kept.fn_of_top r.inv (Sub.Kept.parts_of_src r.src)
          (Sub.Kept.past_of_src r.src) (.inl shownS) pcS hcs
        rw [target] at fn
        cases fn
        exact (out (retFns_mem mem)).elim

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
