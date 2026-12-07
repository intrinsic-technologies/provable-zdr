import ProvableZdr.Gate.Proof.Machine.Cut.RestRoute
import ProvableZdr.Gate.Proof.Machine.Cut.RestArrival
import ProvableZdr.Gate.Census.Rows.F400083
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F406580
import ProvableZdr.Gate.Census.Prov.Assignment
import ProvableZdr.Gate.Proof.WriteCensus.Step
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400980P1
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400980P2
import ProvableZdr.Gate.Contracts.Cleanup.ScrubCuts
import ProvableZdr.Gate.Contracts.Cleanup.PauseEntry
import ProvableZdr.Gate.Contracts.Boot.RecordPrefix
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # The PC fields at a cut PC from the measured predecessor

One quiet PID-1 instruction from each of the thirteen `cutSources` into its cut PC. The source
facts a predecessor needs are `CutSource`; three predecessors need none:

* `0x401146` (JMP back to the record loop): the source `WireRefinement.record` (the record range
  `recordScrub ≤ RIP ≤ recordBack`), kept by the JMP;
* `0x4000a7` (the final REP STOSB): `Cleanup.terminal_scrub_cuts`;
* `0x4000b0` (JMP in the pause loop): the source `ScrubProgress.terminal` (PID 1 is in the pause
  loop), kept by the JMP. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census

/-- The `serving` cut's body at a state. -/
def ServingAt (h : List Edge) (s : KernelState) (w : Cursor) : Prop :=
  ∃ k, HasKeys (rxAt installed h) k ∧ keysAt s k ∧ w.ready = true ∧ w.next < 2^64 ∧
    bytesAt s 0x5510d0 (littleBytes 8 w.next)

/-- The `send` cut's body at a state, with the length in `len`. -/
def SendingAt (h : List Edge) (s : KernelState) (len : BitVec 64) : Prop :=
  ∃ f next, (monAt installed h).session.phase = .sending f next ∧
    bytesAt s 0x5510e1 f.encode ∧ len = BitVec.ofNat 64 f.encode.size

/-- The `createOpen` cut's body. -/
def CreatingAt (h : List Edge) : Prop := ∃ kw keys, (monAt installed h).session.phase = .creating kw keys

/-- The source facts at the ten predecessors of a cut PC that the invariant does not carry. -/
structure CutSource (h : List Edge) (s : KernelState) (w : Cursor) : Prop where
  initial : s.RIP.toNat = 0x400b56 → Boot.InitialRecordFacts h s
  serving : s.RIP.toNat ∈ [0x400ec8, 0x403aec, 0x40659c] → ServingAt h s w
  document : s.RIP.toNat = 0x400d88 → SendingAt h s (s.regValue .r15)
  writes : s.RIP.toNat ∈ [0x400e5f, 0x400f76, 0x401074, 0x401163] → SendingAt h s (s.regValue .rdx)
  create : s.RIP.toNat = 0x400fdc → CreatingAt h

theorem PcFields.mk' {h u w}
    (record : u.RIP.toNat = 0x400b5d →
      RecordMemory u (rxAt installed h) (monAt installed h).session.phase w.ready w.next)
    (serving : u.RIP.toNat ∈ [0x400eca, 0x403af3, 0x40659f] → ServingAt h u w)
    (send : u.RIP.toNat ∈ ReleasePC.frameWrites → SendingAt h u (u.regValue .rdx))
    (paused : u.RIP.toNat = 0x4000a9 → ∀ off < 0x14c728, bytesAt u (0x408000 + off) (octets [0]))
    (create : u.RIP.toNat = 0x4003b0 → CreatingAt h) : PcFields h u w :=
  ⟨fun r => record (by rw [r.2.2]; rfl), fun _ m => serving m, fun _ m => send m,
    fun _ e => paused e, fun _ e => create (by rw [e]; rfl)⟩

theorem rip_of_toNat {s : KernelState} {n : Nat} (pc : s.RIP.toNat = n) (lt : n < 2^64 := by decide) :
    s.RIP = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [pc]; exact (Nat.mod_eq_of_lt lt).symm)

theorem memory_of_external {s u : KernelState} (ext : u.external = s.external) : memory u = memory s := by
  funext tid a n
  unfold memory
  rw [ext]

theorem bytesAt_of_external {s u : KernelState} (ext : u.external = s.external) {a b}
    (old : bytesAt s a b) : bytesAt u a b := by
  unfold bytesAt at *
  rw [memory_of_external ext]
  exact old

theorem keysAt_of_external {s u : KernelState} (ext : u.external = s.external) {k}
    (old : keysAt s k) : keysAt u k :=
  ⟨old.1, old.2.1, bytesAt_of_external ext old.2.2.1, bytesAt_of_external ext old.2.2.2⟩

theorem recordMemory_of_external {s u : KernelState} (ext : u.external = s.external) {rx p r n}
    (old : RecordMemory s rx p r n) : RecordMemory u rx p r n := by
  unfold RecordMemory keysAt bytesAt at *
  rw [memory_of_external ext]
  exact old

theorem quiet_rx {h s d u es} (quiet : NoEmission h s d u es) :
    rxAt installed (h ++ [Edge.mk s d u es]) = rxAt installed h := quiet.2.2.1

theorem quiet_session {h s d u es} (quiet : NoEmission h s d u es) :
    (monAt installed (h ++ [Edge.mk s d u es])).session = (monAt installed h).session := by
  rw [quiet.2.2.2.2]

theorem ServingAt.carry {h s d u es w} (quiet : NoEmission h s d u es) (ext : u.external = s.external)
    (old : ServingAt h s w) : ServingAt (h ++ [Edge.mk s d u es]) u w := by
  obtain ⟨k, hk, keys, r, lt, b⟩ := old
  exact ⟨k, by rw [quiet_rx quiet]; exact hk, keysAt_of_external ext keys, r, lt,
    bytesAt_of_external ext b⟩

theorem SendingAt.carry {h s d u es len} (quiet : NoEmission h s d u es)
    (ext : u.external = s.external) (old : SendingAt h s len) :
    SendingAt (h ++ [Edge.mk s d u es]) u len := by
  obtain ⟨f, n, ph, b, l⟩ := old
  exact ⟨f, n, by rw [quiet_session quiet]; exact ph, bytesAt_of_external ext b, l⟩

theorem CreatingAt.carry {h s d u es} (quiet : NoEmission h s d u es) (old : CreatingAt h) :
    CreatingAt (h ++ [Edge.mk s d u es]) := by
  obtain ⟨kw, keys, ph⟩ := old
  exact ⟨kw, keys, by rw [quiet_session quiet]; exact ph⟩

/-- A census row without stores keeps the kernel data. -/
theorem gate_external {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = row.pc) (run : Engine.step P s (.run i) = .next u es)
    (hno : ∀ st, WriteCensus.effectNoMemWrites (row.effect st) = true := by intro _; rfl) :
    u.external = s.external := by
  obtain ⟨_, ext⟩ := WriteCensus.gateStepExactBacking row m active atPC run
  rw [(privconst% ProvableZdr.Gate.Proof.WriteCensus.Step
    ProvableZdr.Gate.Proof.WriteCensus.flatMap_writeBytes_nil_of_noMem) (hno _)] at ext
  exact ext

theorem fast_external {h s i u es} (row : FastEffectSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = row.pc) (run : Engine.step P s (.run i) = .next u es)
    (hno : ∀ st, WriteCensus.effectNoMemWrites (row.effect st) = true := by intro _; rfl) :
    u.external = s.external := by
  obtain ⟨_, ext⟩ := WriteCensus.fastStepExactBacking row m active atPC run
  rw [(privconst% ProvableZdr.Gate.Proof.WriteCensus.Step
    ProvableZdr.Gate.Proof.WriteCensus.flatMap_writeBytes_nil_of_noMem) (hno _)] at ext
  exact ext

/-- A relative JMP/Jcc keeps the kernel data. -/
theorem jump_external {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) (jump : (jumpAt s.RIP.toNat).isSome = true)
    (run : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp jump
  exact ((privconst% ProvableZdr.Gate.Census.Step ProvableZdr.Gate.Proof.Census.jumpForm_step_df)
    f m active lo hi (jump_checked lo hi hf) run).1

/-- A taken unconditional branch row. -/
theorem branch_target {h s w i u es pc t} (spec : StepSpec pc (.ord .keep (.branch t none)))
    (inv : Invariant installed h s w) (sel : Control.selected s) (atPC : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es) : u.RIP = t := by
  obtain ⟨_, _, next⟩ := spec inv sel atPC run
  obtain ⟨_, _, _, _, taken | ⟨f, some, _, _⟩⟩ := next
  · exact taken
  · cases some

/-- A fallthrough row. -/
theorem fall_target {h s w i u es pc n se} (spec : StepSpec pc (.ord se (.fall n)))
    (inv : Invariant installed h s w) (sel : Control.selected s) (atPC : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es) : u.RIP = n :=
  (spec inv sel atPC run).2.2.1

theorem direct_target {h s w i u es pc t se} (spec : StepSpec pc (.ord se (.callDirect t)))
    (inv : Invariant installed h s w) (sel : Control.selected s) (atPC : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es) : u.RIP = t :=
  (spec inv sel atPC run).2.2.1

/-! ### The thirteen arrivals -/

section Arrivals
variable {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
  (step : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
include inv sel step quiet

/-- `0x401146 → 0x400b5d`: the record range's memory, kept by the JMP. -/
theorem arrive_recordBack (pc : s.RIP.toNat = 0x401146) :
    PcFields (h ++ [Edge.mk s (.run i) u es]) u w := by
  have atPC := rip_of_toNat pc
  have m := inv.endpoint.refined.machine
  have ext := jump_external m sel (by omega) (by omega) (by rw [pc]; decide +kernel) step
  have rip := branch_target F400980P2.step401146 inv sel atPC step
  have nonempty := Cleanup.history_nonempty_of_pc inv (by rw [atPC]; decide)
  have r := (inv.endpoint.refined.wire nonempty).record sel (by rw [pc]; decide) (by rw [pc]; decide)
  have ripN : u.RIP.toNat = 0x400b5d := by rw [rip]; rfl
  refine PcFields.mk' (fun _ => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · rw [quiet_rx quiet, quiet_session quiet]
    exact recordMemory_of_external ext r
  all_goals (rw [ripN] at x; exact absurd x (by decide))

omit quiet in
/-- `0x400b56 → 0x400b5d`: setting ACTIVE, from the boot facts. -/
theorem arrive_initial (pc : s.RIP.toNat = 0x400b56) (facts : Boot.InitialRecordFacts h s) :
    PcFields (h ++ [Edge.mk s (.run i) u es]) u w := by
  have atPC := rip_of_toNat pc
  have entry := Boot.initial_record_entry (w := w) inv sel atPC facts i step
  obtain ⟨rip, _, r⟩ := entry
  have ripN : u.RIP.toNat = 0x400b5d := by rw [rip]; rfl
  refine PcFields.mk' (fun _ => r) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
  all_goals (rw [ripN] at x; exact absurd x (by decide))

/-- `0x400ec8 → 0x400eca`, `0x403aec → 0x403af3`, `0x40659c → 0x40659f`: the serving facts, kept by
an instruction without stores. -/
theorem arrive_serving (pc : s.RIP.toNat ∈ [0x400ec8, 0x403aec, 0x40659c]) (src : ServingAt h s w) :
    PcFields (h ++ [Edge.mk s (.run i) u es]) u w := by
  have m := inv.endpoint.refined.machine
  have both : u.external = s.external ∧ u.RIP.toNat ∈ [0x400eca, 0x403af3, 0x40659f] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
    rcases pc with pc | pc | pc
    · have atPC := rip_of_toNat pc
      exact ⟨gate_external F400980P1.row400ec8 m sel atPC step,
        by rw [fall_target F400980P1.step400ec8 inv sel atPC step]; decide⟩
    · have atPC := rip_of_toNat pc
      exact ⟨fast_external F4011a0P10.row403aec m sel atPC step,
        by rw [fall_target F4011a0P10.step403aec inv sel atPC step]; decide⟩
    · have atPC := rip_of_toNat pc
      exact ⟨gate_external F406580.row40659c m sel atPC step,
        by rw [fall_target F406580.step40659c inv sel atPC step]; decide⟩
  obtain ⟨ext, ripN⟩ := both
  have sv := src.carry quiet ext
  refine PcFields.mk' (fun x => ?_) (fun _ => sv) (fun x => ?_) (fun x => ?_) (fun x => ?_)
  all_goals (simp only [ReleasePC.frameWrites, List.mem_cons, List.not_mem_nil, or_false] at ripN x; omega)

/-- `0x400d88 → 0x400d8b` (`MOV RDX, R15` before the DOC write). -/
theorem arrive_document (pc : s.RIP.toNat = 0x400d88) (src : SendingAt h s (s.regValue .r15)) :
    PcFields (h ++ [Edge.mk s (.run i) u es]) u w := by
  have m := inv.endpoint.refined.machine
  have atPC := rip_of_toNat pc
  have ext := gate_external F400980P1.row400d88 m sel atPC step
  have assign := (Prov.assignGate F400980P1.row400d88 .rdx (.copy .r15) (fun _ _ _ eff => eff.writes)
    (by intro _; rfl)) m sel atPC step
  have rdx : u.regValue .rdx = s.regValue .r15 := by
    simpa [RegisterSource.value] using assign .rdx
  have ripN : u.RIP.toNat = 0x400d8b := by rw [fall_target F400980P1.step400d88 inv sel atPC step]; rfl
  have sd := src.carry quiet ext
  rw [← rdx] at sd
  refine PcFields.mk' (fun x => ?_) (fun x => ?_) (fun _ => sd) (fun x => ?_) (fun x => ?_)
  all_goals (rw [ripN] at x; exact absurd x (by decide))

/-- `0x400e5f/0x400f76/0x401074/0x401163 →` the READY, REPLY and FAIL writes (`MOV RSI, imm`). -/
theorem arrive_writes (pc : s.RIP.toNat ∈ [0x400e5f, 0x400f76, 0x401074, 0x401163])
    (src : SendingAt h s (s.regValue .rdx)) : PcFields (h ++ [Edge.mk s (.run i) u es]) u w := by
  have m := inv.endpoint.refined.machine
  have both : u.external = s.external ∧ u.regValue .rdx = s.regValue .rdx ∧
      u.RIP.toNat ∈ ReleasePC.frameWrites := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
    rcases pc with pc | pc | pc | pc
    · have atPC := rip_of_toNat pc
      exact ⟨gate_external F400980P1.row400e5f m sel atPC step,
        Sub.Kept.RegRows.R400980P1.reg400e5f inv sel pc step .rdx (by decide),
        by rw [fall_target F400980P1.step400e5f inv sel atPC step]; decide⟩
    · have atPC := rip_of_toNat pc
      exact ⟨gate_external F400980P2.row400f76 m sel atPC step,
        Sub.Kept.RegRows.R400980P2.reg400f76 inv sel pc step .rdx (by decide),
        by rw [fall_target F400980P2.step400f76 inv sel atPC step]; decide⟩
    · have atPC := rip_of_toNat pc
      exact ⟨gate_external F400980P2.row401074 m sel atPC step,
        Sub.Kept.RegRows.R400980P2.reg401074 inv sel pc step .rdx (by decide),
        by rw [fall_target F400980P2.step401074 inv sel atPC step]; decide⟩
    · have atPC := rip_of_toNat pc
      exact ⟨gate_external F400980P2.row401163 m sel atPC step,
        Sub.Kept.RegRows.R400980P2.reg401163 inv sel pc step .rdx (by decide),
        by rw [fall_target F400980P2.step401163 inv sel atPC step]; decide⟩
  obtain ⟨ext, rdx, ripN⟩ := both
  have sd := src.carry quiet ext
  rw [← rdx] at sd
  refine PcFields.mk' (fun x => ?_) (fun x => ?_) (fun _ => sd) (fun x => ?_) (fun x => ?_)
  all_goals (simp only [ReleasePC.frameWrites, List.mem_cons, List.not_mem_nil, or_false] at ripN x; omega)

/-- `0x400fdc → 0x4003b0` (the CALL into `open_once`): the creating phase. -/
theorem arrive_create (pc : s.RIP.toNat = 0x400fdc) (src : CreatingAt h) :
    PcFields (h ++ [Edge.mk s (.run i) u es]) u w := by
  have atPC := rip_of_toNat pc
  have ripN : u.RIP.toNat = 0x4003b0 := by
    rw [direct_target F400980P2.step400fdc inv sel atPC step]; rfl
  have c := src.carry quiet
  refine PcFields.mk' (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun _ => c)
  all_goals (rw [ripN] at x; exact absurd x (by decide))

omit quiet in
/-- `0x4000a7 → 0x4000a9` (the last REP STOSB iteration): `Cleanup.terminal_scrub_cuts`. -/
theorem arrive_scrubRep (pc : s.RIP.toNat = 0x4000a7) :
    PcFields (h ++ [Edge.mk s (.run i) u es]) u w := by
  have atPC := rip_of_toNat pc
  obtain ⟨_, v, _, _, ran, _⟩ := Cleanup.terminal_scrub_iteration inv sel atPC i
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans step)
  exact PcFields.of_cuts (Cleanup.terminal_scrub_cuts (w := w) inv sel atPC i ran).1

omit quiet in
/-- `0x4000b0 → 0x4000a9` (JMP in the pause loop): the finished wipe, kept by the JMP. -/
theorem arrive_pauseBack (pc : s.RIP.toNat = 0x4000b0) :
    PcFields (h ++ [Edge.mk s (.run i) u es]) u w := by
  have atPC := rip_of_toNat pc
  have m := inv.endpoint.refined.machine
  have ext := jump_external m sel (by omega) (by omega) (by rw [pc]; decide +kernel) step
  have rip := branch_target F400083.step4000b0 inv sel atPC step
  have ripN : u.RIP.toNat = 0x4000a9 := by rw [rip]; rfl
  have atPause : Control.AtPause s :=
    ⟨_, Control.activeContext sel.1 sel.2, by
      change s.RIP.toNat ∈ ReleasePC.pauseLoop
      rw [pc]; decide⟩
  have fill := m.scrub.terminal (.inl atPause)
  have zero : ∀ off < 0x14c728, bytesAt u (0x408000 + off) (octets [0]) := by
    intro off lt
    apply bytesAt_of_external ext
    have g := fill (0x408000 + off) (by simp [ByteScrub.dst])
      (by simp [ByteScrub.dst, ByteScrub.count]; omega)
    exact Control.memory_byte g
  refine PcFields.mk' (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun _ => zero) (fun x => ?_)
  all_goals (rw [ripN] at x; exact absurd x (by decide))

end Arrivals

/-- The PC fields at the target of a quiet PID-1 instruction from a cut source. -/
theorem arrive {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (src : CutSource h s w) (pc : s.RIP.toNat ∈ cutSources) :
    PcFields (h ++ [Edge.mk s (.run i) u es]) u w := by
  simp only [cutSources, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
  · exact arrive_initial inv sel step pc (src.initial pc)
  · exact arrive_recordBack inv sel step quiet pc
  all_goals first
    | exact arrive_serving inv sel step quiet (by rw [pc]; decide) (src.serving (by rw [pc]; decide))
    | exact arrive_document inv sel step quiet pc (src.document pc)
    | exact arrive_writes inv sel step quiet (by rw [pc]; decide) (src.writes (by rw [pc]; decide))
    | exact arrive_scrubRep inv sel step pc
    | exact arrive_pauseBack inv sel step pc
    | exact arrive_create inv sel step quiet pc (src.create pc)

/-- The residue of `pcFields_rest` from the source facts: an uncovered instruction of PID 1 into
a cut PC at which PID 1 is selected ran at a cut source (`cut_route`), and the arrival from that
source gives the five fields (`arrive`). -/
theorem pcFields_residue {h s w d u es} (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    (src : ¬ GateCase.Covered h s d → parentInstruction ⟨s, d, u, es⟩ ≠ none →
      CutPc u.RIP = true → Control.selected u → CutSource h s w) :
    ¬ GateCase.Covered h s d → CutPc u.RIP = true → Control.selected u →
      parentInstruction ⟨s, d, u, es⟩ ≠ none → PcFields (h ++ [Edge.mk s d u es]) u w := by
  intro cov cut selu pi
  have facts := src cov pi cut selu
  obtain ⟨⟨i, rfl⟩, sel⟩ := run_of_parentInstruction pi
  have sb : SwitchBounds := switchBounds_of_coverage Coverage.gateTransferCoverage_local
    Receive.pid1VisibleKept_closed (fun inv => reached_machineInv inv)
  exact arrive inv sel step quiet facts
    (cut_route inv sb (retAligned inv sel) sel step selu (cutPc_mem cut))

end ProvableZdr.Gate.Proof.Cut
