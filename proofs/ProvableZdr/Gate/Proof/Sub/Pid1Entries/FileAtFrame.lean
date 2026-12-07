import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtStep
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Idle
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

/-! # The model file at the record point: frames

What one edge keeps, in the forms the tail walks use:

* contexts: a selected state's visible context is its own; a saved call hides PID 1; with no
  child outstanding, an edge that records a call starts with PID 1 hidden (`call_hidden`);
* `Stores s u`: `u` is `s` with bytes stored into PID 1's memory. `BackSpec pc` says a selected
  PID-1 instruction at `pc` is of this form; its rows come from the census rows
  (`backSpec_gate`, `backSpec_fast`), the jump table, RET and CALL;
* across such an instruction: the model file (`ready_stores`), the monitor's session
  (`session_run`), the outstanding child (`child_run`);
* across an edge that is not PID 1's own instruction, while PID 1 is visible: its memory
  (`bytes_other`, with any child), and with no child the session, the child and the file
  (`idle_visible`);
* `plain_run`: the control of an instruction of a zone without calls. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census

/-! ### Contexts -/

theorem visible_selected {u : KernelState} {ctx : Machine.ThreadContext}
    (sel : Control.selected u) (vis : Control.scrubContext u = some ctx) :
    ctx = Machine.ThreadContext.capture u :=
  (Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans vis)).symm

theorem selected_visible {u : KernelState} (sel : Control.selected u) :
    Control.scrubContext u = some (Machine.ThreadContext.capture u) :=
  Control.activeContext sel.1 sel.2

theorem selected_of_row {s u : KernelState} (row : Pid1Phase.RunRow s u)
    (sel : Control.selected s) : Control.selected u :=
  ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩

theorem hidden_of_carries {s : KernelState} {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    Control.scrubContext s = none := by
  rcases carries with p | ⟨wait, p⟩ | ⟨code, p⟩ <;>
    simp [Control.scrubContext, found, p, bind, Option.bind]

/-- A run edge records no call. -/
theorem run_noCall (s : KernelState) (i : StepInputs) (u : KernelState) (es : List Event) :
    (Edge.mk s (.run i) u es).call = none := by
  cases c : (Edge.mk s (.run i) u es).call with
  | none => rfl
  | some call =>
    rcases Contracts.Attempt.call_cases c with ⟨a, d, _⟩ | ⟨a, d⟩ <;> cases d

/-- With no child outstanding, an edge that records a call starts with PID 1 hidden. -/
theorem call_hidden {h s w d u es c} (inv : Invariant installed h s w)
    (noChild : outstandingChild h = none) (call : (Edge.mk s d u es).call = some c) :
    Control.scrubContext s = none := by
  have dom : ProcessDomain s.external none := noChild ▸ inv.endpoint.refined.lifetime.domain
  rcases Contracts.Attempt.call_cases call with ⟨a, reply, _⟩ | ⟨a, resume⟩
  · obtain ⟨ref, _, _⟩ := Contracts.Attempt.call_reply reply call
    have pid : c.tid = pid1 := dom.onlyTask _ _ (Contracts.Attempt.ref_task ref).1
    have key : ∀ t (r : KernelData.PendingSyscall s.external t), t = pid1 →
        Control.scrubContext s = none := by
      intro t r eq
      subst eq
      obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task r
      exact hidden_of_carries found (.inl phase)
    exact key _ ref pid
  · obtain ⟨_, task, entry, wait, found, phase, _⟩ := Contracts.Attempt.call_resume resume call
    have pid : c.tid = pid1 := dom.onlyTask _ _ found
    rw [pid] at found
    exact hidden_of_carries found (.inr (.inl ⟨wait, phase⟩))

/-- A completed saved entry resumes two bytes after a measured SYSCALL. -/
theorem completed_rip {s : KernelState} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (v : BitVec 64) : ∃ pc ∈ syscallPCs, (entry.complete v).RIP = BitVec.add pc 2 := by
  obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  exact ⟨pc, regs.site, (syscallComplete_rip entry v).trans rip⟩

/-! ### Exact stores -/

/-- `u` is `s` with bytes stored into PID 1's memory. -/
def Stores (s u : KernelState) : Prop :=
  ∃ xs : List (Nat × UInt8), u.external = { s.external with
    backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external)
      s.external.backing xs }

theorem Stores.of_ext {s u : KernelState} (ext : u.external = s.external) : Stores s u :=
  ⟨[], by rw [ext]; rfl⟩

/-- A selected PID-1 instruction at `pc` only stores bytes into PID 1's memory. -/
def BackSpec (pc : BitVec 64) : Prop :=
  ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es → Stores s u

/-- The instructions at `pcs` only store bytes into PID 1's memory. -/
def BackRegion (pcs : List (BitVec 64)) : Prop := ∀ pc ∈ pcs, BackSpec pc

theorem backRegion_nil : BackRegion [] := fun _ mem => by cases mem

theorem backRegion_cons {pc : BitVec 64} {pcs : List (BitVec 64)} (one : BackSpec pc)
    (rest : BackRegion pcs) : BackRegion (pc :: pcs) := by
  intro q mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact one
  · exact rest q tail

theorem backSpec_fast (row : FastEffectSite) : BackSpec row.pc :=
  fun m active atPC run => ⟨_, (WriteCensus.fastStepExactBacking row m active atPC run).2⟩

theorem backSpec_gate (row : GateEffectSite) : BackSpec row.pc :=
  fun m active atPC run => ⟨_, (WriteCensus.gateStepExactBacking row m active atPC run).2⟩

theorem backSpec_jump {pc : BitVec 64}
    (hjump : (jumpAt pc.toNat).isSome = true := by decide +kernel)
    (lo : 0x400000 ≤ pc.toNat := by decide) (hi : pc.toNat < 0x407000 := by decide) :
    BackSpec pc := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hjump
  intro h s i u es m active atPC run
  have hlo : 0x400000 ≤ s.RIP.toNat := atPC ▸ lo
  have hhi : s.RIP.toNat < 0x407000 := atPC ▸ hi
  exact .of_ext (Receive.jumpForm_step_exact f m active hlo hhi
    (jump_checked hlo hhi (atPC ▸ hf)) run).2.1

theorem backSpec_ret {pc : BitVec 64}
    (lo : 0x400000 ≤ pc.toNat := by decide) (hi : pc.toNat < 0x407000 := by decide)
    (opcode : Qemu.image.byte (0x23000 + (pc.toNat - 0x400000)) = 0xc3 := by decide +kernel) :
    BackSpec pc := by
  intro h s i u es m active atPC run
  obtain ⟨_, _, _, _, ext⟩ := gate_ret_execution m active (atPC ▸ lo) (atPC ▸ hi)
    (atPC ▸ opcode) run
  exact .of_ext ext

theorem backSpec_call {pc : BitVec 64} {len : Nat}
    (hlen : gateCallLength pc.toNat = some len := by decide +kernel) : BackSpec pc := by
  intro h s i u es m active atPC run
  obtain ⟨row, _, ip, _⟩ := gateCallSite_of_length (atPC ▸ hlen)
  obtain ⟨_, mem⟩ := row.effect m active ip run
  exact ⟨_, mem.trans (applyWrites_byteStores _ _)⟩

/-! ### Across stores -/

/-- Stores keep the model file when they keep the descriptor's four bytes. -/
theorem ready_stores {s u : KernelState} {off : Nat} (stores : Stores s u)
    (fd : ∀ j < 4, Control.gateByte u (0x5510dc + j) = Control.gateByte s (0x5510dc + j))
    (ready : Receive.ModelFileReady s off) : Receive.ModelFileReady u off := by
  obtain ⟨xs, ext⟩ := stores
  obtain ⟨r⟩ := ready
  obtain ⟨vm, storage⟩ := Receive.fileWriteInv_of_applyByteStores ext r.vm r.storage
  have bytes : bytesAt u 0x5510dc (littleBytes 4 r.fd) := by
    apply Receive.bytesAt_of_gateByte_eq r.fdBytes (by rw [Receive.littleBytes4_size]; decide)
    intro j small
    rw [Receive.littleBytes4_size] at small
    exact fd j small
  have lookup : descriptorFile? u pid1 r.fd = some r.opened := by
    simpa [descriptorFile?, KernelData.task?, KernelData.fileTable?, ext] using r.lookup
  exact ⟨⟨r.fd, r.opened, r.md, r.sz, r.ps, r.fdSmall, bytes, lookup, r.target, r.writable,
    r.offset, by rw [ext]; exact r.meta7, vm, storage⟩⟩

/-- A storing instruction is silent to the monitor's session. -/
theorem session_run {h : List Edge} {s u : KernelState} {i : StepInputs} {es : List Event}
    {v : Cursor} (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u v)
    (stores : Stores s u) :
    (monAt installed (h ++ [⟨s, .run i, u, es⟩])).session = (monAt installed h).session := by
  obtain ⟨xs, ext⟩ := stores
  exact (Launch.monAt_silent_fields invU (run_noCall s i u es) (by
    change u.external.drivers.nsmRequests = s.external.drivers.nsmRequests
    rw [ext])).1

/-- An instruction keeps the outstanding child. -/
theorem child_run (h : List Edge) (s : KernelState) (i : StepInputs) (u : KernelState)
    (es : List Event) :
    outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = outstandingChild h := by
  rw [outstandingChild_snoc]
  simp [childAfter, run_noCall]

/-- The carried fact across a storing instruction that keeps the descriptor's bytes. -/
theorem carried_run {h : List Edge} {s u : KernelState} {i : StepInputs} {es : List Event}
    {v : Cursor} (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u v)
    (stores : Stores s u)
    (fd : ∀ j < 4, Control.gateByte u (0x5510dc + j) = Control.gateByte s (0x5510dc + j))
    (carried : Carried h s) : Carried (h ++ [⟨s, .run i, u, es⟩]) u := by
  intro kw keys j phase
  rw [session_run invU stores] at phase
  exact ready_stores stores fd (carried kw keys j phase)

/-- The bytes form of the carried fact across a storing instruction that keeps the index, the
descriptor and the state. -/
theorem kept_run {s u : KernelState} (stores : Stores s u)
    (bytes : ∀ a, 0x5510d8 ≤ a → a < 0x5510e1 → Control.gateByte u a = Control.gateByte s a)
    (kept : Kept s) : Kept u := by
  intro state
  rw [bytes 0x5510e0 (by decide) (by decide)] at state
  obtain ⟨j, small, index, ready⟩ := kept state
  refine ⟨j, small, ?_, ready_stores stores (fun k lt => bytes _ (by omega) (by omega)) ready⟩
  apply Receive.bytesAt_of_gateByte_eq index (by rw [Receive.littleBytes4_size]; decide)
  intro k lt
  rw [Receive.littleBytes4_size] at lt
  exact bytes _ (by omega) (by omega)

/-! ### Edges that are not PID 1's own instruction -/

/-- While PID 1 is visible, an edge that is not its own instruction keeps its memory, with or
without a child. -/
theorem bytes_other {h s w d u es} (x : InvariantExtra h s) (_inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    {ctx : Machine.ThreadContext} (vis : Control.scrubContext s = some ctx)
    {a : Nat} (range : Pid1BssAddress a) : Control.gateByte u a = Control.gateByte s a := by
  have pk := x.prefixData mi
  have hidden {task entry} (found : s.external.task? pid1 = some task)
      (carries : Coverage.Carries task.phase entry) : False := by
    rw [hidden_of_carries found carries] at vis
    cases vis
  obtain ⟨rel, _⟩ := avoidRel_nonPid1Run (Q := fun _ => True) pk x.noKvmDevice mi notOwn
    (fun answers call _ _ _ => by
      obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task call
      exact (hidden found (.inl phase)).elim)
    (fun answers task entry wait _ found phase =>
      (hidden found (.inr (.inl ⟨wait, phase⟩))).elim)
    step
  exact rel.bytes pk a range trivial

/-- With no child outstanding and PID 1 visible, an edge that is not its own instruction is
idle. -/
theorem idle_visible {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (noChild : outstandingChild h = none) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    {ctx : Machine.ThreadContext} (vis : Control.scrubContext s = some ctx) :
    Idle h ⟨s, d, u, es⟩ := by
  refine idleFrame inv mi noChild step notOwn ?_
  cases c : (Edge.mk s d u es).call with
  | none => rfl
  | some call =>
    rw [call_hidden inv noChild c] at vis
    cases vis

/-- The carried fact across an idle edge. -/
theorem carried_idle {h : List Edge} {e : Edge} (idle : Idle h e)
    (carried : Carried h e.before) : Carried (h ++ [e]) e.after := by
  intro kw keys j phase
  rw [idle.session] at phase
  exact idle.files _ (carried kw keys j phase)

/-! ### Plain zones -/

private def keeps : StackEffect → Bool
  | .keep | .add _ | .setConst _ | .fromR12 => true
  | _ => false

/-- The rows of a plain zone: no SYSCALL, CALL, RET, REP or switch; the stack is kept; every
successor is in the zone or one of the exits. -/
def plainOk (zone exits : List Nat) (p : BitVec 64 × StepKind) : Bool :=
  if zone.contains p.1.toNat then
    match p.2 with
    | .sys => false
    | .ord se np =>
      keeps se &&
        match np with
        | .fall nxt => (zone ++ exits).contains nxt.toNat
        | .branch tgt none => (zone ++ exits).contains tgt.toNat
        | .branch tgt (some fl) =>
            (zone ++ exits).contains tgt.toNat && (zone ++ exits).contains fl.toNat
        | _ => false
  else true

private theorem keeps_spec {se : StackEffect} {s u : KernelState} {i es}
    (ok : keeps se = true) (holds : se.Holds s u i es) :
    stackChange ⟨s, .run i, u, es⟩ = .keep := by
  cases se <;> first | exact holds.2 | cases ok

/-- One selected instruction of a plain zone: an ordinary row that keeps the call stack and
lands in the zone or on an exit. -/
theorem plain_run (zone exits : List Nat)
    (sweep : All.allEntries.all (plainOk zone exits) = true)
    (reached : ∀ n ∈ zone, ReleasePC.reached n = true)
    {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (inside : s.RIP.toNat ∈ zone) :
    Pid1Phase.RunRow s u ∧ stackChange ⟨s, .run i, u, es⟩ = .keep ∧
      (u.RIP.toNat ∈ zone ∨ u.RIP.toNat ∈ exits) := by
  obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached (reached _ inside)
  have hok := List.all_eq_true.mp sweep (s.RIP, kind) hmem
  have hspec := hspecFn inv active rfl step
  dsimp only [plainOk] at hok
  rw [List.contains_iff_mem.mpr inside] at hok
  simp only [↓reduceIte] at hok
  have next {n : Nat} (ok : (zone ++ exits).contains n = true) (at_ : u.RIP.toNat = n) :
      u.RIP.toNat ∈ zone ∨ u.RIP.toNat ∈ exits := by
    rw [at_]
    exact List.mem_append.mp (List.contains_iff_mem.mp ok)
  cases kind with
  | sys => cases hok
  | ord se np =>
    obtain ⟨row, hse, hnp⟩ := hspec
    rw [Bool.and_eq_true] at hok
    obtain ⟨hkeep, hnext⟩ := hok
    refine ⟨row, keeps_spec hkeep hse, ?_⟩
    cases np with
    | fall nxt => exact next hnext (congrArg BitVec.toNat hnp.1)
    | branch tgt fallOpt =>
      cases fallOpt with
      | none =>
        rcases hnp.2.2.2.2 with ht | ⟨_, hbad, _, _⟩
        · exact next hnext (congrArg BitVec.toNat ht)
        · cases hbad
      | some fl =>
        simp only [Bool.and_eq_true] at hnext
        rcases hnp.2.2.2.2 with ht | ⟨f, hf, hrip, _⟩
        · exact next hnext.1 (congrArg BitVec.toNat ht)
        · cases Option.some.inj hf
          exact next hnext.2 (congrArg BitVec.toNat hrip)
    | callDirect _ => cases hnext
    | callIndirect _ => cases hnext
    | rep _ => cases hnext
    | switch _ => cases hnext
    | ret => cases hnext

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
