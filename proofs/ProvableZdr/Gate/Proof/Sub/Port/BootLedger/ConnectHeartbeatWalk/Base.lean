import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Frame
import ProvableZdr.Gate.Census.Rows.F400510
import ProvableZdr.Gate.Census.Rows.F400560
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400510
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400560
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Contracts.CallSetup.StoreBytes
import ProvableZdr.Gate.Contracts.CallSetup.CallOrigins
import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import ProvableZdr.Gate.Census.Prov.Facts

/-! # Boot ledger walk: shared step facts

Facts about one selected PID-1 instruction inside `boot::connect` and `boot::heartbeat`: the
captured context, the frame part (`Moved`: stages, descriptors and peers), the call chain after a
keep, push or pop, the exact stack pointer from the RSP table, and the status flags. -/

namespace ProvableZdr.Gate.Proof.Boot.W2
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup X86 X86Proofs Census

theorem capture_get (s : KernelState) (r : X86.Syntax.Reg) :
    (ThreadContext.capture s).get r = s.regValue r := by
  cases r <;> rfl

theorem capture_rip (s : KernelState) : (ThreadContext.capture s).RIP = s.RIP := rfl

theorem capture_rflags (s : KernelState) : (ThreadContext.capture s).RFLAGS = s.RFLAGS := rfl

theorem reg_capture (s : KernelState) (r : X86.Syntax.Reg) :
    reg (ThreadContext.capture s) r = (s.regValue r).toNat := by
  unfold reg; rw [capture_get]

theorem reg32_capture (s : KernelState) (r : X86.Syntax.Reg) :
    reg32 (ThreadContext.capture s) r = (s.regValue r).toNat % 2 ^ 32 := by
  unfold reg32; rw [capture_get]

/-- The frame part of a selected PID-1 instruction. -/
structure Moved (h : List Edge) (s : KernelState) (i : StepInputs) (u : KernelState)
    (es : List Event) : Prop where
  sel : Control.selected u
  stage : ∀ st : Stage, st.Holds h → st.Holds (h ++ [⟨s, .run i, u, es⟩])
  fd : ∀ fd, descriptorFile? u pid1 fd = descriptorFile? s pid1 fd
  socks : ∀ t, u.external.socketForTarget? t = s.external.socketForTarget? t

theorem selected_of_runRow {s u : KernelState} (active : Control.selected s)
    (row : Pid1Phase.RunRow s u) : Control.selected u :=
  ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩

theorem moved {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) : Moved h s i u es := by
  obtain ⟨st, fd, _⟩ := run_frame inv mi active step
  exact ⟨selU, st, fd, run_sockets inv mi active step⟩

namespace Moved
variable {h : List Edge} {s : KernelState} {i : StepInputs} {u : KernelState} {es : List Event}

theorem sockFd (mv : Moved h s i u es) {fd id : Nat} (old : SockFd s fd id) : SockFd u fd id := by
  unfold SockFd at *; rw [mv.fd]; exact old

theorem peerFd (mv : Moved h s i u es) {fd : Nat} (old : PeerFd s fd) : PeerFd u fd :=
  PeerFd.transport (mv.fd fd) mv.socks old

theorem connectPeer (mv : Moved h s i u es) {second fd} (old : ConnectPeer second s fd) :
    ConnectPeer second u fd :=
  old.transport mv.peerFd (fun _ => LivePeerFd.transport (mv.fd _) mv.socks)

theorem heartbeat (mv : Moved h s i u es) {st : Nat → Stage} {fd fd' : Nat} (same : fd' = fd)
    (old : HeartbeatAt st h s fd) : HeartbeatAt st (h ++ [⟨s, .run i, u, es⟩]) u fd' := by
  subst same
  obtain ⟨id, holds, sock, peer⟩ := old
  exact ⟨id, mv.stage _ holds, mv.sockFd sock, (st id).heartbeatPeer_transport mv.peerFd
    (LivePeerFd.transport (mv.fd _) mv.socks) peer⟩

end Moved

/-! ## The call chain -/

theorem callers_keep {h : List Edge} {e : Edge} (k : stackChange e = .keep) :
    callers (h ++ [e]) = callers h := by
  unfold callers; rw [callStack_snoc, k]; rfl

theorem callers_push {h : List Edge} {e : Edge} {f : CallFrame} (k : stackChange e = .push f) :
    callers (h ++ [e]) = f.edge.before.RIP.toNat :: callers h := by
  unfold callers; rw [callStack_snoc, k]; rfl

theorem callers_pop {h : List Edge} {e : Edge} (k : stackChange e = .pop) :
    callers (h ++ [e]) = (callers h).tail := by
  unfold callers; rw [callStack_snoc, k]; simp [adjustStack, List.map_tail]

/-! ## Straight-line steps -/

/-- A fallthrough step with a `keep` or `add` stack effect. -/
theorem fall_keep {h s w i u es} {pc nx : BitVec 64} (inv : Invariant installed h s w)
    (active : Control.selected s) (atPC : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es)
    (spec : StepSpec pc (.ord .keep (.fall nx))) :
    Control.selected u ∧ u.RIP = nx ∧ callers (h ++ [⟨s, .run i, u, es⟩]) = callers h := by
  obtain ⟨row, ⟨_, k⟩, ⟨rip, _⟩⟩ := spec inv active atPC step
  exact ⟨selected_of_runRow active row, rip, callers_keep k⟩

theorem fall_add {h s w i u es} {pc nx d : BitVec 64} (inv : Invariant installed h s w)
    (active : Control.selected s) (atPC : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es)
    (spec : StepSpec pc (.ord (.add d) (.fall nx))) :
    Control.selected u ∧ u.RIP = nx ∧ callers (h ++ [⟨s, .run i, u, es⟩]) = callers h := by
  obtain ⟨row, ⟨_, k⟩, ⟨rip, _⟩⟩ := spec inv active atPC step
  exact ⟨selected_of_runRow active row, rip, callers_keep k⟩

/-- A short conditional jump, with the exact direction and the registers and memory kept. -/
theorem jcc8 {h s w i u es} {pc : BitVec 64} (cc : BitVec 4) (d : BitVec 8)
    (inv : Invariant installed h s w)
    (active : Control.selected s) (atPC : s.RIP = pc)
    (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat < 0x407000) (check : (JumpForm.jcc8 cc d).check pc = true)
    (step : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.GPR = s.GPR ∧
      u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
            then (JumpForm.jcc8 cc d).target pc else BitVec.add pc 2 := by
  subst atPC
  obtain ⟨_, ext, regs, dest⟩ := Receive.jumpForm_step_exact (.jcc8 cc d) inv.endpoint.refined.machine
    active lo hi check step
  exact ⟨ext, regs, dest⟩

theorem reg_of_gpr {s u : KernelState} (regs : u.GPR = s.GPR) (r : X86.Syntax.Reg) :
    u.regValue r = s.regValue r :=
  Sub.Kept.regValue_of_gpr regs r

/-- The stack pointer from the RSP table, when the table pins it. -/
theorem rsp_at {h s : _} (parts : Sub.Kept.Parts h s) (active : Control.selected s) {pc v : Nat}
    (atPC : s.RIP.toNat = pc) (tbl : Sub.Pid1Stack.rspRange pc = some (v, v)) :
    (s.regValue .rsp).toNat = v := by
  have ok := (parts.frames.2.1.visible _ (Control.activeContext active.1 active.2)).1
  have b := ok v v (by rw [capture_rip, atPC]; exact tbl)
  rw [capture_get] at b
  omega

theorem reached_at {h s} (m : Control.MachineControl h s)
    (sel : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    ReleasePC.reached s.RIP.toNat = true := by
  obtain ⟨loc, located, _⟩ := (m.gateAt sel lo hi).location
  cases ok : ReleasePC.reached s.RIP.toNat with
  | true => rfl
  | false => simp [Control.locate, ok, guard, bind, Option.bind, failure] at located

theorem pc_eq {s : KernelState} {n : Nat} (pc : s.RIP.toNat = n) (small : n < 2 ^ 64 := by decide) :
    s.RIP = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [pc]; simp [Nat.mod_eq_of_lt small])


/-! ## Flags -/

/-! ## Memory -/

/-- An effect row's step, with its RAM as the ordered writes of its effect. -/
theorem effect_ext {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) :
    (row.effect (LinuxUserProofs.attemptState s i.bits)).Holds s u ∧
      u.external = (applyWrites s (row.effect (LinuxUserProofs.attemptState s i.bits)).writes).external := by
  obtain ⟨holds, ext⟩ := row.step m active atPC run
  refine ⟨holds, ext.trans ?_⟩
  rw [applyWrites_byteStores]
  unfold pid1Stores
  rw [atPC, row.placed]
  simp only [row.emits]

/-- An effect row that writes no memory keeps RAM. -/
theorem effect_same {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es)
    (nomem : ∀ st, (row.effect st).writes.flatMap writeBytes = []) : u.external = s.external := by
  have ext := (effect_ext row m active atPC run).2
  rw [applyWrites_byteStores, nomem] at ext
  exact ext

section
open LinuxUserProofs LinuxUserProofs.Bridge X86.Machine

/-- The bytes outside a store keep their gate view (as `Receive.gateByte_outside_writes`). -/
theorem gateByte_outside_writes {h : List Edge} {s u : KernelState} (m : Control.MachineControl h s)
    (active : Control.selected s) {ws : List Write}
    (extEq : u.external = (applyWrites s ws).external)
    {a : Nat} (away : ∀ x ∈ ws.flatMap writeBytes, x.1 ≠ a) :
    Control.gateByte u a = Control.gateByte s a :=
  Receive.gateByte_applyByteStores_outside m active (extEq.trans (applyWrites_byteStores s ws)) away

/-- One memory store keeps every byte outside it. -/
theorem gateByte_outside_single_mem {h s u} (m : Control.MachineControl h s)
    (active : Control.selected s) {n : Nat} {addr : BitVec 64} {val : BitVec n}
    (extEq : u.external = (applyWrites s [⟨(Operand.mem addr : Operand n), val⟩]).external)
    (fit : addr.toNat + n / 8 < 2 ^ 64)
    {a : Nat} (out : a < addr.toNat ∨ addr.toNat + n / 8 ≤ a) :
    Control.gateByte u a = Control.gateByte s a := by
  apply gateByte_outside_writes m active extEq
  intro x hx
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, writeBytes,
    List.mem_map, List.mem_range] at hx
  rcases hx with ⟨j, hj, rfl⟩
  dsimp only
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem selected_byte {s : KernelState} {a : BitVec 64} {v : UInt8}
    (active : Control.selected s) (read : Control.gateByte s a.toNat = some v) :
    memByte s.external a = v := by
  unfold Control.gateByte at read
  cases task : s.external.task? pid1 with
  | none => simp [task] at read
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [task, vm] at read
    | some sp =>
      have chosen : LinuxUserProofs.Memory.space s.external = sp := by
        simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, active.1, task, vm]
      cases user : AddressSpace.isUserAddress a.toNat with
      | false => simp [task, user] at read
      | true =>
        have bound : a.toNat < 2 ^ 47 - BackingStore.pageSize := of_decide_eq_true user
        rw [memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega), chosen]
        simp only [task, bind, Option.bind, vm, user, ↓reduceIte] at read
        unfold AddressSpace.readByte? at read
        unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location
        cases res : sp.resolve a.toNat with
        | none => simp [res] at read
        | some loc =>
          rcases loc with ⟨_, _, _⟩
          simp only [Option.map_some]
          simp [res] at read
          exact read.2

private theorem byte_presence (s u : KernelState)
    (keep : u.external = {s.external with backing := u.external.backing}) (a : Nat) :
    (Control.gateByte u a).isSome = (Control.gateByte s a).isSome := by
  unfold Control.gateByte
  rw [keep]
  cases task : s.external.task? pid1 with
  | none => simp [KernelData.task?] at task ⊢; simp [task]
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [KernelData.task?, KernelData.space?] at task vm ⊢; simp [task, vm]
    | some sp =>
      simp only [KernelData.task?] at task ⊢
      simp only [KernelData.space?] at vm ⊢
      simp only [task, vm, bind, Option.bind]
      split
      · unfold AddressSpace.readByte?
        cases r : sp.resolve a with
        | none => rfl
        | some cell =>
          rcases cell with ⟨mapping, _, _⟩
          by_cases ok : mapping.permissions.allows .read = true <;> simp [ok]
      · rfl

end

/-- A byte of a word just loaded from the gate BSS, after a step that changed only the backing. -/
theorem gateByte_load {h s u} (m : Control.MachineControl h s) (active : Control.selected s)
    (selU : Control.selected u) (keep : u.external = {s.external with backing := u.external.backing})
    {A : BitVec 64} {n : Nat} {v : BitVec n} (load : memLoad u.external A n = v) (j : Nat)
    (hj : j < n / 8) (lo : 0x408000 ≤ A.toNat + j) (hi : A.toNat + j < 0x554728) :
    Control.gateByte u (A.toNat + j) = some (storedByte v j) := by
  obtain ⟨ref, _, _⟩ := m.user active
  have avail := m.images.gateBssReadable (Option.get_mem ref.present) lo hi
  rw [← byte_presence s u keep] at avail
  obtain ⟨b, byte⟩ := Option.isSome_iff_exists.mp avail
  have index : (A + BitVec.ofNat 64 j).toNat = A.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have actual := selected_byte (a := A + BitVec.ofNat 64 j) selU (index.symm ▸ byte)
  rw [← storedByte_memLoad u.external A j hj, load] at actual
  exact byte.trans (congrArg some actual.symm)

/-- A byte read from PID 1's memory is its gate byte. -/
theorem memByte_of_gateByte {s : KernelState} (active : Control.selected s) {a : BitVec 64} {v : UInt8}
    (read : Control.gateByte s a.toNat = some v) : memByte s.external a = v :=
  selected_byte active read

/-! ## Calls and returns -/

/-- A direct CALL keeps every gate byte outside its return slot. -/
theorem call_keeps {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (len : gateCallLength s.RIP.toNat = some 5) (run : Engine.step P s (.run i) = .next u es)
    {V : Nat} (rsp : (s.regValue .rsp).toNat = V) (big : 8 ≤ V) (a : Nat) (away : a < V - 8 ∨ V ≤ a) :
    Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨row, _, ip, _⟩ := gateCallSite_of_length len
  obtain ⟨_, ext⟩ := row.effect m active ip run
  apply gateByte_outside_writes m active ext
  intro x hx
  simp only [callEffect, pushEffect, writeBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  have sp : (pushAddr (LinuxUserProofs.attemptState s i.bits)).toNat = V - 8 := by
    change (s.regValue .rsp - 8).toNat = V - 8
    rw [BitVec.toNat_sub, rsp, show (8 : BitVec 64).toNat = 8 from rfl]
    have : V < 2 ^ 64 := rsp ▸ (s.regValue .rsp).isLt
    omega
  dsimp only
  rw [BitVec.toNat_add, sp, BitVec.toNat_ofNat]
  have : V < 2 ^ 64 := rsp ▸ (s.regValue .rsp).isLt
  rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A RET whose top frame was pushed by the 5-byte CALL at `c` returns to `c + 5` and pops it. -/
theorem ret_to {h s w i u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (active : Control.selected s) {pc : BitVec 64} (atPC : s.RIP = pc)
    (spec : StepSpec pc (.ord .retPop .ret)) (step : Engine.step P s (.run i) = .next u es)
    {c : Nat} {rest : List Nat} (cs : callers h = c :: rest) (len : gateCallLength c = some 5)
    (small : c + 5 < 2 ^ 64) :
    Control.selected u ∧ u.RIP.toNat = c + 5 ∧ callers (h ++ [⟨s, .run i, u, es⟩]) = rest := by
  obtain ⟨row, ⟨_, k⟩, ret⟩ := spec inv active atPC step
  obtain ⟨f, tail, head, sp⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
    ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) parts.stack.toSS inv active
    ret.1.1 ret.1.2.1 ret.1.2.2
  have mem : f ∈ callStack h := head ▸ List.mem_cons_self
  have dest : u.RIP = f.continuation := ret.2.trans ((parts.liveFrames f mem).stackTop_eq active sp)
  have top : callers h = f.edge.before.RIP.toNat :: tail.map (fun g => g.edge.before.RIP.toNat) := by
    unfold callers; rw [head]; rfl
  rw [cs] at top
  obtain ⟨hc, hrest⟩ := List.cons.inj top
  obtain ⟨_, _, _, _, _, size⟩ := callStack_origin mem
  rw [← hc, len] at size
  have flen : f.length = 5 := (Option.some.inj size).symm
  refine ⟨selected_of_runRow active row, ?_, ?_⟩
  · rw [dest]
    unfold CallFrame.continuation
    rw [flen]
    change (f.edge.before.RIP + 5).toNat = c + 5
    rw [BitVec.toNat_add, hc, show (5 : BitVec 64).toNat = 5 from rfl]
    exact Nat.mod_eq_of_lt (by rw [← hc]; exact small)
  · rw [callers_pop k, cs]; rfl

/-- A direct 5-byte CALL at `pc` to `dest`. -/
theorem call_to {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) {pc dest : BitVec 64} (atPC : s.RIP = pc)
    (spec : StepSpec pc (.ord (.callPush 5) (.callDirect dest)))
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = dest ∧ stackPtr u = stackPtr s - 8 ∧
      callers (h ++ [⟨s, .run i, u, es⟩]) = pc.toNat :: callers h := by
  obtain ⟨row, ⟨sp, k⟩, ⟨rip, _⟩⟩ := spec inv active atPC step
  refine ⟨selected_of_runRow active row, rip, sp, ?_⟩
  rw [callers_push k, ← atPC]


/-! ## The step bundle -/

/-- A selected PID-1 instruction with the source facts the walk uses. -/
structure Run (h : List Edge) (s : KernelState) (w : Cursor) (i : StepInputs) (u : KernelState)
    (es : List Event) : Prop where
  inv : Invariant installed h s w
  parts : Sub.Kept.Parts h s
  active : Control.selected s
  step : Engine.step P s (.run i) = .next u es

theorem Run.m {h s w i u es} (R : Run h s w i u es) : Control.MachineControl h s :=
  R.inv.endpoint.refined.machine

theorem Run.moved {h s w i u es} (R : Run h s w i u es) (selU : Control.selected u) :
    Moved h s i u es :=
  W2.moved R.inv R.parts.machine R.active R.step selU

/-- The target edge. -/
abbrev edge (s : KernelState) (i : StepInputs) (u : KernelState) (es : List Event) : Edge :=
  ⟨s, .run i, u, es⟩

/-! ## Rows by call chain -/

theorem bootRow_connect {h : List Edge} {s mode ctx} {second : Bool}
    (cs : callers h = [if second then 0x400ac9 else 0x400aa7, 0x40000a])
    (row : connectRow second h s ctx) : bootRow h s mode ctx := by
  cases second <;> simp only [bootRow, cs] <;> simpa using row

theorem bootRow_heartbeat {h : List Edge} {s mode ctx}
    (cs : callers h = [0x400ab7, 0x40000a]) (row : heartbeatRow h s ctx) : bootRow h s mode ctx := by
  simp only [bootRow, cs]; exact row

theorem bootRow_main {h : List Edge} {s mode ctx}
    (cs : callers h = [0x40000a]) (row : mainRow h s ctx) : bootRow h s mode ctx := by
  simp only [bootRow, cs]; exact row

theorem bootRow_wrapper {h : List Edge} {s mode ctx} {a b : Nat}
    (cs : callers h = [a, b, 0x40000a]) (row : wrapperRow [a, b, 0x40000a] mode h s ctx) :
    bootRow h s mode ctx := by
  unfold bootRow
  rw [cs]
  split
  all_goals first | exact row | (rename_i heq; simp at heq; done) | (rename_i heq; simp at heq; omega)


/-- A short conditional jump at a census branch row: exact direction, registers and memory kept. -/
theorem jcc_step {h s w i u es} {pc tgt : BitVec 64} {fo : Option (BitVec 64)} (cc : BitVec 4)
    (d : BitVec 8) (R : Run h s w i u es) (atPC : s.RIP = pc)
    (spec : StepSpec pc (.ord .keep (.branch tgt fo)))
    (lo : 0x400000 ≤ pc.toNat := by decide) (hi : pc.toNat < 0x407000 := by decide)
    (check : (JumpForm.jcc8 cc d).check pc = true := by decide +kernel) :
    Control.selected u ∧ callers (h ++ [edge s i u es]) = callers h ∧ u.GPR = s.GPR ∧
      u.external = s.external ∧
      u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
        then (JumpForm.jcc8 cc d).target pc else BitVec.add pc 2 := by
  obtain ⟨row, ⟨_, k⟩, _⟩ := spec R.inv R.active atPC R.step
  obtain ⟨ext, regs, dest⟩ := jcc8 cc d R.inv R.active atPC lo hi check R.step
  exact ⟨selected_of_runRow R.active row, callers_keep k, regs, ext, dest⟩


/-- A single-store effect row: the stored word reads back, and RAM is that store. -/
theorem store_facts {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) {n : Nat} {A : BitVec 64} {v : BitVec n}
    (hw : (row.effect (LinuxUserProofs.attemptState s i.bits)).writes = [⟨(Operand.mem A : Operand n), v⟩]) :
    memLoad u.external A n = v ∧
      u.external = (applyWrites s [⟨(Operand.mem A : Operand n), v⟩]).external ∧
      u.external = {s.external with backing := u.external.backing} := by
  obtain ⟨holds, ext⟩ := effect_ext row m active atPC run
  have wr := holds.writes
  rw [hw] at wr ext
  refine ⟨wr, ext, ?_⟩
  obtain ⟨_, ext'⟩ := row.step m active atPC run
  rw [ext']


theorem gateByte_of_ext {s u : KernelState} (ext : u.external = s.external) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  unfold Control.gateByte; rw [ext]

end ProvableZdr.Gate.Proof.Boot.W2
