import ProvableZdr.Gate.Contracts.Receive.LoadFailureResults
import ProvableZdr.Gate.Proof.Files.LoadCreateDescriptor
import ProvableZdr.Gate.Proof.Machine.Cut.CursorUnique
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Chain
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspBounds
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Rsp
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Forward control-flow closure for the LOAD receive site

Proves the forward invariant `SoloLoadInv` behind `siteLoadEmission : SiteEmission MachineInv .load`
(assembled in `LoadControlSite`, the only part that reads `HistoryInduction`), closing the
`receiveLoad` and `createModelFile` obligations by stepping it from the LOAD site marker `0x400fb8`
through:
* `prologue`: `0x400fb8..0x400fce`, `0x400014..0x400020`, `0x4011a0..0x4011c0`
* `dispatch`: `0x401dc5..0x401dcc` (`body[0] == 4` check)
* `happyBlock` / `happyAfter` / `happyMemcpy` / `happyCrypto`: all 37 symbolic blocks (`hblk0..hblk36`),
  all 4 65-byte `memcpy` invocations, and all 14 crypto wrapper invocations (`sec1`, `ecdh`, `publicKey`,
  4× `labeledExtract`, 6× `labeledExpand`, `gcmOpen`)
* `sec1Fail` / `openFail` / `failBlock` / `failJump`: the 5 failure cleanup blocks (`fblkSec1`,
  `fblk2973`, `fblkOpen1`, `fblkOpen2`, `fblk28d3`) converging at `0x4057dd` (`rax = -1`)
* `epilogue` / `recordDone` / `wipe` / `mainAfter`: `0x4057dd..0x4057f5`, `0x400025..0x400046`,
  `0x400047..0x400082`, `0x400fd3..0x400fdc` preserving `rax = if isOk then 0 else -1` (via `r11`)
  and the monitor outcome on both branches
* `openCall` / `openPending` / `openPost`: `0x4003b0..0x4003c8`, `0x400fe1..0x400fed`
  (`create_reply_post_from_issue` + `create_reply_not_eintr`)
* `postStore` / `postJump` / `recordScrub`: `0x400ff3..0x401000`, `0x40108a..0x401146` exiting only
  at site markers `{0x40114b, 0x400b5d}`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.EngineProjection LinuxUser.Syscalls LinuxUser.Syscalls.Files
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge
open ProvableZdr.Gate.Contracts.Wire

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-! ### Local register, memory, `SameProcessView`, and stack helpers -/

private theorem gateByte_of_sameView {s u : KernelState} (v : SameProcessView s u) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  unfold Control.gateByte
  simp only [KernelData.task?, KernelData.space?, v.tasks, v.spaces, v.backing]

private theorem bytesAt_of_sameView {s u : KernelState} (v : SameProcessView s u) {addr : Nat} {bs : ByteArray}
    (h : bytesAt s addr bs) : bytesAt u addr bs := by
  unfold bytesAt Spec.Gate.memory at h ⊢
  simp only [KernelData.task?, KernelData.space?, v.tasks, v.spaces, v.backing]
  exact h

private theorem bytesAt_of_ext {s u : KernelState} (ext : u.external = s.external) {addr : Nat} {bs : ByteArray}
    (h : bytesAt s addr bs) : bytesAt u addr bs := by
  unfold bytesAt Spec.Gate.memory at h ⊢
  rw [ext]; exact h

private theorem bytesAt_of_gateByte_all {h1 h2 s u} {taskS : Task}
    (mS : Control.MachineControl h1 s) (foundS : s.external.task? pid1 = some taskS)
    (mU : Control.MachineControl h2 u) (activeU : Control.selected u)
    {addr : Nat} {bs : ByteArray} (old : bytesAt s addr bs)
    (kept : ∀ i < bs.size, Control.gateByte u (addr + i) = Control.gateByte s (addr + i)) :
    bytesAt u addr bs := by
  obtain ⟨_, _, _, spS, _, vmS, _⟩ := mS.images.source
  have spEqS : s.external.space? taskS.space = some spS := by
    rw [mS.images.taskSpace taskS foundS]; exact vmS
  obtain ⟨refU, _, sidU⟩ := mU.user activeU
  obtain ⟨_, _, _, spU, _, vmU, _⟩ := mU.images.source
  have spEqU : u.external.space? refU.task.space = some spU := by rw [sidU]; exact vmU
  apply bytesAt_of_observed_bytes (Option.get_mem refU.present) spEqU
  intro idx
  rw [kept idx.val idx.isLt]
  exact observed_bytes_of_bytesAt foundS spEqS old idx

private theorem bytesAt_applyByteStores_away {h s u i} {xs : List (Nat × UInt8)}
    (mS : Control.MachineControl h s) (actS : Control.selected s)
    (mU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    {addr : Nat} {bs : ByteArray} (old : bytesAt s addr bs)
    (away : ∀ p ∈ xs, p.1 < addr ∨ addr + bs.size ≤ p.1) :
    bytesAt u addr bs := by
  obtain ⟨ref, _, _⟩ := mS.user actS
  refine bytesAt_of_gateByte_all mS (Option.get_mem ref.present) mU actU old (fun k hk => ?_)
  exact gateByte_applyByteStores_outside mS actS ext (fun x hx => by have := away x hx; omega)

private theorem writeBytes_mem_range' {n : Nat} {addr : BitVec 64} {v : BitVec n}
    (noWrap : addr.toNat + n / 8 < 2 ^ 64) :
    ∀ p ∈ writeBytes ⟨(Operand.mem addr : Operand n), v⟩, addr.toNat ≤ p.1 ∧ p.1 < addr.toNat + n / 8 := by
  intro p hp
  simp only [writeBytes, List.mem_map, List.mem_range] at hp
  obtain ⟨idx, hidx, rfl⟩ := hp
  have hadd : (addr + BitVec.ofNat 64 idx).toNat = addr.toNat + idx := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  dsimp only; rw [hadd]; omega

private theorem memLoad_of_gateBytes' {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {a : BitVec 64} {n : Nat} {word : BitVec n}
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + n / 8 ≤ 0x554728) (div8 : n % 8 = 0)
    (bytes : ∀ i < n / 8, Control.gateByte s (a.toNat + i) = some (storedByte word i)) :
    memLoad s.external a n = word := by
  apply memLoad_eq_of_memByte div8
  intro i hi'
  have actual := weights_bss_word_byte m active a (memLoad s.external a n) rfl i hi' (by omega) (by omega)
  have eq := Option.some.inj (actual.symm.trans (bytes i hi'))
  rw [← storedByte_memLoad s.external a i hi', eq]

private theorem kp_nil {eff : X86Proofs.Effect} {s u : KernelState} (holds : eff.Holds s u)
    (hw : eff.writes = []) :
    ∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r =>
  holds.agrees.agree (.reg r) (by
    intro hm
    simp only [Effect.components, hw, List.map_nil, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false, false_or] at hm
    cases hfl : eff.flags <;> simp only [hfl, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with hm | hm <;> cases hm) rfl

private theorem kp_reg {eff : X86Proofs.Effect} {s u : KernelState} (holds : eff.Holds s u)
    {n : Nat} (d : BitVec 5) {v : BitVec n}
    (hw : eff.writes = [⟨(Operand.reg d : Operand n), v⟩]) :
    ∀ r : BitVec 5, r ≠ d → u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r hr =>
  holds.agrees.agree (.reg r) (by
    intro hm
    simp only [Effect.components, hw, List.map_cons, List.map_nil, Write.component, Operand.component,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
    cases hfl : eff.flags <;> simp only [hfl, List.mem_cons, List.not_mem_nil, or_false] at hm
    · rcases hm with hm | hm
      · exact hr (Component.reg.inj hm)
      · cases hm
    · rcases hm with (hm | hm) | hm
      · exact hr (Component.reg.inj hm)
      · cases hm
      · cases hm) rfl

private theorem kp_reg_reg {eff : X86Proofs.Effect} {s u : KernelState} (holds : eff.Holds s u)
    {n1 n2 : Nat} (d1 d2 : BitVec 5) {v1 : BitVec n1} {v2 : BitVec n2}
    (hw : eff.writes = [⟨(Operand.reg d1 : Operand n1), v1⟩, ⟨(Operand.reg d2 : Operand n2), v2⟩]) :
    ∀ r : BitVec 5, r ≠ d1 → r ≠ d2 → u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r h1 h2 =>
  holds.agrees.agree (.reg r) (by
    intro hm
    simp only [Effect.components, hw, List.map_cons, List.map_nil, Write.component, Operand.component,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
    cases hfl : eff.flags <;> simp only [hfl, List.mem_cons, List.not_mem_nil, or_false] at hm
    · rcases hm with (hm | hm) | hm
      · exact h1 (Component.reg.inj hm)
      · exact h2 (Component.reg.inj hm)
      · cases hm
    · rcases hm with ((hm | hm) | hm) | hm
      · exact h1 (Component.reg.inj hm)
      · exact h2 (Component.reg.inj hm)
      · cases hm
      · cases hm) rfl

private theorem kp_reg_mem {eff : X86Proofs.Effect} {s u : KernelState} (holds : eff.Holds s u)
    {n1 n2 : Nat} (d : BitVec 5) {v1 : BitVec n1} {a : BitVec 64} {v2 : BitVec n2}
    (hw : eff.writes = [⟨(Operand.reg d : Operand n1), v1⟩, ⟨(Operand.mem a : Operand n2), v2⟩]) :
    ∀ r : BitVec 5, r ≠ d → u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r hr =>
  holds.agrees.agree (.reg r) (by
    intro hm
    simp only [Effect.components, hw, List.map_cons, List.map_nil, Write.component, Operand.component,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
    cases hfl : eff.flags <;> simp only [hfl, List.mem_cons, List.not_mem_nil, or_false] at hm
    · rcases hm with (hm | hm) | hm
      · exact hr (Component.reg.inj hm)
      · cases hm
      · cases hm
    · rcases hm with ((hm | hm) | hm) | hm
      · exact hr (Component.reg.inj hm)
      · cases hm
      · cases hm
      · cases hm) rfl

private theorem noMem_row_step (row : GateEffectSite)
    (noMem : ∀ st, (row.effect st).writes.flatMap writeBytes = [])
    (hrip : ∀ st, (row.effect st).rip = row.pc + BitVec.ofNat 64 row.bytes.length)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = row.pc) (step : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.external = s.external ∧
    u.RIP = row.pc + BitVec.ofNat 64 row.bytes.length ∧
    (row.effect (attemptState s i.bits)).Holds s u := by
  have esNil : es = [] := (gate_row_silent row m active atPC step).1
  obtain ⟨holds, ext⟩ := row.step m active atPC step
  have hstores : pid1Stores s i = [] := by
    simp only [pid1Stores, atPC, row.placed, row.emits]; exact noMem _
  have extEq : u.external = s.external := by rw [ext, hstores]; rfl
  exact ⟨esNil, ⟨by rw [extEq]; exact active.1, by rw [extEq]; exact active.2⟩, extEq,
    holds.rip.trans (hrip _), holds⟩

private theorem mem_row_step (row : GateEffectSite)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = row.pc) (step : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧
    (row.effect (attemptState s i.bits)).Holds s u ∧
    u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} ∧
    pid1Stores s i = ((row.effect (attemptState s i.bits)).writes).flatMap writeBytes := by
  have esNil : es = [] := (gate_row_silent row m active atPC step).1
  obtain ⟨holds, ext⟩ := row.step m active atPC step
  have hstores : pid1Stores s i = ((row.effect (attemptState s i.bits)).writes).flatMap writeBytes := by
    simp only [pid1Stores, atPC, row.placed, row.emits]
  exact ⟨esNil, ⟨by rw [ext]; exact active.1, by rw [ext]; exact active.2⟩, holds, ext, hstores⟩

private theorem keep_stk {h s i u es} (keeps : gateKeepsFrames s.RIP.toNat = true) :
    callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
  rw [callStack_snoc, stackChange_of_keepPC (e := ⟨s, .run i, u, es⟩) keeps]; rfl

/-! ### `SameProcessView` transport for `SymMem`, `SymRegs`, `SymState`, `SymBlock.At`, `Memcpy.Row.Matches` -/

private theorem sameView_rip {s u : KernelState} (v : SameProcessView s u) : u.RIP = s.RIP :=
  (congrArg (·.RIP) v.cpu).trans rfl

private theorem sameView_rflags {s u : KernelState} (v : SameProcessView s u) : u.RFLAGS = s.RFLAGS :=
  (congrArg (·.RFLAGS) v.cpu).trans rfl

private theorem sameView_gpr {s u : KernelState} (v : SameProcessView s u) : u.GPR = s.GPR :=
  (congrArg (·.GPR) v.cpu).trans rfl

private theorem sameView_reg {s u : KernelState} (v : SameProcessView s u) (r : X86.Syntax.Reg) :
    u.regValue r = s.regValue r :=
  (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl

private theorem SymMem.Holds.of_sameView {env s u} {m : SymMem} (v : SameProcessView s u)
    (h : m.Holds env s) : m.Holds env u :=
  fun p hp => (h p hp).of_gateByte_eq (gateByte_of_sameView v p.1)

private theorem SymRegs.Holds.of_sameView {env s u} {rs : SymRegs} (v : SameProcessView s u)
    (h : rs.Holds env s) : rs.Holds env u := by
  intro r
  have hg : u.GPR = s.GPR := sameView_gpr v
  simpa only [hg] using h r

private theorem SymState.Holds.of_sameView {env s u} {st : SymState} (v : SameProcessView s u)
    (h : st.Holds env s) : st.Holds env u := by
  have hfl : u.RFLAGS = s.RFLAGS := sameView_rflags v
  exact ⟨h.1.of_sameView v, h.2.1.of_sameView v, fun b hb => by rw [hfl]; exact h.2.2 b hb⟩

private theorem SymBlock.At.of_sameView {blk : SymBlock} {env s u idx} (v : SameProcessView s u)
    (h : blk.At env s idx) : blk.At env u idx := by
  obtain ⟨pc, st, hlt, hpre, atPC, hst⟩ := h
  exact ⟨pc, st, hlt, hpre, (sameView_rip v).trans atPC, hst.of_sameView v⟩

private theorem memcpy_matches_of_sameView {r : Memcpy.Row} {s u : KernelState}
    (v : SameProcessView s u) (h : r.Matches s) : r.Matches u := by
  have hrip : u.RIP = s.RIP := sameView_rip v
  have hgpr : u.GPR = s.GPR := sameView_gpr v
  have hfl : u.RFLAGS = s.RFLAGS := sameView_rflags v
  refine ⟨hrip.trans h.1, ?_, fun hc => ?_⟩
  · have hregs : MemcpyRegs.read u = MemcpyRegs.read s := by
      unfold MemcpyRegs.read
      simp only [X86.State.regValue, hgpr]
    exact hregs.trans h.2.1
  · have hcf : memcpyCarry u = memcpyCarry s := by unfold memcpyCarry; rw [hfl]
    exact hcf.trans (h.2.2 hc)

/-! ### Non-run interleaving preservation for `Solo pid1` and pending creating `open` -/

private theorem solo_nonrun_preserves_load {h : List Edge} {s u : KernelState} {d : Decision} {es : List Event}
    (mi : MachineInv s) (solo : Solo pid1 s) (nonrun : ∀ i, d ≠ .run i)
    (step : Engine.step P s d = .next u es) :
    ∃ _ : SameProcessView s u,
      es = [] ∧ (Edge.mk s d u es).call = none ∧
      (monAt installed (h ++ [⟨s, d, u, es⟩])).session = (monAt installed h).session ∧
      callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
  have hstk : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, stackChange_of_nonrun nonrun]; rfl
  obtain ⟨task, found, user⟩ := solo.user
  cases d with
  | run i => exact (nonrun i rfl).elim
  | reply answers =>
    rw [VM.engine_reply_user answers solo.current found user] at step; cases step
  | resume tid answers =>
    have clear : ∀ v, s.external.task? tid = some v → ∀ entry wait, v.phase ≠ .blocked entry wait := by
      intro v hv entry wait
      obtain rfl := solo.only _ _ hv
      obtain rfl := Option.some.inj (hv.symm.trans found)
      rw [user]; exact fun h => by cases h
    rw [VM.engine_resume_notBlocked tid answers clear] at step; cases step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [VM.engine_reap_noExternalZombie pid solo.zombies] at step; cases step
  | trigger id answers =>
    rcases VM.engine_trigger_every Machine.Profile.platform s id answers with
      rej | ⟨_, _, _, _, lookup, kind, _, _, _⟩
    · rw [rej] at step; cases step
    · exact (mi.timers id _ _ lookup kind).elim
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst eq
      rw [VM.engine_schedule_current solo.current found (.inl user)] at step
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
      exact ⟨SameProcessView.refl s, rfl, rfl,
        loadMonAt_snoc_silent (h := h) (e := ⟨s, .schedule pid1, s, []⟩) rfl rfl rfl, hstk⟩
    · have missing : s.external.task? tid = none := by
        cases htk : s.external.task? tid with
        | none => rfl
        | some v => exact (eq (solo.only tid v htk)).elim
      rw [VM.engine_schedule_absent missing] at step; cases step
  | network sid ev =>
    have spv : SameProcessView s u := by
      rcases solo.interleaving (fun _ _ => False) (fun i heq => by cases heq) step with v | f
      · exact v
      · exact f.elim
    have view := congrArg EngineSocketView.machine (network_view step)
    change withoutNetworkObjects u = withoutNetworkObjects s at view
    have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests :=
      (congrArg (fun x : KernelState => x.external.drivers.nsmRequests) view).trans rfl
    have hesNil : es = [] := network_no_events mi.sockets step
    exact ⟨spv, hesNil, rfl,
      loadMonAt_snoc_silent (h := h) (e := ⟨s, .network sid ev, u, es⟩) rfl (by rw [hesNil]; rfl) hnsm, hstk⟩

private theorem pending_nonreply_preserves_load {h : List Edge} {s u : KernelState} {d : Decision} {es : List Event}
    {task : Task} {entry : SyscallEntry}
    (mi : MachineInv s)
    (curS : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry)
    (setupS : VM.SyscallSetup s) (procReady : VM.ProcessorReady s)
    (noChild : ProcessDomain s.external none)
    (nonreply : ∀ answers, d ≠ .reply answers)
    (step : Engine.step P s d = .next u es) :
    u.external.current = some pid1 ∧ u.external.task? pid1 = some task ∧
    VM.SyscallSetup u ∧ VM.ProcessorReady u ∧ ProcessDomain u.external none ∧
    es = [] ∧ (Edge.mk s d u es).call = none ∧
    (monAt installed (h ++ [⟨s, d, u, es⟩])).session = (monAt installed h).session ∧
    callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
  have notRun : ∀ i, d ≠ .run i := by
    intro i eq; subst eq
    have hnot : s.external.userExecution? pid1 = none := by
      cases hu : s.external.userExecution? pid1 with
      | none => rfl
      | some ue =>
        have h1 := TaskAt.lookup ue.toTaskAt
        rw [found] at h1; cases Option.some.inj h1
        have h2 := ue.user; rw [phaseS] at h2; cases h2
    simp [Engine.step, curS, hnot] at step
  have stkEq : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
  cases d with
  | reply answers => exact (nonreply answers rfl).elim
  | run i => exact (notRun i rfl).elim
  | resume tid answers =>
    have clear : ∀ v, s.external.task? tid = some v → ∀ e' w', v.phase ≠ .blocked e' w' := by
      intro v hv e' w'
      obtain rfl := noChild.onlyTask tid v hv
      obtain rfl := Option.some.inj (hv.symm.trans found)
      rw [phaseS]; exact fun h => by cases h
    rw [VM.engine_resume_notBlocked tid answers clear] at step; cases step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [VM.engine_reap_noExternalZombie pid (noChild.noExternalZombie mi.pid1.pid1Process)] at step
    cases step
  | trigger id answers =>
    rcases VM.engine_trigger_every Machine.Profile.platform s id answers with
      rej | ⟨_, _, _, _, lookup, kind, _, _, _⟩
    · rw [rej] at step; cases step
    · exact (mi.timers id _ _ lookup kind).elim
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst eq
      rw [VM.engine_schedule_current curS found (.inr ⟨entry, phaseS⟩)] at step
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
      have mon := loadMonAt_snoc_silent (h := h) (e := ⟨s, .schedule pid1, s, []⟩) rfl rfl rfl
      exact ⟨curS, found, setupS, procReady, noChild, rfl, rfl, mon, stkEq⟩
    · have missing : s.external.task? tid = none := by
        cases htk : s.external.task? tid with
        | none => rfl
        | some v => exact (eq (noChild.onlyTask tid v htk)).elim
      rw [VM.engine_schedule_absent missing] at step; cases step
  | network sid ev =>
    have view := congrArg EngineSocketView.machine (network_view step)
    change withoutNetworkObjects u = withoutNetworkObjects s at view
    have kept {α} (f : KernelState → α) : f (withoutNetworkObjects u) = f (withoutNetworkObjects s) :=
      congrArg f view
    have hcur : u.external.current = s.external.current := kept (·.external.current)
    have htasks : u.external.tasks = s.external.tasks := kept (·.external.tasks)
    have hprocs : u.external.processes = s.external.processes := kept (·.external.processes)
    have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := kept (·.external.drivers.nsmRequests)
    obtain ⟨sock, hsock, henab⟩ := network_enabled_of_step step
    obtain ⟨huEq, _⟩ := network_step hsock henab step
    have hesNil : es = [] := network_no_events mi.sockets step
    have hdomU : ProcessDomain u.external none :=
      ⟨fun tid h => noChild.task tid (htasks ▸ h),
       fun pid h => noChild.group pid (hprocs ▸ h)⟩
    have hsetupU : VM.SyscallSetup u := by rw [huEq]; exact ⟨setupS.lstar, setupS.sce⟩
    have hprocU : VM.ProcessorReady u := by
      rw [huEq]
      exact ⟨procReady.efer, procReady.cr4, procReady.debug, procReady.aet,
        procReady.event, procReady.active, procReady.msr,
        @DecoderFeatures.of_sameControls (Platform.Profile.bindings 0) KernelData s _
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ procReady.features,
        procReady.cr0Value, procReady.cr4Value, procReady.supported⟩
    have mon := loadMonAt_snoc_silent (h := h) (e := ⟨s, .network sid ev, u, es⟩) rfl (by rw [hesNil]; rfl) hnsm
    exact ⟨hcur.trans curS, by rw [KernelData.task?, htasks]; exact found,
      hsetupU, hprocU, hdomU, hesNil, rfl, mon, stkEq⟩

private theorem pending_reply_call_facts {s u : KernelState} {answers es}
    {task : Task} {entry : SyscallEntry}
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧
      c.tid = pid1 ∧ c.nr = (Engine.syscallNumber entry.context).toNat ∧
      c.args = Engine.syscallArguments entry.context := by
  obtain ⟨caller, hpend, _, entryEq⟩ := pendingSyscall?_of cur found phaseS
  cases hc : (Edge.mk s (.reply answers) u es).call with
  | none => simp [Edge.call, cur, hpend] at hc
  | some c =>
    have hEq := Option.some.inj (by simpa [Edge.call, cur, hpend] using hc)
    subst hEq
    exact ⟨_, rfl, rfl, by simp [entryEq], by simp [entryEq]⟩

private theorem outstanding_snoc_nr2 {h : List Edge} {e : Edge} {c : Call}
    (noChild : outstandingChild h = none) (call : e.call = some c) (nr : c.nr = 2) :
    outstandingChild (h ++ [e]) = none := by
  rw [outstandingChild_snoc, noChild]
  simp [childAfter, call, nr]

/-! ### Indirect dispatcher jump (`0x4011c0`, `rax = 3 → 0x401dc5`) and register-preserving `ret` -/

private noncomputable def loadPhaseJumpRow : GateEffectSite :=
  GateEffectSite.ofModels 0x4011c0 [0xff, 0x24, 0xc5, 0x78, 0x70, 0x40, 0x00]
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 1, 11, Img.Fn.f_4011a0.b1 Img.place_f_4011a0⟩
    (fun t p => StepEffectAt.of_models (fun _ =>
      jmp_m64_effect_step_data 0x4011c0 (.abs (some 0) 3 0x407078)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ =>
      jmp_m64_effect_exact_data 0x4011c0 (.abs (some 0) 3 0x407078)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x11c0 7 <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g, 1)
    (by intro s; rfl)

private theorem load_indirect_step {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (atPC : s.RIP = 0x4011c0)
    (ax : s.regValue .rax = 3)
    (step : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.RIP = 0x401dc5 ∧ u.external = s.external ∧
    (∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r]) := by
  have esNil : es = [] := (gate_row_silent loadPhaseJumpRow inv.endpoint.refined.machine active atPC step).1
  obtain ⟨holds, ext⟩ := loadPhaseJumpRow.step inv.endpoint.refined.machine active atPC step
  have hwNil : (loadPhaseJumpRow.effect (attemptState s i.bits)).writes = [] := rfl
  have atRowPC : s.RIP = loadPhaseJumpRow.pc := atPC
  have hstores : pid1Stores s i = [] := by
    simp only [pid1Stores, atRowPC, loadPhaseJumpRow.placed, loadPhaseJumpRow.emits, hwNil]; rfl
  have extEq : u.external = s.external := by rw [ext, hstores]; rfl
  have selU : Control.selected u := ⟨by rw [extEq]; exact active.1, by rw [extEq]; exact active.2⟩
  have dest := (dispatcher_jump_row inv active atPC ⟨3, by decide⟩ ax step).1
  have hkp : ∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r] :=
    kp_nil (eff := loadPhaseJumpRow.effect (attemptState s i.bits)) holds hwNil
  exact ⟨esNil, selU, BitVec.toNat_inj.mp (dest.trans (by decide +kernel)), extEq, hkp⟩

/-- Executing `ret` at any of LOAD's four `ret` PCs (`0x4057f5`, `0x400082`, `0x400046`, `0x4003c8`)
pops the top call-stack frame to its saved continuation, keeping all non-`rsp` GPRs and `external`. -/
private theorem load_ret_step {h s} (liveFrames : LiveFrames h s)
    (retAligned : Control.selected s → Census.Prov.RetAlignedAt h s)
    {retPC : BitVec 64} (which : retPC ∈ ([0x4057f5, 0x400082, 0x400046, 0x4003c8] : List (BitVec 64)))
    {w i u es f tail} (inv : Invariant installed h s w) (active : Control.selected s)
    (atPC : s.RIP = retPC) (stk : callStack h = f :: tail)
    (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.RIP = f.continuation ∧ u.external = s.external ∧
    (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
    callStack (h ++ [⟨s, .run i, u, es⟩]) = tail := by
  have m := inv.endpoint.refined.machine
  have hlo : 0x400000 ≤ s.RIP.toNat := by
    rw [atPC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl <;> decide
  have hhi : s.RIP.toNat < 0x407000 := by
    rw [atPC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl <;> decide
  have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
    rw [atPC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl <;> decide +kernel
  have hsingle : s.RIP.toNat ∉ ReleasePC.repeatString := by
    rw [atPC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨f', tail', head', top'⟩ := retAligned active hlo hhi opC3
  obtain ⟨rfl, rfl⟩ := List.cons.inj (stk.symm.trans head')
  have saved := liveFrames f (stk ▸ List.mem_cons_self)
  have gate := m.gateAt active hlo hhi
  have site : s.RIP ∈ retGuardRows.map RetGuardRow.pc := by
    rw [atPC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨r, _, hpc⟩ := List.mem_map.mp site
  have pre := r.pre gate hpc.symm i
  obtain ⟨task, live, _⟩ := m.user active
  have text : ∀ x ∈ codeRange s.RIP [0xc3], x ∈ Img.code := by
    rw [atPC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl
    · apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x57f5 1 <;> decide +kernel
    · apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x82 1 <;> decide +kernel
    · apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x46 1 <;> decide +kernel
    · apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x3c8 1 <;> decide +kernel
  have fetch := m.fetch active text
  obtain ⟨code, low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready hsingle i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
    (refusal_of_codeAt s [0xc3] (by decide) code low)
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have ord : Ordinary pid1 s i v := ordinary_of_accepted_effect task live (gate.ready hsingle i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    fetch pre (refusal_of_codeAt s [0xc3] (by decide) code low) step
  have extEq : v.external = s.external := by
    simpa [retEffect, applyWrites, Write.apply, Operand.write] using back
  have hretPC : gatePopsFrame s.RIP.toNat = true := by
    rw [atPC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl <;> decide +kernel
  have ripCont : v.RIP = f.continuation := by
    have hr : v.RIP = memLoad s.external (s.regValue .rsp) 64 := holds.rip
    exact hr.trans (saved.stackTop_eq active top')
  refine ⟨rfl, ⟨by rw [extEq]; exact active.1, by rw [extEq]; exact active.2⟩, ripCont, extEq,
    fun q hq => holds.agrees.agree (.reg q) (by
      simp only [retEffect, Effect.components, List.map, Write.component, Operand.component,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · exact hq (Component.reg.inj h)
      · cases h) rfl,
    by rw [callStack_snoc, stackChange_of_retPC active ord hretPC, stk]; rfl⟩

/-! ### Creating-open syscall issue (full) and self-contained reply kernel (no `Pid1PhaseSteps`) -/

private theorem create_open_syscall_code' :
    ∀ x ∈ codeRange 0x4003c6 [0x0f, 0x05], x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x3c6 2 <;> decide +kernel

private theorem create_open_syscall_issue_full {h s u i es}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4003c6) (step : Engine.step P s (.run i) = .next u es) :
    ∃ (task : Task) (entry : SyscallEntry),
      es = [] ∧
      u.external = s.external.setTask pid1 task ∧
      u.external.current = some pid1 ∧
      u.external.task? pid1 = some task ∧
      task.phase = .syscall entry ∧
      VM.SyscallSetup u ∧ VM.ProcessorReady u ∧
      (∃ (issueBefore : KernelState) (jIn : StepInputs),
        ReadyToStepAt 0 true issueBefore ∧ issueBefore.RIP = 0x4003c6 ∧
        entry = Syscall.entryOf (attemptState issueBefore jIn.bits)) ∧
      entry.returnPoint.rip = 0x4003c8 ∧
      Engine.syscallNumber entry.context = Engine.syscallNumber (Machine.ThreadContext.capture s) ∧
      Engine.syscallArguments entry.context = Engine.syscallArguments (Machine.ThreadContext.capture s) := by
  obtain ⟨caller, _, _⟩ := m.user active
  have phUser : caller.task.phase = .user := by
    have user := caller.user; change caller.task.phase.isUser = true at user
    cases hp : caller.task.phase <;> simp [hp, Task.Phase.isUser] at user ⊢
  have setup := m.syscall active
  have ready := (m.gateAt active (by rw [atPC]; decide) (by rw [atPC]; decide)).ready (by rw [atPC]; decide)
  have code := (m.code active).mono create_open_syscall_code'
  rw [← atPC] at code
  obtain ⟨bytes, low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have run := Syscall.engineStep_syscall s pid1 caller.task i caller.selected
    (Option.some_get caller.present).symm phUser caller.spacePresent (ready i) setup.lstar setup.sce bytes low
  obtain ⟨huEq, hesNil⟩ := Step.Result.next.inj (step.symm.trans run)
  subst hesNil
  let entry := Syscall.entryOf (attemptState s i.bits)
  let saved := {caller.task with phase := Task.Phase.syscall entry}
  have gpr (n : Fin 16) (hrcx : n.val ≠ 1) (hr11 : n.val ≠ 11) :
      (Syscall.afterSyscall (attemptState s i.bits)).GPR[n.val] = s.GPR[n.val] := by
    rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
  have hpS : VM.ProcessorReady s :=
    VM.ReadyToStepAt.processor (ready {tsc := 0, pageFaultPresent := true})
  have procR : VM.ProcessorReady u := by
    rw [huEq]
    exact ⟨hpS.efer, hpS.cr4, hpS.debug, hpS.aet, hpS.event, hpS.active, hpS.msr,
      @DecoderFeatures.of_sameControls (Platform.Profile.bindings 0) KernelData s _
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hpS.features,
      hpS.cr0Value, hpS.cr4Value, hpS.supported⟩
  have setupU : VM.SyscallSetup u := by rw [huEq]; exact ⟨setup.lstar, setup.sce⟩
  have hfound : (s.external.setTask pid1 saved).task? pid1 = some saved := by simp [task?_setTask]
  have hcur : (s.external.setTask pid1 saved).current = some pid1 := caller.selected
  have hret : entry.returnPoint.rip = 0x4003c8 := by
    rw [show entry = Syscall.entryOf (attemptState s i.bits) from rfl, Syscall.entryOf_returnPoint]
    change s.RIP + 2 = 0x4003c8; rw [atPC]; decide
  refine ⟨saved, entry, rfl, by rw [huEq]; rfl, huEq ▸ hcur, huEq ▸ hfound, rfl, setupU, procR,
    ⟨s, i, ready {tsc := 0, pageFaultPresent := true}, atPC, rfl⟩, hret, ?_, ?_⟩
  · change (((Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))).get .rax).setWidth 32).setWidth 64 = _
    rw [Syscall.afterSyscall_rax]; rfl
  · change LinuxUser.Syscalls.RawArguments.mk _ _ _ _ _ _ = LinuxUser.Syscalls.RawArguments.mk _ _ _ _ _ _
    congr 1
    all_goals first
      | exact gpr 7 (by decide) (by decide)
      | exact gpr 6 (by decide) (by decide)
      | exact gpr 2 (by decide) (by decide)
      | exact gpr 10 (by decide) (by decide)
      | exact gpr 8 (by decide) (by decide)
      | exact gpr 9 (by decide) (by decide)

private theorem create_completed_ready_at {s r : KernelState} (src : ReadyToStepAt 0 true s)
    (cpu : VM.ProcessorReady r) (value : BitVec 64) (k : KernelData) :
    ReadyToStepAt 0 true (VM.returned r (Syscall.entryOf s) value k) := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := true)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel 0 true
  let ctx := (Syscall.entryOf s).complete value
  have flags : ctx.RFLAGS = BitVec.and s.RFLAGS (~~~(0x10000 : BitVec 64)) := by
    change (Syscall.entryOf s).returnPoint.rflags &&& _ = _
    rw [Syscall.entryOf_returnPoint]; rfl
  have valid : Machine.Profile.validSegments ctx = true := by
    have seg : Machine.Profile.validSegments (Machine.ThreadContext.capture s) = true := src.model.valid
    simp only [Machine.Profile.validSegments, Bool.and_eq_true, and_assoc] at seg ⊢
    obtain ⟨_, _, data, bases, _⟩ := seg
    rw [show ctx.CS = Machine.userCodeSegment from rfl, show ctx.SS = Machine.userStackSegment from rfl]
    exact ⟨by decide, by decide, data, bases, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  have tf : Prelude.RFLAGS.TrapFlagClear ctx.RFLAGS := by
    constructor; rw [flags, Syscall.tf_and_not_rf]; exact src.ready.tf.tf
  have rf : Prelude.RFLAGS.ResumeFlagClear ctx.RFLAGS := by
    constructor; rw [flags]; exact Syscall.rf_clear _
  have ac : ctx.RFLAGS.AC = 0 := by
    rw [flags, Syscall.ac_and_not_rf]; exact src.model.ac
  exact ⟨⟨flatCode64_of_validSegments _ valid, cpu.efer, cpu.cr4, cpu.debug, cpu.aet⟩,
    ⟨cpu.event, cpu.active, src.ready.sti, src.ready.movss, src.ready.singleStep, src.ready.taskSwitch,
      src.ready.breakpoint, src.ready.busLock, tf, rf, rfl, cpu.msr⟩,
    @DecoderFeatures.of_sameControls (Platform.Profile.bindings 0) KernelData r _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ cpu.features,
    ⟨valid, cpu.efer.lma, cpu.efer.lme, ac, cpu.cr0Value, cpu.cr4Value, rfl, cpu.debug.value, cpu.supported⟩⟩

private theorem create_reply_inputs {h : List Edge} {e : Edge} {c : Call}
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (actor : e.actor = some pid1)
    (exits : ∀ ev ∈ e.events, ∀ pid st, ev ≠ .exit pid st)
    (nsm : installed.nsm.observe e = ([], [])) :
    rxAt installed (h ++ [e]) = rxAt installed h := by
  simp [rxAt, received, List.filterMap_append, List.flatMap_append, call, pid, nr, actor, nsm,
    bind, Option.bind, guard, failure, Alternative.failure]
  intro ev mem
  cases ev with
  | exit pid st => exact (exits _ mem pid st rfl).elim
  | _ => rfl

private theorem create_reply_sockets {h : List Edge} {e : Edge} {c : Call}
    (call : e.call = some c) (nr : c.nr = 2)
    (out : e.events.filterMap installed.vsock.output = []) :
    socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
  unfold socketHistory
  rw [List.foldl_append]
  change (List.foldl _ (socketHistory installed (history h)) [e]) = _
  simp only [List.foldl_cons, List.foldl_nil, call, nr, out]
  rfl

/-- Discharges `GatePost .load h s w (.reply answers)` directly from the creating-open
issue witness, without needing `Pid1PhaseSteps`. -/
private theorem create_reply_post_from_issue
    (machineStep : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    (edgeFacts : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s → MachineInv u →
      Engine.step P s d = .next u es → EdgeFacts installed ⟨s,d,u,es⟩)
    {h s w u es answers c task entry kw keys}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : gateSite h s (.reply answers) = .load)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 2)
    (path : c.args.arg1 = 0x4070ef) (flags : c.args.arg2 = 0x800c1) (mode : c.args.arg3 = 0o444)
    (curS : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry)
    (setupS : VM.SyscallSetup s) (procReady : VM.ProcessorReady s)
    (fromIssue : ∃ (issueBefore : KernelState) (jIn : StepInputs),
      ReadyToStepAt 0 true issueBefore ∧ issueBefore.RIP = 0x4003c6 ∧
      entry = Syscall.entryOf (attemptState issueBefore jIn.bits))
    (phase : (monAt installed h).session.phase = .creating kw keys) :
    GatePost .load h s w (.reply answers) := by
  let e : Edge := ⟨s, .reply answers, u, es⟩
  have mi' : MachineInv u := machineStep inv mi step
  obtain ⟨caller, pending, _, _⟩ := pendingSyscall?_of curS found phaseS
  obtain ⟨r, dispatch, _⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call pid
  have cNr : Engine.syscallNumber caller.entry.context = BitVec.ofNat 64 c.nr := by
    simp [Edge.call, curS, pending] at call; subst c; simp
  have cArgs : Engine.syscallArguments caller.entry.context = c.args := by
    simp [Edge.call, curS, pending] at call; subst c; rfl
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨_, _, _, sp, _, vm, _⟩ := layout.source
  have activeS : s.external.currentTask? = some task := by simp [KernelData.currentTask?, curS, found]
  rw [nr] at dispatch
  obtain ⟨v, retOut, rEvents, rNsm, rCur, rTasks, rProcs, rSockets, rSpaces, rBack, rPages⟩ :=
    create_open_dispatch_facts layout inv.endpoint.noKvm activeS (layout.taskSpace task found) vm
      path flags mode dispatch
  have ranCaller : Syscalls.execute s.external (Engine.syscallNumber caller.entry.context)
      (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) = .ok r := by
    rw [cNr, nr, cArgs]; exact dispatch
  have quiet : ∀ a, r.kernel.task? pid1 = some a → a.signalPending = false ∧ a.rseqNotify = false := by
    intro a look
    have was : s.external.task? pid1 = some a := by simpa only [KernelData.task?, rTasks] using look
    exact ⟨inv.endpoint.pid1Quiet.not_pending was, (pid1_rseq_none mi was).2⟩
  obtain ⟨cPend, uResumed, esEq⟩ :=
    returning_reply_state pending (inv.endpoint.pid1Process.seccomp caller) ranCaller retOut quiet step
  have cTaskEq : cPend.task = task := by
    have cp : r.kernel.task? pid1 = some cPend.task := Option.get_mem cPend.present
    have p1 : s.external.task? pid1 = some cPend.task := by simpa only [KernelData.task?, rTasks] using cp
    exact Option.some.inj (p1.symm.trans found)
  have cEntryEq : cPend.entry = entry :=
    Task.Phase.syscall.inj ((Cleanup.phase_of_pending cPend).symm.trans (cTaskEq ▸ phaseS))
  have atRet : u = VM.returned s entry v u.external := by
    rw [uResumed]; change VM.returned s cPend.entry v _ = _; rw [cEntryEq]; rfl
  obtain ⟨issueBefore, jIn, startReady, atIssue, entEq⟩ := fromIssue
  have atPC : entry.returnPoint.rip = 0x4003c8 := by
    rw [entEq, Syscall.entryOf_returnPoint]
    change issueBefore.RIP + 2 = 0x4003c8; rw [atIssue]; decide
  have uRIP : u.RIP = 0x4003c8 := by
    rw [atRet]; change (entry.complete v).RIP = 0x4003c8; simpa [SyscallEntry.complete] using atPC
  have uExt : u.external = r.kernel.setTask pid1 {task with phase := .user} := by
    rw [uResumed]; simp [Engine.resumeSyscall, cTaskEq]
  have uTask : u.external.task? pid1 = some {task with phase := .user} := by simp [uExt, task?_setTask]
  have uSel : Control.selected u :=
    ⟨by rw [uExt]; exact rCur.trans curS, by simp [uTask, Task.Phase.isUser]⟩
  have uSetup : VM.SyscallSetup u :=
    atRet ▸ (show VM.SyscallSetup (VM.returned s entry v u.external) from ⟨setupS.lstar, setupS.sce⟩)
  have uReady : ReadyToStepAt 0 true u := by
    rw [atRet, entEq]
    exact create_completed_ready_at (startReady.attemptState jIn.bits) procReady v u.external
  have uRax : u.regValue .rax = v := by
    rw [atRet]; change (entry.context.set .rax v).get .rax = v
    simp [Machine.ThreadContext.set, Machine.ThreadContext.get]
  have cRes : c.result = some v.toInt := by
    unfold Edge.call at call
    simp only [curS, pending, uTask, bind, Option.bind, pure] at call
    cases Option.some.inj call
    exact congrArg (fun x : BitVec 64 => some x.toInt) uRax
  have esNil : es = [] := esEq.trans rEvents
  have outNil : es.filterMap installed.vsock.output = [] := by rw [esNil]; rfl
  have noExit : ∀ ev ∈ es, ∀ p st, ev ≠ .exit p st := by rw [esNil]; intro _ h; cases h
  have uNsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [uExt]; exact rNsm
  have uSpaces : u.external.spaces = s.external.spaces := by rw [uExt]; exact rSpaces
  have uBack : u.external.backing = s.external.backing := by rw [uExt]; exact rBack
  have uProcs : u.external.processes = s.external.processes := by rw [uExt]; exact rProcs
  have uGateByte (a : Nat) : Control.gateByte u a = Control.gateByte s a := by
    simp only [Control.gateByte, uTask, found, KernelData.space?, uSpaces, uBack, bind, Option.bind]
  have lit : memory s pid1 0x4070ef 3 = some ("/m".toUTF8.push 0) :=
    create_open_literal layout (Option.isSome_iff_exists.mpr ⟨task, found⟩) call pid nr path flags
  have nsmObs : installed.nsm.observe e = ([], []) := nsm_silent uNsm
  have idle := creating_idle phase
  have short := inv.endpoint.memory.sendPending.creating phase
  obtain ⟨sess, valid, attemptsEq, active', trunc, _⟩ :=
    create_reply_fields (m := installed) (h := h) phase idle short outNil nsmObs call pid nr flags cRes
  have good : createGood e c = true := by simp [createGood, e, path, flags, mode, lit]
  have uNonUser : ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP = 0x4003c8 := by
    intro ctx hctx
    have cap := Control.activeContext uSel.1 uSel.2
    cases Option.some.inj (cap.symm.trans hctx); exact uRIP
  have cuts : CutArrival h s (.reply answers) u es w := by
    intro oldCuts
    refine ⟨?_, ?_, ?_, ?_, ?_, CreateOpenCut.away (by rw [uRIP]; decide), ?_, ?_⟩
    · rintro ⟨_, _, pcRec⟩; rw [uRIP] at pcRec
      exact ((by decide : (0x4003c8 : BitVec 64) ≠ BitVec.ofNat 64 ReleasePC.readFrame) pcRec).elim
    · intro _ mem; rw [uRIP] at mem
      exact ((by decide : (0x4003c8 : BitVec 64).toNat ∉
        [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES]) mem).elim
    · intro _ mem; rw [uRIP] at mem
      exact ((by decide : (0x4003c8 : BitVec 64).toNat ∉ ReleasePC.frameWrites) mem).elim
    · intro _ atP; rw [uRIP] at atP
      exact ((by decide : (0x4003c8 : BitVec 64).toNat ≠ ReleasePC.pause) atP).elim
    · rintro (⟨ctx, hctx, mem⟩ | ⟨t', ent', tFound, hPend, _⟩)
      · have rip := uNonUser ctx hctx; rw [rip] at mem
        exact ((by decide : (0x4003c8 : BitVec 64).toNat ∉ 0x4000a7 :: ReleasePC.pauseLoop) mem).elim
      · cases Option.some.inj (uTask.symm.trans tFound); simp [Task.Phase.syscallEntry?] at hPend
    · intro _
      change (monitor installed (history (h ++ [e]))).session.pending.size < 8
      rw [sess]; split <;> exact short
    · intro a lo hi; rw [uGateByte a]; exact oldCuts.lowPagesClear a lo hi
  have siteS : siteAt h s = .load := by
    have act : actor s (.reply answers) = some pid1 := (Files.actor_of_call call).trans (congrArg some pid)
    simpa [gateSite, act] using site
  have enterU : enterSite u = none := by
    simp [enterSite, uSel.1, uSel.2, uRIP, ReleasePC.failHeaders]
  have siteU : siteAt (h ++ [e]) u = .load := by
    have fold : (h ++ [e]).foldl (fun st x => (enterSite x.before).getD st) .boot = siteAt h s := by
      simp [List.foldl_append, siteAt, e]
    simp only [siteAt, enterU, fold, Option.getD_none]; exact siteS
  have wireRef : WireRefinement installed (h ++ [e]) u w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro header _ mem; rw [uRIP] at mem
      cases header
      · exact ((by decide : (0x4003c8 : BitVec 64).toNat ∉ [ReleasePC.bodyLoop, ReleasePC.bodyRead]) mem).elim
      · exact ((by decide : (0x4003c8 : BitVec 64).toNat ∉ [ReleasePC.headerLoop, ReleasePC.headerRead]) mem).elim
    · intro _ _ _ _ _ atRF; rw [siteU] at atRF; cases atRF
    · intro _ mem; rw [uRIP] at mem
      exact ((by decide : (0x4003c8 : BitVec 64).toNat ∉ ReleasePC.frameWrites) mem).elim
    · intro _ _ _ _ _ wr; rw [siteU] at wr; simp [Site.writes] at wr
    · intro _ atRF; rw [siteU] at atRF; cases atRF
    · intro _ wr; rw [siteU] at wr; simp [Site.writes] at wr
    · intro _ atRF; rw [siteU] at atRF; cases atRF
    · intro _ wr; rw [siteU] at wr; simp [Site.writes] at wr
    · intro _ lo _; rw [uRIP] at lo
      exact ((by decide : ¬ (ReleasePC.recordScrub ≤ (0x4003c8 : BitVec 64).toNat)) lo).elim
    · intro _ mem; rw [siteU] at mem
      exact ((by decide : Site.load ∉ [.attest, .document, .readFrame, .fail]) mem).elim
  have oldRef := inv.endpoint.refined
  have attemptsRef : AttemptRefinement installed (history (h ++ [e])) := by
    apply Successor.attempts_quiet_syscall (e := e) oldRef.attempts rfl attemptsEq
    · intro c' hc' _; obtain rfl := Option.some.inj (call.symm.trans hc'); omega
    · intro c' hc' _; obtain rfl := Option.some.inj (call.symm.trans hc'); omega
    · exact Successor.sinkRead_none_of_nr (fun c' hc' _ => by
        obtain rfl := Option.some.inj (call.symm.trans hc'); omega)
    · intro tid gt
      have ne : pid1 ≠ tid := by intro eq; rw [← eq] at gt; exact Nat.lt_irrefl 1 gt
      simp [executed, e, curS, ne]
    · intro tid gt
      have ne : pid1 ≠ tid := by intro eq; rw [← eq] at gt; exact Nat.lt_irrefl 1 gt
      simp [childSelected, e, curS, ne]
    · exact esNil
    · intro tid gt
      have ne : pid1 ≠ tid := by intro eq; rw [← eq] at gt; exact Nat.lt_irrefl 1 gt
      change u.external.task? tid = s.external.task? tid
      rw [uExt, task?_setTask, ite_eq_right_iff.mpr (fun h => (ne h).elim)]; simp only [KernelData.task?, rTasks]
    · intro tid _
      change u.external.process? tid.toProcessId = s.external.process? tid.toProcessId
      simp only [KernelData.process?, uProcs]
  have imagesU : Control.ImageLayout (h ++ [e]) u := by
    obtain ⟨arg, cfg, choice, space0, boot, atVM, bound, map⟩ := layout.source
    refine ⟨?_, arg, cfg, choice, space0, ?_, ?_, uBack ▸ bound, ?_⟩
    · intro t' lookup
      obtain rfl := Option.some.inj (uTask.symm.trans lookup)
      exact layout.taskSpace task found
    · cases h <;> exact boot
    · simpa only [KernelData.space?, uSpaces] using atVM
    · simpa only [uBack] using map
  have privU : Control.PrivateWrites u.external := by
    have oldPriv := oldRef.machine.privateWrites
    refine ⟨fun sp0 present => oldPriv.anonymous sp0 (by simpa only [KernelData.space?, uSpaces] using present),
      fun sp0 present a m bp lookup write back member => ?_⟩
    have bpR : bp ∈ r.kernel.fileSystem.pages := by simpa only [uExt, KernelData.setTask] using member
    exact oldPriv.disjoint sp0 (by simpa only [KernelData.space?, uSpaces] using present)
      a m bp lookup write back (rPages bp bpR)
  have machRef : Control.MachineControl (h ++ [e]) u :=
    wrapper_ret_machine inv mi' uSel (.inl uRIP) uSetup uReady imagesU uSpaces
      (uBack ▸ Nat.le_refl _) uGateByte privU
  have killRef : KillCut installed (h ++ [e]) u :=
    Successor.kill_away uSel (by rw [uRIP]; decide) (by rw [uRIP]; decide)
  have lifeRef : ChildLifetime (h ++ [e]) u := by
    apply oldRef.lifetime.advance (e := e)
    · simp [childAfter, e, call, pid, nr]
    · intro tid mem
      change tid ∈ u.external.tasks at mem
      rw [uExt, KernelData.setTask, Std.TreeMap.mem_insert] at mem
      rcases mem with same | kept
      · cases Std.LawfulEqCmp.eq_of_compare same
        apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
        change (s.external.task? pid1).isSome = true; rw [found]; rfl
      · simpa only [rTasks] using kept
    · intro p mem; change p ∈ u.external.processes at mem; simpa only [uProcs] using mem
    · intro _ _ _ _; rw [uRIP]; exact .inl ⟨by decide, by decide⟩
  have noSeen : ¬ OverflowSeen h := fun seen => by
    have terminal := (inv.endpoint.overflow seen).1; rw [phase] at terminal; exact terminal
  have noSeen' : ¬ OverflowSeen (h ++ [e]) := by
    rintro ⟨z, mem, late⟩
    rcases List.mem_append.mp mem with past | last
    · exact noSeen ⟨z, past, late⟩
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨other, _, atCall, _, num, _⟩ := late
      obtain rfl := Option.some.inj (call.symm.trans atCall); omega
  have facts : SessionStepFacts h w e := by
    refine ⟨edgeFacts inv mi mi' step, ?_, fun seen => (noSeen' seen).elim,
      fun seen => (noSeen seen).elim, ⟨fun _ => wireRef, attemptsRef, machRef, killRef, lifeRef⟩⟩
    simpa [List.filter_append, call, nr, e] using inv.endpoint.channels.count
  have effect := SessionStepEffect inv mi (fun i m st => machineStep i m st) step outNil nsmObs
    (create_reply_inputs call pid nr ((Files.actor_of_call call).trans (congrArg some pid)) noExit nsmObs)
    (create_reply_sockets call nr outNil) attemptsEq active' trunc
    (by rw [valid, good, inv.endpoint.monitor]; rfl)
    (by intro _; change (monitor installed (history (h ++ [e]))).session.pending.size < 8; rw [sess]; split <;> exact short)
    cuts facts (fun plan => .noSent plan (.of_nonwrite call (by omega)))
  have frames : framesAt installed (h ++ [e]) = framesAt installed h := by
    simp [framesAt, sessionFrames, vsockOut, List.flatMap_append, e, outNil]
  unfold GatePost; rw [step]
  exact ⟨w, effect, .inl (by simp only [planned, e, frames]), fun bad => (bad (by rw [nsmObs])).elim⟩

/-! ### `recordScrub` (`0x40108a..0x401146`) exit table & site-marker absurd lemma -/

private theorem load_enterSite_some_at_stop {u : KernelState} (sel : Control.selected u)
    (atStop : u.RIP = 0x40114b ∨ u.RIP = 0x400b5d) (notStop : enterSite u = none) : False := by
  have hcur : (u.external.current != some pid1) = false := by simp [sel.1]
  have husr : (!(u.external.task? pid1).any fun t => t.phase.isUser) = false := by simp [sel.2]
  rcases atStop with h | h
  · have hnat : u.RIP.toNat = 0x40114b := by rw [h]; rfl
    simp [enterSite, hcur, husr, hnat, ReleasePC.failHeaders] at notStop
  · have hnat : u.RIP.toNat = 0x400b5d := by rw [h]; rfl
    simp [enterSite, hcur, husr, hnat, ReleasePC.failHeaders] at notStop

private def recordScrubPCs : List (BitVec 64) :=
  [0x40108a, 0x401091, 0x401094, 0x401098,
   0x40109c, 0x4010a0, 0x4010a4, 0x4010a8, 0x4010ac, 0x4010b0, 0x4010b4, 0x4010b8,
   0x4010bc, 0x4010c0, 0x4010c4, 0x4010c8, 0x4010cc, 0x4010d0, 0x4010d4, 0x4010d8,
   0x4010dc, 0x4010e0, 0x4010e6, 0x4010e8, 0x4010ed, 0x4010ef, 0x4010f2, 0x4010f9,
   0x4010fd, 0x4010ff, 0x401102, 0x401105, 0x401108, 0x40110a, 0x40110e, 0x401110,
   0x401117, 0x40111a, 0x40111e, 0x401122, 0x401126, 0x40112a, 0x40112e, 0x401132,
   0x401136, 0x40113a, 0x40113d, 0x40113f, 0x401146]

private theorem recordScrub_covered :
    (recordScrubPCs.map BitVec.toNat).all (fun n =>
      (WeightsRowsA.straightList.map (·.1.toNat)).contains n ||
      (weightsJumps.map (·.1.toNat)).contains n) = true := by decide +kernel

private theorem recordScrub_straight :
    WeightsRowsA.straightList.all (fun p =>
      !(recordScrubPCs.map BitVec.toNat).contains p.1.toNat ||
      (recordScrubPCs.map BitVec.toNat).contains p.2.toNat) = true := by decide +kernel

private theorem recordScrub_jumps :
    weightsJumps.all (fun p =>
      !(recordScrubPCs.map BitVec.toNat).contains p.1.toNat ||
      (((recordScrubPCs.map BitVec.toNat).contains (p.2.target p.1).toNat || decide ((p.2.target p.1).toNat = 0x400b5d)) &&
        (!p.2.conditional ||
          ((recordScrubPCs.map BitVec.toNat).contains (BitVec.add p.1 (BitVec.ofNat 64 p.2.length)).toNat ||
            decide ((BitVec.add p.1 (BitVec.ofNat 64 p.2.length)).toNat = 0x400b5d))))) = true := by
  decide +kernel

private theorem recordScrub_keeps0 : ((recordScrubPCs.take 25).map BitVec.toNat).all gateKeepsFrames = true := by
  decide +kernel
private theorem recordScrub_keeps1 : ((recordScrubPCs.drop 25).map BitVec.toNat).all gateKeepsFrames = true := by
  decide +kernel

private theorem mem_of_nat_contains' {l : List (BitVec 64)} {x : BitVec 64}
    (h : (l.map BitVec.toNat).contains x.toNat = true) : x ∈ l := by
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp (List.mem_of_elem_eq_true h)
  exact (BitVec.toNat_inj.mp eq) ▸ hy

private theorem recordScrub_run_step {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (mem : s.RIP ∈ recordScrubPCs)
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none) :
    Control.selected u ∧ u.RIP ∈ recordScrubPCs ∧ callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
  have keeps : gateKeepsFrames s.RIP.toNat = true := by
    have hsplit : s.RIP ∈ recordScrubPCs.take 25 ++ recordScrubPCs.drop 25 := by simpa using mem
    rcases List.mem_append.mp hsplit with h1 | h2
    · exact List.all_eq_true.mp recordScrub_keeps0 _ (List.mem_map_of_mem h1)
    · exact List.all_eq_true.mp recordScrub_keeps1 _ (List.mem_map_of_mem h2)
  have stkU := keep_stk (h := h) (s := s) (i := i) (u := u) (es := es) keeps
  have inR : (recordScrubPCs.map BitVec.toNat).contains s.RIP.toNat = true :=
    List.contains_iff_mem.mpr (List.mem_map_of_mem (f := BitVec.toNat) mem)
  have cov := List.all_eq_true.mp recordScrub_covered s.RIP.toNat (List.mem_map_of_mem (f := BitVec.toNat) mem)
  simp only [Bool.or_eq_true] at cov
  rcases cov with inSt | inJm
  · obtain ⟨⟨a, b⟩, hmem, eqA⟩ := List.mem_map.mp (List.mem_of_elem_eq_true inSt)
    have eqPC : s.RIP = a := (BitVec.toNat_inj.mp eqA).symm
    have chk := List.all_eq_true.mp recordScrub_straight (a, b) hmem
    rw [← eqPC] at chk; simp only [inR, Bool.not_true, Bool.false_or] at chk
    obtain ⟨selU, ripU⟩ := WeightsRowsA.straight_step hmem m active eqPC step
    exact ⟨selU, ripU ▸ mem_of_nat_contains' chk, stkU⟩
  · obtain ⟨⟨a, f⟩, hmem, eqA⟩ := List.mem_map.mp (List.mem_of_elem_eq_true inJm)
    have eqPC : s.RIP = a := (BitVec.toNat_inj.mp eqA).symm
    have chk := List.all_eq_true.mp recordScrub_jumps (a, f) hmem
    rw [← eqPC] at chk
    simp only [inR, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at chk
    obtain ⟨_, selU, _, _, dest⟩ := weights_jump_step hmem m active eqPC step
    rw [← eqPC] at dest
    rcases dest with eqT | ⟨hc, eqF⟩
    · rcases chk.1 with inReg | atStop
      · exact ⟨selU, eqT ▸ mem_of_nat_contains' inReg, stkU⟩
      · exact (load_enterSite_some_at_stop selU (.inr (eqT.trans (BitVec.toNat_inj.mp atStop))) notStop).elim
    · have hf := chk.2
      simp only [hc, Bool.not_true, Bool.false_eq_true, false_or] at hf
      rcases hf with inReg | atStop
      · exact ⟨selU, eqF ▸ mem_of_nat_contains' inReg, stkU⟩
      · exact (load_enterSite_some_at_stop selU (.inr (eqF.trans (BitVec.toNat_inj.mp atStop))) notStop).elim

/-! ### `BufId`-absence checker for updating `LoadEnv` after crypto calls -/

private def symByteNoBuf (id : BufId) : SymByte → Bool
  | .buf b _ => b != id
  | _ => true

private def symRegNoBuf (id : BufId) : SymReg → Bool
  | .bytes8 b0 b1 b2 b3 b4 b5 b6 b7 =>
    symByteNoBuf id b0 && symByteNoBuf id b1 && symByteNoBuf id b2 && symByteNoBuf id b3 &&
    symByteNoBuf id b4 && symByteNoBuf id b5 && symByteNoBuf id b6 && symByteNoBuf id b7
  | _ => true

private def symMemNoBuf (id : BufId) (m : SymMem) : Bool :=
  m.all (fun p => symByteNoBuf id p.2)

private def symRegsNoBuf (id : BufId) (rs : SymRegs) : Bool :=
  (List.range 16).all (fun k => symRegNoBuf id (rs.get k))

private theorem SymByte.ByteHolds.of_env_eq {env env' : LoadEnv} {id : BufId} {sb : SymByte} {v : UInt8}
    (hno : symByteNoBuf id sb = true) (heq : ∀ id', id' ≠ id → env'.buf id' = env.buf id')
    (h : sb.ByteHolds env v) : sb.ByteHolds env' v := by
  cases sb with
  | unk => trivial
  | lit b => exact h
  | buf b off =>
    have hne : b ≠ id := bne_iff_ne.mp hno
    change (env'.buf b).data[off]? = some v
    rw [heq b hne]; exact h

private theorem SymByte.MemHolds.of_env_eq {env env' : LoadEnv} {id : BufId} {sb : SymByte} {s : KernelState} {a : Nat}
    (hno : symByteNoBuf id sb = true) (heq : ∀ id', id' ≠ id → env'.buf id' = env.buf id')
    (h : sb.MemHolds env s a) : sb.MemHolds env' s a := by
  cases sb with
  | unk => trivial
  | lit b => exact h
  | buf b off =>
    have hne : b ≠ id := bne_iff_ne.mp hno
    obtain ⟨v, hidx, hgb⟩ := h
    exact ⟨v, by rw [heq b hne]; exact hidx, hgb⟩

private theorem SymMem.Holds.of_env_eq {env env' : LoadEnv} {id : BufId} {m : SymMem} {s : KernelState}
    (hno : symMemNoBuf id m = true) (heq : ∀ id', id' ≠ id → env'.buf id' = env.buf id')
    (h : m.Holds env s) : m.Holds env' s :=
  fun p hp => (h p hp).of_env_eq (List.all_eq_true.mp hno p hp) heq

private theorem SymRegs.Holds.of_env_eq {env env' : LoadEnv} {id : BufId} {rs : SymRegs} {s : KernelState}
    (hno : symRegsNoBuf id rs = true) (heq : ∀ id', id' ≠ id → env'.buf id' = env.buf id')
    (h : rs.Holds env s) : rs.Holds env' s := by
  intro r
  have hnr := List.all_eq_true.mp hno r.val (List.mem_range.mpr r.isLt)
  have hr := h r
  cases hg : rs.get r.val with
  | unk => trivial
  | const64 v => rw [hg] at hr; exact hr
  | bytes8 b0 b1 b2 b3 b4 b5 b6 b7 =>
    rw [hg] at hnr hr
    simp only [symRegNoBuf, Bool.and_eq_true] at hnr
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hnr
    exact ⟨hr.1.of_env_eq h0 heq, hr.2.1.of_env_eq h1 heq, hr.2.2.1.of_env_eq h2 heq,
      hr.2.2.2.1.of_env_eq h3 heq, hr.2.2.2.2.1.of_env_eq h4 heq, hr.2.2.2.2.2.1.of_env_eq h5 heq,
      hr.2.2.2.2.2.2.1.of_env_eq h6 heq, hr.2.2.2.2.2.2.2.of_env_eq h7 heq⟩

/-! ### Stage / block / memcpy / crypto / fail lookup tables (zero re-verification) -/

private def stageMemOf : Nat → SymMem
  | 0 => stageMem0   | 1 => stageMem1   | 2 => stageMem2   | 3 => stageMem3
  | 4 => stageMem4   | 5 => stageMem5   | 6 => stageMem6   | 7 => stageMem7
  | 8 => stageMem8   | 9 => stageMem9   | 10 => stageMem10 | 11 => stageMem11
  | 12 => stageMem12 | 13 => stageMem13 | 14 => stageMem14 | 15 => stageMem15
  | 16 => stageMem16 | 17 => stageMem17 | 18 => stageMem18 | 19 => stageMem19
  | 20 => stageMem20 | 21 => stageMem21 | 22 => stageMem22 | 23 => stageMem23
  | 24 => stageMem24 | 25 => stageMem25 | 26 => stageMem26 | 27 => stageMem27
  | 28 => stageMem28 | 29 => stageMem29 | 30 => stageMem30 | 31 => stageMem31
  | 32 => stageMem32 | 33 => stageMem33 | 34 => stageMem34 | 35 => stageMem35
  | 36 => stageMem36 | 37 => stageMem37 | 38 => stageMem38 | 39 => stageMem39
  | 40 => stageMem40 | 41 => stageMem41 | 42 => stageMem42 | 43 => stageMem43
  | 44 => stageMem44 | 45 => stageMem45 | 46 => stageMem46 | 47 => stageMem47
  | 48 => stageMem48 | 49 => stageMem49 | 50 => stageMem50 | 51 => stageMem51
  | 52 => stageMem52 | 53 => stageMem53 | 54 => stageMem54 | 55 => stageMem55
  | _ => []

private def stageRegsOf : Nat → SymRegs
  | 0 => stageRegs0   | 1 => stageRegs1   | 2 => stageRegs2   | 3 => stageRegs3
  | 4 => stageRegs4   | 5 => stageRegs5   | 6 => stageRegs6   | 7 => stageRegs7
  | 8 => stageRegs8   | 9 => stageRegs9   | 10 => stageRegs10 | 11 => stageRegs11
  | 12 => stageRegs12 | 13 => stageRegs13 | 14 => stageRegs14 | 15 => stageRegs15
  | 16 => stageRegs16 | 17 => stageRegs17 | 18 => stageRegs18 | 19 => stageRegs19
  | 20 => stageRegs20 | 21 => stageRegs21 | 22 => stageRegs22 | 23 => stageRegs23
  | 24 => stageRegs24 | 25 => stageRegs25 | 26 => stageRegs26 | 27 => stageRegs27
  | 28 => stageRegs28 | 29 => stageRegs29 | 30 => stageRegs30 | 31 => stageRegs31
  | 32 => stageRegs32 | 33 => stageRegs33 | 34 => stageRegs34 | 35 => stageRegs35
  | 36 => stageRegs36 | 37 => stageRegs37 | 38 => stageRegs38 | 39 => stageRegs39
  | 40 => stageRegs40 | 41 => stageRegs41 | 42 => stageRegs42 | 43 => stageRegs43
  | 44 => stageRegs44 | 45 => stageRegs45 | 46 => stageRegs46 | 47 => stageRegs47
  | 48 => stageRegs48 | 49 => stageRegs49 | 50 => stageRegs50 | 51 => stageRegs51
  | 52 => stageRegs52 | 53 => stageRegs53 | 54 => stageRegs54 | 55 => stageRegs55
  | _ => {}

private def happyBlk (k : Fin 37) : SymBlock :=
  match k.val with
  | 0 => hblk0   | 1 => hblk1   | 2 => hblk2   | 3 => hblk3
  | 4 => hblk4   | 5 => hblk5   | 6 => hblk6   | 7 => hblk7
  | 8 => hblk8   | 9 => hblk9   | 10 => hblk10 | 11 => hblk11
  | 12 => hblk12 | 13 => hblk13 | 14 => hblk14 | 15 => hblk15
  | 16 => hblk16 | 17 => hblk17 | 18 => hblk18 | 19 => hblk19
  | 20 => hblk20 | 21 => hblk21 | 22 => hblk22 | 23 => hblk23
  | 24 => hblk24 | 25 => hblk25 | 26 => hblk26 | 27 => hblk27
  | 28 => hblk28 | 29 => hblk29 | 30 => hblk30 | 31 => hblk31
  | 32 => hblk32 | 33 => hblk33 | 34 => hblk34 | 35 => hblk35
  | _ => hblk36

private def happyStageIn (k : Fin 37) : Nat :=
  match k.val with
  | 0 => 0   | 1 => 2   | 2 => 3   | 3 => 5
  | 4 => 6   | 5 => 8   | 6 => 9   | 7 => 10
  | 8 => 12  | 9 => 13  | 10 => 15 | 11 => 16
  | 12 => 18 | 13 => 20 | 14 => 22 | 15 => 24
  | 16 => 25 | 17 => 26 | 18 => 28 | 19 => 30
  | 20 => 32 | 21 => 34 | 22 => 35 | 23 => 37
  | 24 => 38 | 25 => 40 | 26 => 41 | 27 => 42
  | 28 => 43 | 29 => 45 | 30 => 46 | 31 => 48
  | 32 => 49 | 33 => 51 | 34 => 52 | 35 => 53
  | _ => 54

private def happyStageOut (k : Fin 37) : Nat := happyStageIn k + 1

private theorem happyBlk_check (k : Fin 37) : (happyBlk k).check = true := by
  rcases k with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact hblk0_check   | 1, _ => exact hblk1_check   | 2, _ => exact hblk2_check
  | 3, _ => exact hblk3_check   | 4, _ => exact hblk4_check   | 5, _ => exact hblk5_check
  | 6, _ => exact hblk6_check   | 7, _ => exact hblk7_check   | 8, _ => exact hblk8_check
  | 9, _ => exact hblk9_check   | 10, _ => exact hblk10_check | 11, _ => exact hblk11_check
  | 12, _ => exact hblk12_check | 13, _ => exact hblk13_check | 14, _ => exact hblk14_check
  | 15, _ => exact hblk15_check | 16, _ => exact hblk16_check | 17, _ => exact hblk17_check
  | 18, _ => exact hblk18_check | 19, _ => exact hblk19_check | 20, _ => exact hblk20_check
  | 21, _ => exact hblk21_check | 22, _ => exact hblk22_check | 23, _ => exact hblk23_check
  | 24, _ => exact hblk24_check | 25, _ => exact hblk25_check | 26, _ => exact hblk26_check
  | 27, _ => exact hblk27_check | 28, _ => exact hblk28_check | 29, _ => exact hblk29_check
  | 30, _ => exact hblk30_check | 31, _ => exact hblk31_check | 32, _ => exact hblk32_check
  | 33, _ => exact hblk33_check | 34, _ => exact hblk34_check | 35, _ => exact hblk35_check
  | 36, _ => exact hblk36_check
  | _ + 37, hn => exact absurd hn (by omega)

private theorem happyBlk_ne (k : Fin 37) : (happyBlk k).insns ≠ [] := by
  rcases k with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact hblk0_ne   | 1, _ => exact hblk1_ne   | 2, _ => exact hblk2_ne
  | 3, _ => exact hblk3_ne   | 4, _ => exact hblk4_ne   | 5, _ => exact hblk5_ne
  | 6, _ => exact hblk6_ne   | 7, _ => exact hblk7_ne   | 8, _ => exact hblk8_ne
  | 9, _ => exact hblk9_ne   | 10, _ => exact hblk10_ne | 11, _ => exact hblk11_ne
  | 12, _ => exact hblk12_ne | 13, _ => exact hblk13_ne | 14, _ => exact hblk14_ne
  | 15, _ => exact hblk15_ne | 16, _ => exact hblk16_ne | 17, _ => exact hblk17_ne
  | 18, _ => exact hblk18_ne | 19, _ => exact hblk19_ne | 20, _ => exact hblk20_ne
  | 21, _ => exact hblk21_ne | 22, _ => exact hblk22_ne | 23, _ => exact hblk23_ne
  | 24, _ => exact hblk24_ne | 25, _ => exact hblk25_ne | 26, _ => exact hblk26_ne
  | 27, _ => exact hblk27_ne | 28, _ => exact hblk28_ne | 29, _ => exact hblk29_ne
  | 30, _ => exact hblk30_ne | 31, _ => exact hblk31_ne | 32, _ => exact hblk32_ne
  | 33, _ => exact hblk33_ne | 34, _ => exact hblk34_ne | 35, _ => exact hblk35_ne
  | 36, _ => exact hblk36_ne
  | _ + 37, hn => exact absurd hn (by omega)

private theorem happyBlk_in_mem (k : Fin 37) :
    (happyBlk k).initSt.mem.subsumes (stageMemOf (happyStageIn k)) = true := by
  rcases k with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact hblk0_in_mem   | 1, _ => exact hblk1_in_mem   | 2, _ => exact hblk2_in_mem
  | 3, _ => exact hblk3_in_mem   | 4, _ => exact hblk4_in_mem   | 5, _ => exact hblk5_in_mem
  | 6, _ => exact hblk6_in_mem   | 7, _ => exact hblk7_in_mem   | 8, _ => exact hblk8_in_mem
  | 9, _ => exact hblk9_in_mem   | 10, _ => exact hblk10_in_mem | 11, _ => exact hblk11_in_mem
  | 12, _ => exact hblk12_in_mem | 13, _ => exact hblk13_in_mem | 14, _ => exact hblk14_in_mem
  | 15, _ => exact hblk15_in_mem | 16, _ => exact hblk16_in_mem | 17, _ => exact hblk17_in_mem
  | 18, _ => exact hblk18_in_mem | 19, _ => exact hblk19_in_mem | 20, _ => exact hblk20_in_mem
  | 21, _ => exact hblk21_in_mem | 22, _ => exact hblk22_in_mem | 23, _ => exact hblk23_in_mem
  | 24, _ => exact hblk24_in_mem | 25, _ => exact hblk25_in_mem | 26, _ => exact hblk26_in_mem
  | 27, _ => exact hblk27_in_mem | 28, _ => exact hblk28_in_mem | 29, _ => exact hblk29_in_mem
  | 30, _ => exact hblk30_in_mem | 31, _ => exact hblk31_in_mem | 32, _ => exact hblk32_in_mem
  | 33, _ => exact hblk33_in_mem | 34, _ => exact hblk34_in_mem | 35, _ => exact hblk35_in_mem
  | 36, _ => exact hblk36_in_mem
  | _ + 37, hn => exact absurd hn (by omega)

private theorem happyBlk_in_regs (k : Fin 37) :
    (List.range 16).all (fun j => ((happyBlk k).initSt.regs.get j).subsumes ((stageRegsOf (happyStageIn k)).get j)) = true := by
  rcases k with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact hblk0_in_regs   | 1, _ => exact hblk1_in_regs   | 2, _ => exact hblk2_in_regs
  | 3, _ => exact hblk3_in_regs   | 4, _ => exact hblk4_in_regs   | 5, _ => exact hblk5_in_regs
  | 6, _ => exact hblk6_in_regs   | 7, _ => exact hblk7_in_regs   | 8, _ => exact hblk8_in_regs
  | 9, _ => exact hblk9_in_regs   | 10, _ => exact hblk10_in_regs | 11, _ => exact hblk11_in_regs
  | 12, _ => exact hblk12_in_regs | 13, _ => exact hblk13_in_regs | 14, _ => exact hblk14_in_regs
  | 15, _ => exact hblk15_in_regs | 16, _ => exact hblk16_in_regs | 17, _ => exact hblk17_in_regs
  | 18, _ => exact hblk18_in_regs | 19, _ => exact hblk19_in_regs | 20, _ => exact hblk20_in_regs
  | 21, _ => exact hblk21_in_regs | 22, _ => exact hblk22_in_regs | 23, _ => exact hblk23_in_regs
  | 24, _ => exact hblk24_in_regs | 25, _ => exact hblk25_in_regs | 26, _ => exact hblk26_in_regs
  | 27, _ => exact hblk27_in_regs | 28, _ => exact hblk28_in_regs | 29, _ => exact hblk29_in_regs
  | 30, _ => exact hblk30_in_regs | 31, _ => exact hblk31_in_regs | 32, _ => exact hblk32_in_regs
  | 33, _ => exact hblk33_in_regs | 34, _ => exact hblk34_in_regs | 35, _ => exact hblk35_in_regs
  | 36, _ => exact hblk36_in_regs
  | _ + 37, hn => exact absurd hn (by omega)

private theorem happyBlk_out_mem (k : Fin 37) :
    blockCarryOk (happyBlk k).writeBounds (stageMemOf (happyStageIn k))
      (happyBlk k).endSt.mem (stageMemOf (happyStageOut k)) = true := by
  rcases k with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact hblk0_out_mem   | 1, _ => exact hblk1_out_mem   | 2, _ => exact hblk2_out_mem
  | 3, _ => exact hblk3_out_mem   | 4, _ => exact hblk4_out_mem   | 5, _ => exact hblk5_out_mem
  | 6, _ => exact hblk6_out_mem   | 7, _ => exact hblk7_out_mem   | 8, _ => exact hblk8_out_mem
  | 9, _ => exact hblk9_out_mem   | 10, _ => exact hblk10_out_mem | 11, _ => exact hblk11_out_mem
  | 12, _ => exact hblk12_out_mem | 13, _ => exact hblk13_out_mem | 14, _ => exact hblk14_out_mem
  | 15, _ => exact hblk15_out_mem | 16, _ => exact hblk16_out_mem | 17, _ => exact hblk17_out_mem
  | 18, _ => exact hblk18_out_mem | 19, _ => exact hblk19_out_mem | 20, _ => exact hblk20_out_mem
  | 21, _ => exact hblk21_out_mem | 22, _ => exact hblk22_out_mem | 23, _ => exact hblk23_out_mem
  | 24, _ => exact hblk24_out_mem | 25, _ => exact hblk25_out_mem | 26, _ => exact hblk26_out_mem
  | 27, _ => exact hblk27_out_mem | 28, _ => exact hblk28_out_mem | 29, _ => exact hblk29_out_mem
  | 30, _ => exact hblk30_out_mem | 31, _ => exact hblk31_out_mem | 32, _ => exact hblk32_out_mem
  | 33, _ => exact hblk33_out_mem | 34, _ => exact hblk34_out_mem | 35, _ => exact hblk35_out_mem
  | 36, _ => exact hblk36_out_mem
  | _ + 37, hn => exact absurd hn (by omega)

private theorem happyBlk_out_regs (k : Fin 37) :
    (List.range 16).all (fun j => ((stageRegsOf (happyStageOut k)).get j).subsumes ((happyBlk k).endSt.regs.get j)) = true := by
  rcases k with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact hblk0_out_regs   | 1, _ => exact hblk1_out_regs   | 2, _ => exact hblk2_out_regs
  | 3, _ => exact hblk3_out_regs   | 4, _ => exact hblk4_out_regs   | 5, _ => exact hblk5_out_regs
  | 6, _ => exact hblk6_out_regs   | 7, _ => exact hblk7_out_regs   | 8, _ => exact hblk8_out_regs
  | 9, _ => exact hblk9_out_regs   | 10, _ => exact hblk10_out_regs | 11, _ => exact hblk11_out_regs
  | 12, _ => exact hblk12_out_regs | 13, _ => exact hblk13_out_regs | 14, _ => exact hblk14_out_regs
  | 15, _ => exact hblk15_out_regs | 16, _ => exact hblk16_out_regs | 17, _ => exact hblk17_out_regs
  | 18, _ => exact hblk18_out_regs | 19, _ => exact hblk19_out_regs | 20, _ => exact hblk20_out_regs
  | 21, _ => exact hblk21_out_regs | 22, _ => exact hblk22_out_regs | 23, _ => exact hblk23_out_regs
  | 24, _ => exact hblk24_out_regs | 25, _ => exact hblk25_out_regs | 26, _ => exact hblk26_out_regs
  | 27, _ => exact hblk27_out_regs | 28, _ => exact hblk28_out_regs | 29, _ => exact hblk29_out_regs
  | 30, _ => exact hblk30_out_regs | 31, _ => exact hblk31_out_regs | 32, _ => exact hblk32_out_regs
  | 33, _ => exact hblk33_out_regs | 34, _ => exact hblk34_out_regs | 35, _ => exact hblk35_out_regs
  | 36, _ => exact hblk36_out_regs
  | _ + 37, hn => exact absurd hn (by omega)

private theorem happyBlk_init_zf_none (k : Fin 37) : (happyBlk k).initSt.zf = none := by
  rcases k with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
  | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ | 35, _ | 36, _ => rfl
  | _ + 37, hn => exact absurd hn (by omega)

private theorem happyStage_noThr :
    ∀ k : Fin 37, ∀ t ∈ ([8, 12, 22, 24, 28, 30, 32, 34, 37, 40, 45, 48, 51] : List Nat),
      t ≤ happyStageOut k → t ≤ happyStageIn k := by decide

private theorem envOk_advance_block {d env} (k : Fin 37) (h : EnvOk d (happyStageIn k) env) :
    EnvOk d (happyStageOut k) env := by
  have noThr := happyStage_noThr k
  exact ⟨h.keyEq, h.bodyEq, h.tag4,
    fun p => h.dhEq (noThr 8 (by decide) p),
    fun p => h.pkREq (noThr 12 (by decide) p),
    fun p => h.eaeEq (noThr 22 (by decide) p),
    fun p => h.shEq (noThr 24 (by decide) p),
    fun p => h.pskEq (noThr 28 (by decide) p),
    fun p => h.infoEq (noThr 30 (by decide) p),
    fun p => h.secEq (noThr 32 (by decide) p),
    fun p => h.gKeyEq (noThr 34 (by decide) p),
    fun p => h.nonceEq (noThr 37 (by decide) p),
    fun p => h.expEq (noThr 40 (by decide) p),
    fun p => h.kwEq (noThr 45 (by decide) p),
    fun p => h.reqEq (noThr 48 (by decide) p),
    fun p => h.repEq (noThr 51 (by decide) p)⟩

private inductive LoadMemcpyId where
  | got1 | got2 | r12_1 | r12_2

private def LoadMemcpyId.src : LoadMemcpyId → Nat
  | .got1 => 0x447bb8 | .got2 => 0x447bb8 | .r12_1 => 0x4510c0 | .r12_2 => 0x447ac8

private def LoadMemcpyId.dst : LoadMemcpyId → Nat
  | .got1 => 0x447a50 | .got2 => 0x447ac8 | .r12_1 => 0x447bb0 | .r12_2 => 0x447bf1

private def LoadMemcpyId.bufId : LoadMemcpyId → BufId
  | .got1 => .body | .got2 => .pkR | .r12_1 => .body | .r12_2 => .pkR

private def LoadMemcpyId.retPC : LoadMemcpyId → BitVec 64
  | .got1 => 0x401f36 | .got2 => 0x402682 | .r12_1 => 0x40342f | .r12_2 => 0x403447

private def LoadMemcpyId.stageIn : LoadMemcpyId → Nat
  | .got1 => 4 | .got2 => 14 | .r12_1 => 17 | .r12_2 => 19

private def LoadMemcpyId.stageOut (mc : LoadMemcpyId) : Nat := mc.stageIn + 1

private def LoadMemcpyId.nextBlk : LoadMemcpyId → Fin 37
  | .got1 => ⟨3, by decide⟩ | .got2 => ⟨10, by decide⟩
  | .r12_1 => ⟨12, by decide⟩ | .r12_2 => ⟨13, by decide⟩

private theorem memcpy_carry_mem (mc : LoadMemcpyId) :
    frameCarryOk 0x4479d0 mc.dst (mc.dst + 65) (stageMemOf mc.stageIn)
      (symRange mc.dst mc.bufId 0 65) (stageMemOf mc.stageOut) = true := by
  cases mc
  · exact callCarryMem_memcpy_got1
  · exact callCarryMem_memcpy_got2
  · exact callCarryMem_memcpy_r12_1
  · exact callCarryMem_memcpy_r12_2

private theorem memcpy_carry_regs (mc : LoadMemcpyId) :
    calleeSavedOk (stageRegsOf mc.stageOut) (stageRegsOf mc.stageIn) .unk = true := by
  cases mc
  · exact callCarryRegs_memcpy_got1
  · exact callCarryRegs_memcpy_got2
  · exact callCarryRegs_memcpy_r12_1
  · exact callCarryRegs_memcpy_r12_2

private theorem memcpy_src_sub (mc : LoadMemcpyId) :
    (symRange mc.src mc.bufId 0 65).subsumes (stageMemOf mc.stageIn) = true := by
  cases mc <;> decide +kernel

private theorem memcpy_mem_ge (mc : LoadMemcpyId) :
    (stageMemOf mc.stageIn).all (fun p => decide (0x4479d0 ≤ p.1)) = true := by
  cases mc <;> decide +kernel

private theorem envOk_advance_memcpy {d env} (mc : LoadMemcpyId) (h : EnvOk d mc.stageIn env) :
    EnvOk d mc.stageOut env := by
  have noThr : ∀ t ∈ ([8, 12, 22, 24, 28, 30, 32, 34, 37, 40, 45, 48, 51] : List Nat),
      t ≤ mc.stageOut → t ≤ mc.stageIn := by cases mc <;> decide
  exact ⟨h.keyEq, h.bodyEq, h.tag4,
    fun p => h.dhEq (noThr 8 (by decide) p),
    fun p => h.pkREq (noThr 12 (by decide) p),
    fun p => h.eaeEq (noThr 22 (by decide) p),
    fun p => h.shEq (noThr 24 (by decide) p),
    fun p => h.pskEq (noThr 28 (by decide) p),
    fun p => h.infoEq (noThr 30 (by decide) p),
    fun p => h.secEq (noThr 32 (by decide) p),
    fun p => h.gKeyEq (noThr 34 (by decide) p),
    fun p => h.nonceEq (noThr 37 (by decide) p),
    fun p => h.expEq (noThr 40 (by decide) p),
    fun p => h.kwEq (noThr 45 (by decide) p),
    fun p => h.reqEq (noThr 48 (by decide) p),
    fun p => h.repEq (noThr 51 (by decide) p)⟩

private inductive LoadCryptoId where
  | sec1 | ecdh | pub | extEae | expShared | extPsk | extInfo | extSecret
  | expKey | expNonce | expExp | openKw | expReq | expRep

private def LoadCryptoId.wrapper : LoadCryptoId → CryptoBridge.Wrapper
  | .sec1 => .sec1 | .ecdh => .ecdh | .pub => .publicKey
  | .extEae | .extPsk | .extInfo | .extSecret => .extract
  | .expShared | .expKey | .expNonce | .expExp | .expReq | .expRep => .expand
  | .openKw => .openGcm

private abbrev LoadCryptoId.image (cid : LoadCryptoId) : CryptoImage :=
  (Crypto.operation cid.wrapper).2.image

private def LoadCryptoId.callPC : LoadCryptoId → BitVec 64
  | .sec1 => 0x401efb | .ecdh => 0x402288 | .pub => 0x402647
  | .extEae => 0x4034ee | .expShared => 0x4035f6 | .extPsk => 0x403fac
  | .extInfo => 0x40413d | .extSecret => 0x4042d7 | .expKey => 0x4043d8
  | .expNonce => 0x40484b | .expExp => 0x404a15 | .openKw => 0x404d4c
  | .expReq => 0x404f19 | .expRep => 0x4051b9

private def LoadCryptoId.targetPC : LoadCryptoId → BitVec 64
  | .sec1 => 0x1017d0 | .ecdh => 0x1067c0 | .pub => 0x101d10
  | .extEae | .extPsk | .extInfo | .extSecret => 0x20001420
  | .expShared | .expKey | .expNonce | .expExp | .expReq | .expRep => 0x20001220
  | .openKw => 0x30001240

private def LoadCryptoId.retPC (cid : LoadCryptoId) : Nat := (cid.callPC + 5).toNat

private def LoadCryptoId.stageIn : LoadCryptoId → Nat
  | .sec1 => 1 | .ecdh => 7 | .pub => 11 | .extEae => 21 | .expShared => 23
  | .extPsk => 27 | .extInfo => 29 | .extSecret => 31 | .expKey => 33
  | .expNonce => 36 | .expExp => 39 | .openKw => 44 | .expReq => 47 | .expRep => 50

private def LoadCryptoId.outLo : LoadCryptoId → Nat
  | .sec1 | .ecdh | .pub => 0x447bb0
  | .extEae | .extPsk | .extInfo | .extSecret => 0x447b10
  | .expShared | .expKey | .expNonce | .expExp => 0x4479f0
  | .openKw => 0x447b30
  | .expReq | .expRep => 0x447ac8

private def LoadCryptoId.outHi : LoadCryptoId → Nat
  | .sec1 | .ecdh | .pub => 0x447bf9
  | .extEae | .extPsk | .extInfo | .extSecret => 0x447b30
  | .expShared | .expExp => 0x447a10
  | .expKey => 0x447a00
  | .expNonce => 0x4479fc
  | .openKw => 0x447b50
  | .expReq | .expRep => 0x447ad8

private def LoadCryptoId.args (cid : LoadCryptoId) (d : LoadEntryData) (env : LoadEnv)
    (hok : EnvOk d cid.stageIn env) : (Crypto.operation cid.wrapper).1 :=
  match cid with
  | .sec1 => d.body.extract 0 65
  | .ecdh => (d.key, d.body.extract 0 65)
  | .pub => d.key
  | .extEae => ⟨Hpke.kem, .empty, "eae_prk", env.dh⟩
  | .expShared => ⟨Hpke.kem, env.eae, "shared_secret", d.body.extract 0 65 ++ env.pkR, 32⟩
  | .extPsk => ⟨Hpke.suite, .empty, "psk_id_hash", .empty⟩
  | .extInfo => ⟨Hpke.suite, .empty, "info_hash", Spec.Gate.info⟩
  | .extSecret => ⟨Hpke.suite, env.shared, "secret", .empty⟩
  | .expKey => ⟨Hpke.suite, env.secret, "key", Hpke.be 1 0 ++ env.psk ++ env.info, 16⟩
  | .expNonce => ⟨Hpke.suite, env.secret, "base_nonce", Hpke.be 1 0 ++ env.psk ++ env.info, 12⟩
  | .expExp => ⟨Hpke.suite, env.secret, "exp", Hpke.be 1 0 ++ env.psk ++ env.info, 32⟩
  | .openKw => ⟨⟨env.gcmKey.data, hok.gcmKey_size (by decide)⟩,
      ⟨env.nonce.data, hok.nonce_size (by decide)⟩, .empty, d.body.extract 65 97⟩
  | .expReq => ⟨Hpke.suite, env.exp, "sec", Spec.Gate.reqAAD, 16⟩
  | .expRep => ⟨Hpke.suite, env.exp, "sec", Spec.Gate.repAAD, 16⟩

private theorem noBuf_ecdh : symMemNoBuf .dh stageMem7 = true ∧ symRegsNoBuf .dh stageRegs7 = true := by decide +kernel
private theorem noBuf_pub : symMemNoBuf .pkR stageMem11 = true ∧ symRegsNoBuf .pkR stageRegs11 = true := by decide +kernel
private theorem noBuf_extEae : symMemNoBuf .eae stageMem21 = true ∧ symRegsNoBuf .eae stageRegs21 = true := by decide +kernel
private theorem noBuf_expShared : symMemNoBuf .shared stageMem23 = true ∧ symRegsNoBuf .shared stageRegs23 = true := by decide +kernel
private theorem noBuf_extPsk : symMemNoBuf .psk stageMem27 = true ∧ symRegsNoBuf .psk stageRegs27 = true := by decide +kernel
private theorem noBuf_extInfo : symMemNoBuf .info stageMem29 = true ∧ symRegsNoBuf .info stageRegs29 = true := by decide +kernel
private theorem noBuf_extSecret : symMemNoBuf .secret stageMem31 = true ∧ symRegsNoBuf .secret stageRegs31 = true := by decide +kernel
private theorem noBuf_expKey : symMemNoBuf .gcmKey stageMem33 = true ∧ symRegsNoBuf .gcmKey stageRegs33 = true := by decide +kernel
private theorem noBuf_expNonce : symMemNoBuf .nonce stageMem36 = true ∧ symRegsNoBuf .nonce stageRegs36 = true := by decide +kernel
private theorem noBuf_expExp : symMemNoBuf .exp stageMem39 = true ∧ symRegsNoBuf .exp stageRegs39 = true := by decide +kernel
private theorem noBuf_openKw : symMemNoBuf .kw stageMem44 = true ∧ symRegsNoBuf .kw stageRegs44 = true := by decide +kernel
private theorem noBuf_expReq : symMemNoBuf .req stageMem47 = true ∧ symRegsNoBuf .req stageRegs47 = true := by decide +kernel
private theorem noBuf_expRep : symMemNoBuf .rep stageMem50 = true ∧ symRegsNoBuf .rep stageRegs50 = true := by decide +kernel

private inductive LoadFailId where
  | f2973 | fSec1 | fOpen1 | fOpen2 | f28d3

private def LoadFailId.blk : LoadFailId → SymBlock
  | .f2973 => fblk2973 | .fSec1 => fblkSec1 | .fOpen1 => fblkOpen1
  | .fOpen2 => fblkOpen2 | .f28d3 => fblk28d3

private theorem LoadFailId.check (fid : LoadFailId) : fid.blk.check = true := by
  cases fid
  · exact auxBlocks_ok.2.2.1
  · exact auxBlocks_ok.2.2.2.1
  · exact auxBlocks_ok.2.2.2.2.1
  · exact auxBlocks_ok.2.2.2.2.2.1
  · exact auxBlocks_ok.2.2.2.2.2.2

private theorem LoadFailId.ne (fid : LoadFailId) : fid.blk.insns ≠ [] := by
  cases fid
  · exact auxBlocks_ne.2.2.1
  · exact auxBlocks_ne.2.2.2.1
  · exact auxBlocks_ne.2.2.2.2.1
  · exact auxBlocks_ne.2.2.2.2.2.1
  · exact auxBlocks_ne.2.2.2.2.2.2

private def dummyEnv : LoadEnv :=
  ⟨.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty⟩

/-! ### Per-region state predicates for `prologue`, `sec1Fail`, `openFail`, `epilogue`, `recordDone`, `wipe`, `mainAfter`, `openCall`, `openPost` -/

private def LoadProloguePCs : List (BitVec 64) :=
  [0x400fb8, 0x400fbf, 0x400fc6, 0x400fcb, 0x400fce, 0x400014, 0x400016, 0x400019, 0x400020,
   0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa, 0x4011b1, 0x4011b4,
   0x4011b7, 0x4011ba, 0x4011c0]

private def LoadPrologueState (base : List CallFrame) (h : List Edge) (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x400fb8 => callStack h = base ∧ s.regValue .rsp = 0x44bfa0
  | 0x400fbf => callStack h = base ∧ s.regValue .rsp = 0x44bfa0 ∧ s.regValue .rdi = 0x44e040
  | 0x400fc6 => callStack h = base ∧ s.regValue .rsp = 0x44bfa0 ∧ s.regValue .rdi = 0x44e040
  | 0x400fcb => callStack h = base ∧ s.regValue .rsp = 0x44bfa0 ∧ s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x400fce => callStack h = base ∧ s.regValue .rsp = 0x44bfa0 ∧ s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x400014 => ∃ f_rec, callStack h = f_rec :: base ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x44bf98 ∧ s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x400016 | 0x400019 => ∃ f_rec, callStack h = f_rec :: base ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x400020 => ∃ f_rec, callStack h = f_rec :: base ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x448000 ∧ s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x4011a0 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x447ff8 ∧ s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x4011a1 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x447ff0 ∧ s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x4011a3 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x447fe8 ∧ s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x4011a5 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x447fe0 ∧ s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x4011a7 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x447fd8 ∧ s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x4011a9 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x447fd0 ∧ s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x4011aa => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x447fc8 ∧ s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x4011b1 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x4479d0 ∧ s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x4011b4 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = 0x44e040 ∧ s.regValue .rdx = 4
  | 0x4011b7 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = 0x44e040 ∧ s.regValue .rax = 3
  | 0x4011ba => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = 0x44e040 ∧ s.regValue .rax = 3 ∧
      condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x4011c0 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
      s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = 0x44e040 ∧ s.regValue .rax = 3
  | _ => False

private def Sec1FailPCs : List (BitVec 64) :=
  [0x401f00, 0x401f02, 0x401f05, 0x401f0e, 0x401f12, 0x401f15, 0x401f19]

private def Sec1FailState (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x401f00 => (s.regValue .rax).setWidth 32 ≠ 0
  | 0x401f02 => (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false
  | 0x401f05 | 0x401f0e => (s.regValue .rax).setWidth 8 = 1
  | 0x401f12 => (s.regValue .rax).setWidth 8 = 1 ∧
      ((s.regValue .rbp).setWidth 8 = 0 ∨ (s.regValue .rbp).setWidth 8 = 1)
  | 0x401f15 => (s.regValue .rbp).setWidth 8 = 1
  | 0x401f19 => (s.regValue .rbp).setWidth 8 = 1 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true
  | _ => False

private def EpiloguePCs : List (BitVec 64) :=
  [0x4057dd, 0x4057e4, 0x4057eb, 0x4057ec, 0x4057ee, 0x4057f0, 0x4057f2, 0x4057f4, 0x4057f5]

private def RecordDonePCs : List (BitVec 64) :=
  [0x400025, 0x400028, 0x40002a, 0x40002d, 0x400034, 0x400039, 0x40003b, 0x40003e, 0x400043, 0x400046]

private def LoadWipePCs : List (BitVec 64) :=
  [0x400047, 0x400049, 0x400050, 0x400057, 0x40005a, 0x40005c, 0x400063, 0x40006a,
   0x40006d, 0x40006f, 0x400076, 0x40007d, 0x400080, 0x400082]

private def OpenCallPCs : List (BitVec 64) :=
  [0x4003b0, 0x4003b7, 0x4003bc, 0x4003c1, 0x4003c6]

private def OpenCallState (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x4003b0 => True
  | 0x4003b7 => s.regValue .rdi = 0x4070ef
  | 0x4003bc => s.regValue .rdi = 0x4070ef ∧ s.regValue .rsi = 0x800c1
  | 0x4003c1 => s.regValue .rdi = 0x4070ef ∧ s.regValue .rsi = 0x800c1 ∧ s.regValue .rdx = 0o444
  | 0x4003c6 => s.regValue .rdi = 0x4070ef ∧ s.regValue .rsi = 0x800c1 ∧ s.regValue .rdx = 0o444 ∧ s.regValue .rax = 2
  | _ => False

private def OpenPostPCs : List (BitVec 64) :=
  [0x4003c8, 0x400fe1, 0x400fe5, 0x400fe7, 0x400fed]

private def OpenPostState (base : List CallFrame) (h : List Edge) (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x4003c8 => (∃ f_open, callStack h = f_open :: base ∧ f_open.continuation = 0x400fe1) ∧
      s.regValue .rax ≠ BitVec.ofInt 64 (-4)
  | 0x400fe1 => callStack h = base ∧ s.regValue .rax ≠ BitVec.ofInt 64 (-4)
  | 0x400fe5 => callStack h = base ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false
  | 0x400fe7 => callStack h = base
  | 0x400fed => callStack h = base ∧ ((StatusFlags.ofRFLAGS s.RFLAGS).CF = false →
      (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false → 0x7fffffff < (s.regValue .rax).toNat)
  | _ => False

private abbrev LoadRejected (h : List Edge) : Prop :=
  (monAt installed h).session.phase = .sending fail .paused

private theorem reject_of_openLoad {d h} (phase : LoadMonPhase d h)
    (failed : openLoad d.key d.body = none) : LoadRejected h := by
  simpa only [LoadMonPhase, failed] using phase

private theorem loadRunSession {h : List Edge} {s i u es}
    (mi : MachineInv s) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    (monAt installed (h ++ [⟨s, .run i, u, es⟩])).session = (monAt installed h).session := by
  obtain ⟨nil, nsm⟩ := pid1_run_silent mi sel.1 step
  exact loadMonAt_snoc_silent rfl (by simp [nil]) nsm

private def loadOutcomeMon (isOk : Bool) (h : List Edge) : Prop :=
  if isOk then ∃ kw keys, (monAt installed h).session.phase = .creating kw keys
  else LoadRejected h

private theorem loadOutcomeMon_of_session {isOk h h'} (hm : loadOutcomeMon isOk h)
    (eq : (monAt installed h').session = (monAt installed h).session) : loadOutcomeMon isOk h' := by
  simpa only [loadOutcomeMon, LoadRejected, eq] using hm

private def loadOutcomeVal (isOk : Bool) : BitVec 64 :=
  if isOk then 0 else BitVec.ofInt 64 (-1)

/-! ### The stored results of a successful LOAD

After block 36 the session keys and the key-wrapping key of the phase `.creating kw keys` lie at
`0x451060`, `0x451070` and `0x4510a0`. They stay there across the epilogue, `record_phase`'s tail,
the image wipes and `0x400fd3 .. 0x400fdc`: every store there lies outside `[0x451060, 0x4510b0)`. -/

private def LoadStored (isOk : Bool) (h : List Edge) (s : KernelState) : Prop :=
  isOk = true → ∃ kw keys, (monAt installed h).session.phase = .creating kw keys ∧ kw.size = 16 ∧
    keysAt s keys ∧ bytesAt s 0x4510a0 kw

private theorem LoadStored.snoc_bytes {isOk h e} (st : LoadStored isOk h e.before)
    (session : (monAt installed (h ++ [e])).session = (monAt installed h).session)
    (bytes : ∀ {addr : Nat} {bs : ByteArray}, bs.size = 16 →
      (addr = 0x451060 ∨ addr = 0x451070 ∨ addr = 0x4510a0) →
      bytesAt e.before addr bs → bytesAt e.after addr bs) :
    LoadStored isOk (h ++ [e]) e.after := fun hok => by
  obtain ⟨kw, keys, ph, kwSz, ⟨rq, rp, aq, ap⟩, kwAt⟩ := st hok
  exact ⟨kw, keys, by rw [session]; exact ph, kwSz,
    ⟨rq, rp, bytes rq (.inl rfl) aq, bytes rp (.inr (.inl rfl)) ap⟩, bytes kwSz (.inr (.inr rfl)) kwAt⟩

private theorem LoadStored.of_ext {isOk h e} (st : LoadStored isOk h e.before)
    (noCall : e.call = none) (esNil : e.events = [])
    (ext : e.after.external = e.before.external) : LoadStored isOk (h ++ [e]) e.after :=
  st.snoc_bytes (loadMonAt_snoc_silent noCall (by simp [esNil]) (by rw [ext]))
    (fun _ _ old => bytesAt_of_ext ext old)

private theorem LoadStored.of_view {isOk h e} (st : LoadStored isOk h e.before)
    (v : SameProcessView e.before e.after)
    (session : (monAt installed (h ++ [e])).session = (monAt installed h).session) :
    LoadStored isOk (h ++ [e]) e.after :=
  st.snoc_bytes session (fun _ _ old => bytesAt_of_sameView v old)

private theorem LoadStored.of_keep {isOk h e hS hU} (st : LoadStored isOk h e.before)
    (mS : Control.MachineControl hS e.before) (actS : Control.selected e.before)
    (mU : Control.MachineControl hU e.after) (actU : Control.selected e.after)
    (noCall : e.call = none) (esNil : e.events = [])
    (nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (keep : ∀ a, 0x451060 ≤ a → a < 0x4510b0 → Control.gateByte e.after a = Control.gateByte e.before a) :
    LoadStored isOk (h ++ [e]) e.after := by
  obtain ⟨ref, _, _⟩ := mS.user actS
  refine st.snoc_bytes (loadMonAt_snoc_silent noCall (by simp [esNil]) nsm)
    (fun {addr bs} sz which old => bytesAt_of_gateByte_all mS (Option.get_mem ref.present) mU actU old
      (fun i hi => keep _ ?_ ?_))
  · rcases which with rfl | rfl | rfl <;> omega
  · rcases which with rfl | rfl | rfl <;> omega

/-- A REP STOS of the release image at `pc` writes inside its fixed region, apart from the stored
results. -/
private theorem stos_apart {pc : BitVec 64} {width : Nat} {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (atPC : s.RIP = pc) (stos : pc.toNat ∈ ReleasePC.stos)
    (fixed : pc.toNat = ReleasePC.recordStos ∨ ∃ site : ByteScrub, pc = site.pc)
    (apart : ∀ start count byte (ctx : Machine.ThreadContext), ctx.RIP = pc →
      Control.StosRegion [] ctx start count byte → start + count ≤ 0x451060 ∨ 0x4510b0 ≤ start)
    (rest : ∀ ctx : Machine.ThreadContext, ctx.RIP = pc → 1 ≤ (ctx.get .rcx).toNat →
      width ≤ Control.stosRemaining ctx) :
    ∀ a, 0x451060 ≤ a → a < 0x4510b0 → ¬ (WriteCensus.WriteKind.rep width).MayWrite s a := by
  intro a lo hi ⟨nonzero, j, jlt, eq⟩
  have found := Control.activeContext sel.1 sel.2
  obtain ⟨start, count, byte, prog⟩ :=
    inv.endpoint.refined.machine.scrub.stos _ found (by change s.RIP.toNat ∈ _; rw [atPC]; exact stos)
  have ripc : (Machine.ThreadContext.capture s).RIP = pc := atPC
  have region : Control.StosRegion [] (Machine.ThreadContext.capture s) start count byte := by
    rcases prog.region with rec | site | mem
    · exact .inl rec
    · exact .inr (.inl site)
    · exfalso
      have m := mem.1
      rw [show (Machine.ThreadContext.capture s).RIP.toNat = pc.toNat from congrArg BitVec.toNat ripc] at m
      rcases fixed with r | ⟨site, rfl⟩
      · rw [r] at m; exact absurd m (by decide)
      · cases site <;> exact absurd m (by decide)
  have side := apart start count byte _ ripc region
  have lower : start ≤ ((Machine.ThreadContext.capture s).get .rdi).toNat := prog.lower
  have remaining : ((Machine.ThreadContext.capture s).get .rdi).toNat +
      Control.stosRemaining (Machine.ThreadContext.capture s) = start + count := prog.remaining
  have noWrap : start + count < 2 ^ 64 := prog.noWrap
  have pos : 1 ≤ ((Machine.ThreadContext.capture s).get .rcx).toNat := by
    have ne : (Machine.ThreadContext.capture s).get .rcx ≠ 0 := nonzero
    rcases Nat.eq_zero_or_pos ((Machine.ThreadContext.capture s).get .rcx).toNat with z | p
    · exact absurd (BitVec.eq_of_toNat_eq z) ne
    · exact p
  have wr := rest _ ripc pos
  have rdiEq : (s.regValue .rdi).toNat = ((Machine.ThreadContext.capture s).get .rdi).toNat := rfl
  have small : (s.regValue .rdi).toNat + j < 2 ^ 64 := by omega
  have addr : (s.regValue .rdi + BitVec.ofNat 64 j).toNat = (s.regValue .rdi).toNat + j := by
    have jv : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, jv]
    exact Nat.mod_eq_of_lt small
  rw [addr] at eq
  omega

private theorem record_stos_apart {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (atPC : s.RIP = 0x40003b) :
    ∀ a, 0x451060 ≤ a → a < 0x4510b0 → ¬ (WriteCensus.WriteKind.rep 8).MayWrite s a :=
  stos_apart inv sel atPC (by decide) (.inl rfl)
    (fun start count byte ctx rip region => by
      rcases region with ⟨_, st, ct, _⟩ | ⟨site, sp, _, _, _⟩ | ⟨mem, _⟩
      · left; omega
      · rw [rip] at sp; cases site <;> exact absurd sp (by decide)
      · rw [rip] at mem; exact absurd mem (by decide))
    (fun ctx rip pos => by
      have e : Control.stosRemaining ctx = 8 * (ctx.get .rcx).toNat := by
        unfold Control.stosRemaining; rw [rip]; rfl
      omega)

private theorem image_stos_apart (site0 : ByteScrub) (image : site0 ≠ .terminal) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (atPC : s.RIP = site0.pc) :
    ∀ a, 0x451060 ≤ a → a < 0x4510b0 → ¬ (WriteCensus.WriteKind.rep 1).MayWrite s a :=
  stos_apart inv sel atPC (by cases site0 <;> decide) (.inr ⟨site0, rfl⟩)
    (fun start count byte ctx rip region => by
      rcases region with ⟨r, _, _, _⟩ | ⟨site, sp, st, ct, _⟩ | ⟨mem, _⟩
      · rw [rip] at r; cases site0 <;> exact absurd r (by decide)
      · rw [rip] at sp
        cases site0 <;> cases site <;> first
          | exact absurd rfl image
          | exact absurd sp (by decide)
          | (subst st; subst ct; decide)
      · rw [rip] at mem; cases site0 <;> exact absurd mem (by decide))
    (fun ctx rip pos => by
      have e : Control.stosRemaining ctx = (ctx.get .rcx).toNat := by
        unfold Control.stosRemaining; rw [rip]; cases site0 <;> rfl
      omega)

/-- At the CALL `0x40003e` (`record_phase` → the image wipe) PID 1's `RSP` is `0x44bf98`. -/
private theorem rsp_at_40003e {h s} (frames : Sub.Pid1Stack.Pid1Frames h s) (sel : Control.selected s)
    (atPC : s.RIP = 0x40003e) : (stackPtr s).toNat = 0x44bf98 := by
  have r := Sub.Pid1Stack.rspIn_ctx ((frames.2.1.visible _ (Control.activeContext sel.1 sel.2)).1)
  change (Sub.Pid1Stack.rspIn s.RIP.toNat).1 ≤ (stackPtr s).toNat ∧
    (stackPtr s).toNat ≤ (Sub.Pid1Stack.rspIn s.RIP.toNat).2 at r
  have pcN : s.RIP.toNat = 0x40003e := by rw [atPC]; rfl
  rw [pcN] at r
  have e : Sub.Pid1Stack.rspIn 0x40003e = (0x44bf98, 0x44bf98) := by decide
  rw [e] at r
  omega

private theorem call_40003e_apart {h s} (frames : Sub.Pid1Stack.Pid1Frames h s) (sel : Control.selected s)
    (atPC : s.RIP = 0x40003e) :
    ∀ a, 0x451060 ≤ a → a < 0x4510b0 → ¬ (WriteCensus.WriteKind.call 5).MayWrite s a := by
  intro a lo hi ⟨j, jlt, eq⟩
  have rs := rsp_at_40003e frames sel atPC
  have val : (pushAddr s + BitVec.ofNat 64 j).toNat = (stackPtr s).toNat - 8 + j := by
    change (stackPtr s - 8 + BitVec.ofNat 64 j).toNat = _
    rw [BitVec.toNat_add, Sub.Pid1Stack.sub8_toNat (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := j) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [val] at eq
  omega

/-- A selected PID-1 instruction whose write footprint misses the stored results keeps them. -/
private theorem keep_of_writeSpec {pc : BitVec 64} {wk : WriteCensus.WriteKind}
    (spec : WriteCensus.WriteSpec pc wk) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (atPC : s.RIP = pc) (step : Engine.step P s (.run i) = .next u es)
    (apart : ∀ a, 0x451060 ≤ a → a < 0x4510b0 → ¬ wk.MayWrite s a) :
    ∀ a, 0x451060 ≤ a → a < 0x4510b0 → Control.gateByte u a = Control.gateByte s a :=
  fun a lo hi => (spec inv sel atPC step).1 a (apart a lo hi)

/-! ### Forward invariant `SoloLoadInv` -/

section LoadRegion
private local instance instLoadControlBindings : X86.Machine.Bindings := Platform.Profile.bindings 0

private inductive SoloLoadInv (base : List CallFrame) (h : List Edge) (s : KernelState) : Prop where
  | prologue (d : LoadEntryData) (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (keyAt : bytesAt s 0x451040 d.key) (bodyAt : bytesAt s 0x4510c0 d.body)
      (mon : LoadMonPhase d h)
      (pc : s.RIP ∈ LoadProloguePCs) (st : LoadPrologueState base h s)
  | dispatch (d : LoadEntryData) (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
      (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0)
      (keyAt : bytesAt s 0x451040 d.key) (bodyAt : bytesAt s 0x4510c0 d.body)
      (mon : LoadMonPhase d h)
      (atPC : s.RIP = 0x401dc5 ∨ (s.RIP = 0x401dcc ∧
        (StatusFlags.ofRFLAGS s.RFLAGS).ZF = decide (d.body.data[0]? = some 4)))
  | happyBlock (d : LoadEntryData) (env : LoadEnv) (k : Fin 37) (idx : Nat) (s0 : KernelState)
      (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
      (mon : LoadMonPhase d h) (hok : EnvOk d (happyStageIn k) env)
      (hprev : (stageMemOf (happyStageIn k)).Holds env s0)
      (hout : ∀ a, outsideBounds (happyBlk k).writeBounds a → Control.gateByte s a = Control.gateByte s0 a)
      (hat : (happyBlk k).At env s idx)
  | happyAfter (d : LoadEntryData) (env : LoadEnv) (k : Fin 37)
      (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
      (mon : LoadMonPhase d h) (hok : EnvOk d (happyStageOut k) env)
      (hmem : (stageMemOf (happyStageOut k)).Holds env s)
      (hregs : (stageRegsOf (happyStageOut k)).Holds env s)
      (hzf : zfHolds s (happyBlk k).endSt.zf)
      (atPC : s.RIP = BitVec.ofNat 64 (happyBlk k).endPC)
  | happyMemcpy (d : LoadEntryData) (env : LoadEnv) (mc : LoadMemcpyId) (rem : Nat)
      (r0 r : Memcpy.Row) (sCall s0 : KernelState)
      (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_mc f_phase f_rec : CallFrame) (stk : callStack h = f_mc :: f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
      (mon : LoadMonPhase d h) (hok : EnvOk d mc.stageIn env)
      (r0Eq : ∃ ax cx r8, r0 = loadMemcpyEntry mc.src mc.dst 65 ax cx r8)
      (hprev : (stageMemOf mc.stageIn).Holds env s0)
      (hprevRegs : (stageRegsOf mc.stageIn).Holds env sCall)
      (hcallRsp : sCall.regValue .rsp = 0x4479d0)
      (slot0 : ∀ j < 8, Control.gateByte s0 (0x4479c8 + j) = some (storedByte mc.retPC j))
      (hrsp : s.regValue .rsp = 0x4479c8)
      (hcal : ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], s.regValue g = sCall.regValue g)
      (mat : r.Matches s) (hbnd : memcpyBounded mc.dst 65 rem r = true)
      (horig : ∀ a v, Control.gateByte s0 (Memcpy.origin 40 r0 a) = some v →
        Control.gateByte s (Memcpy.origin rem r a) = some v)
  | happyCrypto (d : LoadEntryData) (env : LoadEnv) (cid : LoadCryptoId)
      (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_crypto f_phase f_rec : CallFrame) (stk : callStack h = f_crypto :: f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
      (mon : LoadMonPhase d h) (hok : EnvOk d cid.stageIn env)
      (preHist postHist : List Edge) (callE : Edge)
      (histEq : h = preHist ++ callE :: postHist)
      (callInfo : CryptoCall cid.image callE cid.retPC)
      (callPC : callE.before.RIP = cid.callPC)
      (callAfterRIP : callE.after.RIP = cid.targetPC)
      (callAfterSel : callE.after.external.current = some pid1)
      (callRspBefore : callE.before.regValue .rsp = 0x4479d0)
      (callRspAfter : callE.after.regValue .rsp = 0x4479c8)
      (callOutEq : cid.image.output callE.after = (cid.outLo, cid.outHi - cid.outLo))
      (callOutReg : match cid.image with
        | .p256 => reg callE.after .rcx = cid.outLo
        | .aesGcm => reg callE.after .r8 = cid.outLo
        | .hkdf => (match cid.wrapper with | .extract => reg callE.after .r9 | _ => reg callE.after .r8) = cid.outLo)
      (callObs : (Crypto.operation cid.wrapper).2.observed callE.after (cid.args d env hok))
      (callCallee : ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
        callE.after.regValue g = callE.before.regValue g)
      (prevMem : (stageMemOf cid.stageIn).Holds env callE.before)
      (prevRegs : (stageRegsOf cid.stageIn).Holds env callE.before)
      (keepOut : ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < cid.outLo ∨ cid.outHi ≤ a) →
        Control.gateByte s a = Control.gateByte callE.before a)
      (inside : ∀ edge ∈ postHist, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = cid.retPC ∧
        reg edge.before .rsp = reg callE.before .rsp))
      (cCert : CertifiedInvocation cid.image callE cid.retPC)
      (rC : RamState) (nC : Nat)
      (pathC : LinuxUserProofs.Bridge.Path cCert.boundary nC rC cCert.final)
      (liveC : cCert.live rC s)
  | sec1Fail (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
      (rejected : LoadRejected h)
      (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0)
      (pc : s.RIP ∈ Sec1FailPCs) (st : Sec1FailState s)
  | openFail (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
      (rejected : LoadRejected h)
      (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0)
      (atPC : (s.RIP = 0x404d51 ∧ (s.regValue .rax).setWidth 32 ≠ 0) ∨
        (s.RIP = 0x404d53 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false))
  | failBlock (fid : LoadFailId) (idx : Nat)
      (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
      (rejected : LoadRejected h)
      (hat : fid.blk.At dummyEnv s idx)
  | failJump (fid : LoadFailId)
      (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
      (rejected : LoadRejected h)
      (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0)
      (hzf : zfHolds s fid.blk.endSt.zf)
      (atPC : s.RIP = BitVec.ofNat 64 fid.blk.endPC)
  | epilogue (isOk : Bool) (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
      (mon : loadOutcomeMon isOk h) (stored : LoadStored isOk h s)
      (pc : s.RIP ∈ EpiloguePCs)
      (hval : s.RIP ≠ 0x4057dd → s.regValue .rax = loadOutcomeVal isOk)
      (hfail : s.RIP = 0x4057dd → isOk = false)
  | recordDone (isOk : Bool) (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_rec : CallFrame) (stk : callStack h = f_rec :: base)
      (recCont : f_rec.continuation = 0x400fd3)
      (mon : loadOutcomeMon isOk h) (stored : LoadStored isOk h s)
      (pc : s.RIP ∈ RecordDonePCs)
      (hval : if s.RIP ∈ ([0x400025, 0x400028, 0x40002a, 0x400046] : List (BitVec 64))
        then s.regValue .rax = loadOutcomeVal isOk else s.regValue .r11 = loadOutcomeVal isOk)
  | wipe (isOk : Bool) (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_wipe f_rec : CallFrame) (stk : callStack h = f_wipe :: f_rec :: base)
      (wipeCont : f_wipe.continuation = 0x400043) (recCont : f_rec.continuation = 0x400fd3)
      (mon : loadOutcomeMon isOk h) (stored : LoadStored isOk h s)
      (pc : s.RIP ∈ LoadWipePCs)
      (hr11 : s.regValue .r11 = loadOutcomeVal isOk)
  | mainAfter (isOk : Bool) (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (stk : callStack h = base)
      (mon : loadOutcomeMon isOk h) (stored : LoadStored isOk h s)
      (atPC : (s.RIP = 0x400fd3 ∧ s.regValue .rax = loadOutcomeVal isOk) ∨
        (s.RIP = 0x400fd6 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).SF = !isOk) ∨
        (s.RIP = 0x400fdc ∧ isOk = true))
  | openCall (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_open : CallFrame) (stk : callStack h = f_open :: base)
      (openCont : f_open.continuation = 0x400fe1)
      (mon : ∃ kw keys, (monAt installed h).session.phase = .creating kw keys)
      (pc : s.RIP ∈ OpenCallPCs) (st : OpenCallState s)
  | openPending (noChild : outstandingChild h = none)
      (f_open : CallFrame) (stk : callStack h = f_open :: base)
      (openCont : f_open.continuation = 0x400fe1)
      (task : Task) (entry : SyscallEntry)
      (curS : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
      (phaseS : task.phase = .syscall entry)
      (setupS : VM.SyscallSetup s) (procReady : VM.ProcessorReady s)
      (domNone : ProcessDomain s.external none)
      (fromIssue : ∃ (issueBefore : KernelState) (jIn : StepInputs),
        ReadyToStepAt 0 true issueBefore ∧ issueBefore.RIP = 0x4003c6 ∧
        entry = Syscall.entryOf (attemptState issueBefore jIn.bits))
      (retPC : entry.returnPoint.rip = 0x4003c8)
      (nr2 : Engine.syscallNumber entry.context = 2)
      (arg1 : (Engine.syscallArguments entry.context).arg1 = 0x4070ef)
      (arg2 : (Engine.syscallArguments entry.context).arg2 = 0x800c1)
      (arg3 : (Engine.syscallArguments entry.context).arg3 = 0o444)
      (mon : ∃ kw keys, (monAt installed h).session.phase = .creating kw keys)
  | openPost (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (pc : s.RIP ∈ OpenPostPCs) (st : OpenPostState base h s)
      (reject : 0x7fffffff < (s.regValue .rax).toNat → LoadRejected h)
  | postStore (idx : Nat) (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (stk : callStack h = base) (hat : blkPostStore.At dummyEnv s idx)
  | postJump (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (stk : callStack h = base) (atPC : s.RIP = 0x401000)
  | recordScrub (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (stk : callStack h = base) (pc : s.RIP ∈ recordScrubPCs)

/-! ### Helper to enter `happyBlock k 0` cleanly from any stage-`happyStageIn k` state -/

private theorem enter_happyBlock {base h s d env} (k : Fin 37)
    (solo : Solo pid1 s) (noChild : outstandingChild h = none)
    {f_phase f_rec} (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (mon : LoadMonPhase d h) (hok : EnvOk d (happyStageIn k) env)
    (hmem : (stageMemOf (happyStageIn k)).Holds env s)
    (hregs : (stageRegsOf (happyStageIn k)).Holds env s)
    (atPC : s.RIP = BitVec.ofNat 64 (happyBlk k).startPC) :
    SoloLoadInv base h s :=
  .happyBlock d env k 0 s solo noChild f_phase f_rec stk phCont recCont mon hok hmem (fun _ _ => rfl)
    (SymBlock.enter (happyBlk_check k) (happyBlk_ne k) atPC
      ⟨SymRegs.Holds.of_subsumes (happyBlk_in_regs k) hregs,
       SymMem.Holds.of_subsumes (happyBlk_in_mem k) hmem,
       by rw [happyBlk_init_zf_none k]; intro _ hb; cases hb⟩)

/-! ### Step 1: `prologue` (`0x400fb8..0x4011c0`) and `dispatch` (`0x401dc5..0x401dcc`) -/

private theorem loadPrologue_of_sameView {base h h' s u} (v : SameProcessView s u)
    (stkEq : callStack h' = callStack h) (pc : s.RIP ∈ LoadProloguePCs)
    (st : LoadPrologueState base h s) : LoadPrologueState base h' u := by
  have hrip : u.RIP = s.RIP := sameView_rip v
  have hflg : u.RFLAGS = s.RFLAGS := sameView_rflags v
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := sameView_reg v
  simp only [LoadProloguePCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    (unfold LoadPrologueState at st ⊢; rw [hrip, h1]; rw [h1] at st; simpa only [stkEq, hreg, hflg] using st)

private theorem check_pro0 : checkLoadInsn 0x400fb8 (.movR64Imm32 0x48 0xc7 0x44e040) = true := by decide +kernel
private theorem check_pro1 : checkLoadInsn 0x400fbf (.movR64Imm32 0x48 0xc6 0x44e008) = true := by decide +kernel
private theorem check_pro2 : checkLoadInsn 0x400fc6 (.movR32Imm32 0xba 0x4) = true := by decide +kernel
private theorem check_pro3 : checkLoadInsn 0x400fcb (.movR64R64 0x4c 0xf1) = true := by decide +kernel
private theorem check_disp : checkLoadInsn 0x401dc5 (.cmpM8Imm8 (.base 3 (.d32 0x3080)) 0x4) = true := by decide +kernel

private theorem step_prologue {base h s w i u es w' d}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (keyAt : bytesAt s 0x451040 d.key) (bodyAt : bytesAt s 0x4510c0 d.body)
    (mon : LoadMonPhase d h) (pc : s.RIP ∈ LoadProloguePCs) (st : LoadPrologueState base h s) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have mU := invU.endpoint.refined.machine
  have pushFrameStep (row : GateEffectSite) (spOld spNew : BitVec 64) (hpc : s.RIP = row.pc)
      (hsp : s.regValue .rsp = spOld) (hsub : spOld - 8 = spNew) (hspLo : spNew.toNat + 8 ≤ 0x451040)
      (hnext : row.pc + BitVec.ofNat 64 row.bytes.length ∈ LoadProloguePCs)
      (hwr : ∀ st', ∃ v : BitVec 64, (row.effect st').writes =
        [⟨(Operand.reg 4 : Operand 64), st'.regValue .rsp - 8⟩, ⟨(Operand.mem (st'.regValue .rsp - 8) : Operand 64), v⟩])
      (hrip : ∀ st', (row.effect st').rip = row.pc + BitVec.ofNat 64 row.bytes.length)
      (keeps : gateKeepsFrames row.pc.toNat = true)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
      (hdi : s.regValue .rdi = 0x44e040) (hdx : s.regValue .rdx = 4)
      (stNext : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_phase :: f_rec :: base ∧
        f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400fd3 ∧
        u.regValue .rsp = spNew ∧ u.regValue .rdi = 0x44e040 ∧ u.regValue .rdx = 4 →
        LoadPrologueState base (h ++ [⟨s, .run i, u, es⟩]) u) :
      SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
    obtain ⟨esNil, selU, holds, ext, hst⟩ := mem_row_step row m sel hpc step
    subst esNil
    obtain ⟨v0, hw0⟩ := hwr (attemptState s i.bits)
    have kp := kp_reg_mem holds 4 hw0
    have spU : u.regValue .rsp = spNew := by
      have w1 : u.regValue .rsp = s.regValue .rsp - 8 := by
        have h1 := holds.writes; rw [hw0] at h1; exact h1.1
      rw [w1, hsp, hsub]
    have away : ∀ q ∈ pid1Stores s i, q.1 < 0x451040 := by
      intro q hq; rw [hst, hw0] at hq
      have hreg : writeBytes ⟨(Operand.reg 4 : Operand 64), (attemptState s i.bits).regValue .rsp - 8⟩ = [] := rfl
      simp only [List.flatMap_cons, List.flatMap_nil, hreg, List.nil_append, List.append_nil] at hq
      have hsp' : (attemptState s i.bits).regValue .rsp - 8 = spNew := by change s.regValue .rsp - 8 = spNew; rw [hsp, hsub]
      rw [hsp'] at hq
      have hrng := writeBytes_mem_range' (by omega) q hq; omega
    have ripU : u.RIP = row.pc + BitVec.ofNat 64 row.bytes.length := holds.rip.trans (hrip _)
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_applyByteStores_away m sel mU selU ext keyAt (fun q hq => .inl (away q hq)))
      (bytesAt_applyByteStores_away m sel mU selU ext bodyAt (fun q hq => .inl (by have := away q hq; omega)))
      (mon.snoc_silent rfl rfl (by rw [ext])) (ripU ▸ hnext)
      (stNext ⟨(keep_stk (hpc ▸ keeps)).trans stk, phCont, recCont, spU,
        (kp 7 (by decide)).trans hdi, (kp 2 (by decide)).trans hdx⟩)
  simp only [LoadProloguePCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x400fb8: mov $0x44e040, %rdi
    rw [LoadPrologueState, hpc] at st
    obtain ⟨esNil, _, _, holds, ext⟩ := LoadOp.step m sel 0x400fb8 (.movR64Imm32 0x48 0xc7 0x44e040) check_pro0 hpc trivial step
    have extEq : u.external = s.external := ext
    have selU : Control.selected u := ⟨by rw [extEq]; exact sel.1, by rw [extEq]; exact sel.2⟩
    have kp := kp_reg holds 7 rfl
    have ripU : u.RIP = 0x400fbf := holds.rip
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_of_ext extEq keyAt) (bytesAt_of_ext extEq bodyAt)
      (mon.snoc_silent rfl esNil (by rw [extEq])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        by rw [show u.regValue .rsp = s.regValue .rsp from kp 4 (by decide)]; exact st.2, holds.writes⟩)
  · -- 0x400fbf: mov $0x44e008, %rsi
    rw [LoadPrologueState, hpc] at st
    obtain ⟨esNil, _, _, holds, ext⟩ := LoadOp.step m sel 0x400fbf (.movR64Imm32 0x48 0xc6 0x44e008) check_pro1 hpc trivial step
    have extEq : u.external = s.external := ext
    have selU : Control.selected u := ⟨by rw [extEq]; exact sel.1, by rw [extEq]; exact sel.2⟩
    have kp := kp_reg holds 6 rfl
    have ripU : u.RIP = 0x400fc6 := holds.rip
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_of_ext extEq keyAt) (bytesAt_of_ext extEq bodyAt)
      (mon.snoc_silent rfl esNil (by rw [extEq])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        by rw [show u.regValue .rsp = s.regValue .rsp from kp 4 (by decide)]; exact st.2.1,
        (kp 7 (by decide)).trans st.2.2⟩)
  · -- 0x400fc6: mov $4, %edx
    rw [LoadPrologueState, hpc] at st
    obtain ⟨esNil, _, _, holds, ext⟩ := LoadOp.step m sel 0x400fc6 (.movR32Imm32 0xba 0x4) check_pro2 hpc trivial step
    have extEq : u.external = s.external := ext
    have selU : Control.selected u := ⟨by rw [extEq]; exact sel.1, by rw [extEq]; exact sel.2⟩
    have kp := kp_reg holds 2 rfl
    have ripU : u.RIP = 0x400fcb := holds.rip
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_of_ext extEq keyAt) (bytesAt_of_ext extEq bodyAt)
      (mon.snoc_silent rfl esNil (by rw [extEq])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        by rw [show u.regValue .rsp = s.regValue .rsp from kp 4 (by decide)]; exact st.2.1,
        (kp 7 (by decide)).trans st.2.2, holds.writes⟩)
  · -- 0x400fcb: mov %r14, %rcx
    rw [LoadPrologueState, hpc] at st
    obtain ⟨esNil, _, _, holds, ext⟩ := LoadOp.step m sel 0x400fcb (.movR64R64 0x4c 0xf1) check_pro3 hpc trivial step
    have extEq : u.external = s.external := ext
    have selU : Control.selected u := ⟨by rw [extEq]; exact sel.1, by rw [extEq]; exact sel.2⟩
    have kp := kp_reg holds 1 rfl
    have ripU : u.RIP = 0x400fce := holds.rip
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_of_ext extEq keyAt) (bytesAt_of_ext extEq bodyAt)
      (mon.snoc_silent rfl esNil (by rw [extEq])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        by rw [show u.regValue .rsp = s.regValue .rsp from kp 4 (by decide)]; exact st.2.1,
        (kp 7 (by decide)).trans st.2.2.1, (kp 2 (by decide)).trans st.2.2.2⟩)
  · -- 0x400fce: call 0x400014
    rw [LoadPrologueState, hpc] at st
    obtain ⟨stk, hspLo, hdi, hdx⟩ := st
    obtain ⟨esNil, selU, ripU, spU, _, kp, ext, stkU⟩ :=
      direct_call_with_slot (dest := 0x400014) m sel (by rw [hpc]; decide +kernel) (by rw [hpc]; decide +kernel) step
    subst esNil
    have hspU : u.regValue .rsp = 0x44bf98 := by rw [spU, hspLo]; decide
    have away : ∀ q ∈ writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add s.RIP 5⟩,
        q.1 < 0x451040 := by
      intro q hq
      rw [hspLo] at hq
      have hrng := writeBytes_mem_range' (by decide) q hq
      exact Nat.lt_of_lt_of_le hrng.2 (by decide)
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_applyByteStores_away m sel mU selU ext keyAt (fun q hq => .inl (away q hq)))
      (bytesAt_applyByteStores_away m sel mU selU ext bodyAt (fun q hq => .inl (Nat.lt_trans (away q hq) (by decide))))
      (mon.snoc_silent rfl rfl (by rw [ext])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨_, stk ▸ stkU, by simp [CallFrame.continuation, hpc], hspU,
        (kp 7 (by decide)).trans hdi, (kp 2 (by decide)).trans hdx⟩)
  · -- 0x400014: push %r12
    rw [LoadPrologueState, hpc] at st
    obtain ⟨f_rec, stk, recCont, hspLo, hdi, hdx⟩ := st
    obtain ⟨esNil, selU, holds, ext, hst⟩ := mem_row_step ReqEndRows.row400014 m sel hpc step
    subst esNil
    have kp := kp_reg_mem holds 4 rfl
    have away : ∀ q ∈ pid1Stores s i, q.1 < 0x451040 := by
      intro q hq; rw [hst] at hq
      simp only [ReqEndRows.row400014, GateEffectSite.ofModels, pushR64Effect, pushEffect,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      have hreg : writeBytes ⟨(Operand.reg 4 : Operand 64), pushAddr (attemptState s i.bits)⟩ = [] := rfl
      rw [hreg, List.nil_append] at hq
      have hpa : pushAddr (attemptState s i.bits) = s.regValue .rsp - 8 := rfl
      rw [hpa, hspLo] at hq
      have hrng := writeBytes_mem_range' (by decide) q hq
      exact Nat.lt_of_lt_of_le hrng.2 (by decide)
    have ripU : u.RIP = 0x400016 := holds.rip
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_applyByteStores_away m sel mU selU ext keyAt (fun q hq => .inl (away q hq)))
      (bytesAt_applyByteStores_away m sel mU selU ext bodyAt (fun q hq => .inl (Nat.lt_trans (away q hq) (by decide))))
      (mon.snoc_silent rfl rfl (by rw [ext])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk, recCont,
        (kp 7 (by decide)).trans hdi, (kp 2 (by decide)).trans hdx⟩)
  · -- 0x400016: mov %rsp, %r12
    rw [LoadPrologueState, hpc] at st
    obtain ⟨f_rec, stk, recCont, hdi, hdx⟩ := st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row400016 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 12 rfl
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_of_ext ext keyAt) (bytesAt_of_ext ext bodyAt)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk, recCont,
        (kp 7 (by decide)).trans hdi, (kp 2 (by decide)).trans hdx⟩)
  · -- 0x400019: lea 0x47fe0(%rip), %rsp
    rw [LoadPrologueState, hpc] at st
    obtain ⟨f_rec, stk, recCont, hdi, hdx⟩ := st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row400019 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 4 rfl
    have spU : u.regValue .rsp = 0x448000 := by
      have hw : u.regValue .rsp = (0x400019 + 7) + (Img.place_f_400014.rel32 Img.Fn.f_400014.code 0).signExtend 64 := holds.writes
      rw [hw]; decide +kernel
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_of_ext ext keyAt) (bytesAt_of_ext ext bodyAt)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk, recCont,
        spU, (kp 7 (by decide)).trans hdi, (kp 2 (by decide)).trans hdx⟩)
  · -- 0x400020: call 0x4011a0
    rw [LoadPrologueState, hpc] at st
    obtain ⟨f_rec, stk, recCont, hsp, hdi, hdx⟩ := st
    obtain ⟨esNil, selU, ripU, spU, _, kp, ext, stkU⟩ :=
      direct_call_with_slot (dest := 0x4011a0) m sel (by rw [hpc]; decide +kernel) (by rw [hpc]; decide +kernel) step
    subst esNil
    have away : ∀ q ∈ writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add s.RIP 5⟩,
        q.1 < 0x451040 := by
      intro q hq; rw [hsp] at hq
      have hrng := writeBytes_mem_range' (by decide) q hq
      exact Nat.lt_of_lt_of_le hrng.2 (by decide)
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_applyByteStores_away m sel mU selU ext keyAt (fun q hq => .inl (away q hq)))
      (bytesAt_applyByteStores_away m sel mU selU ext bodyAt (fun q hq => .inl (by have := away q hq; omega)))
      (mon.snoc_silent rfl rfl (by rw [ext])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨_, f_rec, stk ▸ stkU, by simp [CallFrame.continuation, hpc], recCont,
        by rw [spU, hsp]; decide, (kp 7 (by decide)).trans hdi, (kp 2 (by decide)).trans hdx⟩)
  · -- 0x4011a0..0x4011a9: 6 callee-saved pushes
    rw [LoadPrologueState, hpc] at st; obtain ⟨fp, fr, stk, phC, rcC, hsp, hdi, hdx⟩ := st
    exact pushFrameStep ReqEndRows.row4011a0 0x447ff8 0x447ff0 hpc hsp (by decide) (by decide) (by decide)
      (fun _ => ⟨_, rfl⟩) (fun _ => rfl) (by decide +kernel) fp fr stk phC rcC hdi hdx
      (fun h' => by have r : u.RIP = 0x4011a1 := (mem_row_step ReqEndRows.row4011a0 m sel hpc step).2.2.1.rip; rw [LoadPrologueState, r]; exact ⟨fp, fr, h'⟩)
  · rw [LoadPrologueState, hpc] at st; obtain ⟨fp, fr, stk, phC, rcC, hsp, hdi, hdx⟩ := st
    exact pushFrameStep ReqEndRows.row4011a1 0x447ff0 0x447fe8 hpc hsp (by decide) (by decide) (by decide)
      (fun _ => ⟨_, rfl⟩) (fun _ => rfl) (by decide +kernel) fp fr stk phC rcC hdi hdx
      (fun h' => by have r : u.RIP = 0x4011a3 := (mem_row_step ReqEndRows.row4011a1 m sel hpc step).2.2.1.rip; rw [LoadPrologueState, r]; exact ⟨fp, fr, h'⟩)
  · rw [LoadPrologueState, hpc] at st; obtain ⟨fp, fr, stk, phC, rcC, hsp, hdi, hdx⟩ := st
    exact pushFrameStep ReqEndRows.row4011a3 0x447fe8 0x447fe0 hpc hsp (by decide) (by decide) (by decide)
      (fun _ => ⟨_, rfl⟩) (fun _ => rfl) (by decide +kernel) fp fr stk phC rcC hdi hdx
      (fun h' => by have r : u.RIP = 0x4011a5 := (mem_row_step ReqEndRows.row4011a3 m sel hpc step).2.2.1.rip; rw [LoadPrologueState, r]; exact ⟨fp, fr, h'⟩)
  · rw [LoadPrologueState, hpc] at st; obtain ⟨fp, fr, stk, phC, rcC, hsp, hdi, hdx⟩ := st
    exact pushFrameStep ReqEndRows.row4011a5 0x447fe0 0x447fd8 hpc hsp (by decide) (by decide) (by decide)
      (fun _ => ⟨_, rfl⟩) (fun _ => rfl) (by decide +kernel) fp fr stk phC rcC hdi hdx
      (fun h' => by have r : u.RIP = 0x4011a7 := (mem_row_step ReqEndRows.row4011a5 m sel hpc step).2.2.1.rip; rw [LoadPrologueState, r]; exact ⟨fp, fr, h'⟩)
  · rw [LoadPrologueState, hpc] at st; obtain ⟨fp, fr, stk, phC, rcC, hsp, hdi, hdx⟩ := st
    exact pushFrameStep ReqEndRows.row4011a7 0x447fd8 0x447fd0 hpc hsp (by decide) (by decide) (by decide)
      (fun _ => ⟨_, rfl⟩) (fun _ => rfl) (by decide +kernel) fp fr stk phC rcC hdi hdx
      (fun h' => by have r : u.RIP = 0x4011a9 := (mem_row_step ReqEndRows.row4011a7 m sel hpc step).2.2.1.rip; rw [LoadPrologueState, r]; exact ⟨fp, fr, h'⟩)
  · rw [LoadPrologueState, hpc] at st; obtain ⟨fp, fr, stk, phC, rcC, hsp, hdi, hdx⟩ := st
    exact pushFrameStep ReqEndRows.row4011a9 0x447fd0 0x447fc8 hpc hsp (by decide) (by decide) (by decide)
      (fun _ => ⟨_, rfl⟩) (fun _ => rfl) (by decide +kernel) fp fr stk phC rcC hdi hdx
      (fun h' => by have r : u.RIP = 0x4011aa := (mem_row_step ReqEndRows.row4011a9 m sel hpc step).2.2.1.rip; rw [LoadPrologueState, r]; exact ⟨fp, fr, h'⟩)
  · -- 0x4011aa: sub $0x5f8, %rsp
    rw [LoadPrologueState, hpc] at st; obtain ⟨fp, fr, stk, phC, rcC, hsp, hdi, hdx⟩ := st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row4011aa (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 4 rfl
    have spU : u.regValue .rsp = 0x4479d0 := by
      have hw : u.regValue .rsp = s.regValue .rsp - (0x5f8 : BitVec 32).signExtend 64 := holds.writes
      rw [hw, hsp]; decide
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_of_ext ext keyAt) (bytesAt_of_ext ext bodyAt)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨fp, fr, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phC, rcC, spU, (kp 7 (by decide)).trans hdi, (kp 2 (by decide)).trans hdx⟩)
  · -- 0x4011b1: mov %rdi, %rbx
    rw [LoadPrologueState, hpc] at st; obtain ⟨fp, fr, stk, phC, rcC, hsp, hdi, hdx⟩ := st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row4011b1 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 3 rfl
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_of_ext ext keyAt) (bytesAt_of_ext ext bodyAt)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨fp, fr, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phC, rcC, (kp 4 (by decide)).trans hsp, holds.writes.trans hdi, (kp 2 (by decide)).trans hdx⟩)
  · -- 0x4011b4: lea -1(%rdx), %eax -> rax = 3
    rw [LoadPrologueState, hpc] at st; obtain ⟨fp, fr, stk, phC, rcC, hsp, hbx, hdx⟩ := st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row4011b4 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 0 rfl
    have axU : u.regValue .rax = 3 := by
      have hw : u.regValue .rax = ((s.regValue .rdx + (0xff : BitVec 8).signExtend 64).setWidth 32).setWidth 64 := holds.writes
      rw [hw, hdx]; decide
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_of_ext ext keyAt) (bytesAt_of_ext ext bodyAt)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨fp, fr, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phC, rcC, (kp 4 (by decide)).trans hsp, (kp 3 (by decide)).trans hbx, axU⟩)
  · -- 0x4011b7: cmp $5, %eax -> CF = true, condHolds 7 = false
    rw [LoadPrologueState, hpc] at st; obtain ⟨fp, fr, stk, phC, rcC, hsp, hbx, hax⟩ := st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row4011b7 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have flg : condHolds 7 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (!((StatusFlags.ofRFLAGS u.RFLAGS).CF || (StatusFlags.ofRFLAGS u.RFLAGS).ZF)) = false
      have hcf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
          decide (((s.regValue .rax).setWidth 32).toNat < ((5 : BitVec 8).signExtend 32).toNat) := holds.flags.1
      rw [hcf, hax]; simp
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_of_ext ext keyAt) (bytesAt_of_ext ext bodyAt)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [LoadPrologueState, ripU]; exact ⟨fp, fr, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phC, rcC, (kp 4).trans hsp, (kp 3).trans hbx, (kp 0).trans hax, flg⟩)
  · -- 0x4011ba: ja 0x4012ad (not taken!)
    rw [LoadPrologueState, hpc] at st; obtain ⟨fp, fr, stk, phC, rcC, hsp, hbx, hax, hflg⟩ := st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x4011ba) (f := .jcc32 7 0x000000ed)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [hflg] at dest; simp only [Bool.false_eq_true, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact .prologue d (solo_of_selected invU selU noChildU) noChildU
      (bytesAt_of_ext ext keyAt) (bytesAt_of_ext ext bodyAt)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [dest]; decide)
      (by rw [LoadPrologueState, dest]; exact ⟨fp, fr, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phC, rcC, (kp .rsp).trans hsp, (kp .rbx).trans hbx, (kp .rax).trans hax⟩)
  · -- 0x4011c0: jmpq *0x407078(,%rax,8) -> 0x401dc5!
    rw [LoadPrologueState, hpc] at st; obtain ⟨fp, fr, stk, phC, rcC, hsp, hbx, hax⟩ := st
    obtain ⟨esNil, selU, ripU, ext, kp⟩ := load_indirect_step inv sel hpc hax step
    exact .dispatch d (solo_of_selected invU selU noChildU) noChildU fp fr
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phC rcC
      ((kp 3).trans hbx) ((kp 4).trans hsp)
      (bytesAt_of_ext ext keyAt) (bytesAt_of_ext ext bodyAt)
      (mon.snoc_silent rfl esNil (by rw [ext])) (.inl ripU)

private theorem step_dispatch {base h s w i u es w' d f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0)
    (keyAt : bytesAt s 0x451040 d.key) (bodyAt : bytesAt s 0x4510c0 d.body)
    (mon : LoadMonPhase d h)
    (atPC : s.RIP = 0x401dc5 ∨ (s.RIP = 0x401dcc ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).ZF = decide (d.body.data[0]? = some 4))) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  rcases atPC with hpc | ⟨hpc, hzf⟩
  · -- 0x401dc5: cmpb $4, 0x3080(%rbx)
    have haddr : (AddrMode.base 3 (.d32 0x3080)).addr s (0x401dc5 + BitVec.ofNat 64 (3 + (AddrMode.base 3 (.d32 0x3080)).tail.length)) = 0x4510c0 := by
      change s.regValue .rbx + (0x3080 : BitVec 32).signExtend 64 = 0x4510c0; rw [rbx]; decide
    have hmemOk : 0x408000 ≤ ((AddrMode.base 3 (.d32 0x3080)).addr s (0x401dc5 + BitVec.ofNat 64 (3 + (AddrMode.base 3 (.d32 0x3080)).tail.length))).toNat ∧
        ((AddrMode.base 3 (.d32 0x3080)).addr s (0x401dc5 + BitVec.ofNat 64 (3 + (AddrMode.base 3 (.d32 0x3080)).tail.length))).toNat + 1 ≤ 0x554728 := by
      rw [haddr]; decide
    obtain ⟨esNil, _, _, holds, ext⟩ := LoadOp.step m sel 0x401dc5 (.cmpM8Imm8 (.base 3 (.d32 0x3080)) 4)
      check_disp hpc hmemOk step
    have extEq : u.external = s.external := ext
    have selU : Control.selected u := ⟨by rw [extEq]; exact sel.1, by rw [extEq]; exact sel.2⟩
    have kp := kp_nil holds rfl
    have ripU : u.RIP = 0x401dcc := holds.rip
    have h0lt : 0 < d.body.size := by rw [d.bodySize]; decide
    have hgb0 := gateByte_of_bytesAt bodyAt 0 h0lt
    have hload0 : memLoad s.external 0x4510c0 8 = (d.body.data[0]'h0lt).toBitVec := by
      have actual := weights_bss_word_byte m sel 0x4510c0 (memLoad s.external 0x4510c0 8) rfl 0 (by decide) (by decide) (by decide)
      have eq := Option.some.inj (actual.symm.trans (by simpa using hgb0))
      apply BitVec.eq_of_toNat_eq
      have h1 : (storedByte (memLoad s.external 0x4510c0 8) 0).toNat = (memLoad s.external 0x4510c0 8).toNat := by
        simp [storedByte]
      rw [← h1, eq]; rfl
    have hzfU : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = decide (d.body.data[0]? = some 4) := by
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          (memLoad s.external ((AddrMode.base 3 (.d32 0x3080)).addr s (0x401dc5 + 7)) 8 - (4 : BitVec 8) == 0) :=
        holds.flags.2.2.2.1
      have ha7 : (AddrMode.base 3 (.d32 0x3080)).addr s (0x401dc5 + 7) = 0x4510c0 := haddr
      rw [zf, ha7, hload0, Array.getElem?_eq_getElem h0lt]
      cases hb : (d.body.data[0]'h0lt == 4)
      · have hne : d.body.data[0]'h0lt ≠ 4 := beq_eq_false_iff_ne.mp hb
        have hbvNe : (d.body.data[0]'h0lt).toBitVec - (4 : BitVec 8) ≠ 0 := fun h0 => by
          have := congrArg (· + (4 : BitVec 8)) h0
          simp only [BitVec.sub_add_cancel] at this
          exact hne (UInt8.eq_of_toBitVec_eq this)
        simp [hne]; exact hbvNe
      · have heq : d.body.data[0]'h0lt = 4 := beq_iff_eq.mp hb
        simp [heq]
    exact .dispatch d (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3).trans rbx) ((kp 4).trans rsp)
      (bytesAt_of_ext extEq keyAt) (bytesAt_of_ext extEq bodyAt)
      (mon.snoc_silent rfl esNil (by rw [extEq])) (.inr ⟨ripU, hzfU⟩)
  · -- 0x401dcc: jne 0x402973
    obtain ⟨esNil, selU, ext, _, kp, ripU⟩ := loadJump_step (pc := 0x401dcc) (jf := .jcc32 5 0xba1)
      (by simp [loadJumps]) m sel hpc step
    have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_phase :: f_rec :: base :=
      (keep_stk (by rw [hpc]; decide +kernel)).trans stk
    have rbxU : u.regValue .rbx = 0x44e040 := (kp 3).trans rbx
    have rspU : u.regValue .rsp = 0x4479d0 := (kp 4).trans rsp
    by_cases htag : d.body.data[0]? = some 4
    · have hcond : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
        change (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = false; rw [hzf, decide_eq_true htag]; rfl
      have hdest : u.RIP = 0x401dd2 := by unfold jumpNextPC at ripU; dsimp only at ripU; rw [hcond] at ripU; exact ripU.trans (by decide)
      let env0 : LoadEnv := ⟨d.key, d.body, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty⟩
      have hok0 : EnvOk d 0 env0 := ⟨rfl, rfl, htag,
        fun p => by omega, fun p => by omega, fun p => by omega, fun p => by omega,
        fun p => by omega, fun p => by omega, fun p => by omega, fun p => by omega,
        fun p => by omega, fun p => by omega, fun p => by omega, fun p => by omega, fun p => by omega⟩
      have hm0 : stageMem0.Holds env0 u := by
        unfold stageMem0; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        exact symMem_append_holds
          (symRange_holds (fun k hk => by simpa using symMem_buf_of_bytesAt (env := env0) (id := .key) (bytesAt_of_ext ext keyAt) k (by change k < d.key.size; rw [d.keySize]; omega)))
          (symRange_holds (fun k hk => by simpa using symMem_buf_of_bytesAt (env := env0) (id := .body) (bytesAt_of_ext ext bodyAt) k (by change k < d.body.size; rw [d.bodySize]; omega)))
      have hr0 : stageRegs0.Holds env0 u := by
        intro r
        have h16 : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
                   r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 := by omega
        rcases h16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp only [h, stageRegs0, SymRegs.get, SymReg.Holds]
        all_goals first | trivial | exact rbxU | exact rspU
      exact enter_happyBlock 0 (solo_of_selected invU selU noChildU) noChildU stkU phCont recCont
        (mon.snoc_silent rfl esNil (by rw [ext])) hok0 hm0 hr0 hdest
    · have hcond : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by
        change (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = true; rw [hzf, decide_eq_false htag]; rfl
      have hdest : u.RIP = 0x402973 := by unfold jumpNextPC at ripU; dsimp only at ripU; rw [hcond] at ripU; exact ripU.trans (by decide)
      have hrF : fblk2973.initSt.regs.Holds dummyEnv u := by
        intro r
        have h16 : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
                   r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 := by omega
        rcases h16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp only [h, fblk2973, SymRegs.get, SymReg.Holds]
        all_goals first | trivial | exact rbxU | exact rspU
      exact .failBlock .f2973 0 (solo_of_selected invU selU noChildU) noChildU f_phase f_rec stkU phCont recCont
        (reject_of_openLoad (mon.snoc_silent rfl esNil (by rw [ext])) (openLoad_of_bad_tag d htag))
        (SymBlock.enter LoadFailId.f2973.check LoadFailId.f2973.ne hdest ⟨hrF, (fun _ h => by cases h), (fun _ h => by cases h)⟩)

/-! ### Step 2: `happyBlock`, `happyAfter`, `happyMemcpy`, and `happyCrypto` -/

private theorem step_happyBlock {base h s w i u es w' d env} {k : Fin 37} {idx s0 f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (mon : LoadMonPhase d h) (hok : EnvOk d (happyStageIn k) env)
    (hprev : (stageMemOf (happyStageIn k)).Holds env s0)
    (hout : ∀ a, outsideBounds (happyBlk k).writeBounds a → Control.gateByte s a = Control.gateByte s0 a)
    (hat : (happyBlk k).At env s idx) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨esNil, selU, nsmEq, stkEq, houtStep, hnext⟩ :=
    SymBlock.step (happyBlk_check k) inv.endpoint.refined.machine sel hat step
  have houtU : ∀ a, outsideBounds (happyBlk k).writeBounds a → Control.gateByte u a = Control.gateByte s0 a :=
    fun a ha => (houtStep a ha).trans (hout a ha)
  have monU := mon.snoc_silent (e := ⟨s, .run i, u, es⟩) rfl esNil nsmEq
  have stkU := stkEq.trans stk
  rcases hnext with hat' | ⟨hrip, hend⟩
  · exact .happyBlock d env k (idx + 1) s0 (solo_of_selected invU selU noChildU) noChildU
      f_phase f_rec stkU phCont recCont monU hok hprev houtU hat'
  · exact .happyAfter d env k (solo_of_selected invU selU noChildU) noChildU
      f_phase f_rec stkU phCont recCont monU (envOk_advance_block k hok)
      (SymMem.Holds.of_blockCarry (happyBlk_out_mem k) hprev hend.2.1 houtU)
      (SymRegs.Holds.of_subsumes (happyBlk_out_regs k) hend.1)
      hend.2.2 hrip

private theorem happy_jump_next {base h s w i u es w' d env f_phase f_rec}
    (k kNext : Fin 37) (jf : JumpForm)
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (mon : LoadMonPhase d h) (hok : EnvOk d (happyStageOut k) env)
    (hmem : (stageMemOf (happyStageOut k)).Holds env s)
    (hregs : (stageRegsOf (happyStageOut k)).Holds env s)
    (hzf : zfHolds s (happyBlk k).endSt.zf)
    (atPC : s.RIP = BitVec.ofNat 64 (happyBlk k).endPC)
    (hstage : happyStageOut k = happyStageIn kNext)
    (hjm : (BitVec.ofNat 64 (happyBlk k).endPC, jf) ∈ loadJumps)
    (hkeeps : gateKeepsFrames (BitVec.ofNat 64 (happyBlk k).endPC).toNat = true)
    (htarget : ∀ fl : StatusFlags, (∀ b, (happyBlk k).endSt.zf = some b → fl.ZF = b) →
      jumpNextPC (BitVec.ofNat 64 (happyBlk k).endPC) fl jf = BitVec.ofNat 64 (happyBlk kNext).startPC) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨esNil, selU, ext, _, kp, ripU⟩ := loadJump_step hjm inv.endpoint.refined.machine sel atPC step
  have hdest : u.RIP = BitVec.ofNat 64 (happyBlk kNext).startPC := ripU.trans (htarget _ hzf)
  have hmU : (stageMemOf (happyStageOut k)).Holds env u :=
    fun p hp => (hmem p hp).of_gateByte_eq (by simp [Control.gateByte, ext])
  have hrU : (stageRegsOf (happyStageOut k)).Holds env u := by
    intro r
    have hg : u.GPR[r.val] = s.GPR[r.val] := by
      have h := kp (BitVec.ofNat 5 r.val)
      have hidx : (gprIndex (BitVec.ofNat 5 r.val)).val = r.val := by
        have hlt := r.isLt
        have : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
               r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 := by omega
        rcases this with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
          (rw [hr]; decide)
      simpa [hidx] using h
    have h0 := hregs r; rwa [hg]
  exact enter_happyBlock kNext (solo_of_selected invU selU noChildU) noChildU
    ((keep_stk (atPC ▸ hkeeps)).trans stk) phCont recCont
    (mon.snoc_silent rfl esNil (by rw [ext])) (hstage ▸ hok) (hstage ▸ hmU) (hstage ▸ hrU) hdest

private theorem enter_happyMemcpy {base h s w i u es w' d env} (mc : LoadMemcpyId)
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    {f_phase f_rec} (_stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (mon : LoadMonPhase d h) (hok : EnvOk d mc.stageIn env)
    (hmem : (stageMemOf mc.stageIn).Holds env s) (hregs : (stageRegsOf mc.stageIn).Holds env s)
    (hcallRsp : s.regValue .rsp = 0x4479d0)
    (esNil : es = []) (selU : Control.selected u) (ripU : u.RIP = 0x4067f0)
    (spU : u.regValue .rsp = 0x4479c8) (slotU : memLoad u.external 0x4479c8 64 = mc.retPC)
    (kp : ∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem 0x4479c8 : Operand 64), mc.retPC⟩)})
    (f_mc : CallFrame) (stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_mc :: f_phase :: f_rec :: base)
    (hrdi : u.regValue .rdi = BitVec.ofNat 64 mc.dst)
    (hrsi : u.regValue .rsi = BitVec.ofNat 64 mc.src)
    (hrdx : u.regValue .rdx = 65) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have mU := invU.endpoint.refined.machine
  have hmU : (stageMemOf mc.stageIn).Holds env u := by
    have hge := List.all_eq_true.mp (memcpy_mem_ge mc)
    intro p hp
    have hpGe : 0x4479d0 ≤ p.1 := of_decide_eq_true (hge p hp)
    have hgb : Control.gateByte u p.1 = Control.gateByte s p.1 :=
      gateByte_applyByteStores_outside m sel ext (fun q hq => by
        have hrng := writeBytes_mem_range' (by decide) q hq
        have h44 : (0x4479c8 : BitVec 64).toNat = 0x4479c8 := rfl; rw [h44] at hrng; omega)
    exact (hmem p hp).of_gateByte_eq hgb
  let r0 := loadMemcpyEntry mc.src mc.dst 65 (u.regValue .rax) (u.regValue .rcx) (u.regValue .r8)
  have hmat : r0.Matches u := by
    refine ⟨ripU, ?_, fun h => by cases h⟩
    unfold MemcpyRegs.read r0 loadMemcpyEntry
    dsimp only
    rw [hrdx, hrsi, hrdi]; rfl
  have hbnd : memcpyBounded mc.dst 65 40 r0 = true := by
    have h1 := memcpyBounded_indep mc.dst 65 mc.src (u.regValue .rax) (u.regValue .rcx) (u.regValue .r8) 33
    change memcpyBounded mc.dst 65 (33 + 7) r0 = true
    rw [h1]
    exact List.all_eq_true.mp loadMemcpySites_bounded (mc.src, mc.dst) (by cases mc <;> decide)
  have hslot : ∀ j < 8, Control.gateByte u (0x4479c8 + j) = some (storedByte mc.retPC j) :=
    fun j hj => weights_bss_word_byte mU selU 0x4479c8 mc.retPC slotU j hj (by change 0x408000 ≤ 0x4479c8 + j; omega) (by change 0x4479c8 + j < 0x554728; omega)
  have hcal : ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue g = s.regValue g := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact kp 3 (by decide)
    · exact kp 5 (by decide)
    · exact kp 12 (by decide)
    · exact kp 13 (by decide)
    · exact kp 14 (by decide)
    · exact kp 15 (by decide)
  exact .happyMemcpy d env mc 40 r0 r0 s u (solo_of_selected invU selU noChildU) noChildU
    f_mc f_phase f_rec stkU phCont recCont (mon.snoc_silent rfl esNil (by rw [ext])) hok
    ⟨u.regValue .rax, u.regValue .rcx, u.regValue .r8, rfl⟩ hmU hregs hcallRsp hslot spU hcal
    hmat hbnd (fun _ _ h => h)

private theorem step_happyMemcpy {base h s w i u es w' d env} {mc : LoadMemcpyId} {rem r0 r sCall s0 f_mc f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (solo : Solo pid1 s) (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_mc :: f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (mon : LoadMonPhase d h) (hok : EnvOk d mc.stageIn env)
    (r0Eq : ∃ ax cx r8, r0 = loadMemcpyEntry mc.src mc.dst 65 ax cx r8)
    (hprev : (stageMemOf mc.stageIn).Holds env s0)
    (hprevRegs : (stageRegsOf mc.stageIn).Holds env sCall)
    (hcallRsp : sCall.regValue .rsp = 0x4479d0)
    (slot0 : ∀ j < 8, Control.gateByte s0 (0x4479c8 + j) = some (storedByte mc.retPC j))
    (hrsp : s.regValue .rsp = 0x4479c8)
    (hcal : ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], s.regValue g = sCall.regValue g)
    (mat : r.Matches s) (hbnd : memcpyBounded mc.dst 65 rem r = true)
    (horig : ∀ a v, Control.gateByte s0 (Memcpy.origin 40 r0 a) = some v →
      Control.gateByte s (Memcpy.origin rem r a) = some v) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  by_cases hret : r.op = .ret
  · have atRetPC : s.RIP = 0x40681e := by simpa [hret, Memcpy.Instruction.pc] using mat.1
    obtain ⟨esNil, selU, ripU, spU, ext, kp, stkU⟩ := memcpy_ret_step m sel atRetPC step
    have horigAtRet : ∀ a, Memcpy.origin rem r a = a := fun a => by
      cases rem with
      | zero => rfl
      | succ k => simp [Memcpy.origin, hret]
    obtain ⟨ax, cx, r8, rfl⟩ := r0Eq
    have horig0Eq : ∀ a, Memcpy.origin 40 (loadMemcpyEntry mc.src mc.dst 65 ax cx r8) a =
        Memcpy.origin 40 (loadMemcpyEntry mc.src mc.dst 65 0 0 0) a :=
      fun a => memcpyOrigin_indep mc.dst 65 mc.src ax cx r8 33 a
    have hbnd0 : memcpyBounded mc.dst 65 40 (loadMemcpyEntry mc.src mc.dst 65 0 0 0) = true :=
      List.all_eq_true.mp loadMemcpySites_bounded (mc.src, mc.dst) (by cases mc <;> decide)
    have hslotS : memLoad s.external 0x4479c8 64 = mc.retPC := by
      apply memLoad_of_gateBytes' m sel (by decide) (by decide) (by decide)
      intro j hj
      have hout : 0x4479c8 + j < mc.dst ∨ mc.dst + 65 ≤ 0x4479c8 + j :=
        .inl (by cases mc <;> dsimp only [LoadMemcpyId.dst] <;> omega)
      have ho0 : Memcpy.origin 40 (loadMemcpyEntry mc.src mc.dst 65 ax cx r8) (0x4479c8 + j) = 0x4479c8 + j :=
        (horig0Eq _).trans (memcpy_origin_outside 40 _ hbnd0 _ hout)
      have h1 := horig (0x4479c8 + j) (storedByte mc.retPC j) (ho0.symm ▸ slot0 j hj)
      rwa [horigAtRet] at h1
    have hripEq : u.RIP = mc.retPC := ripU.trans (by rw [hrsp]; exact hslotS)
    have hmemU : (stageMemOf mc.stageOut).Holds env u := by
      apply memcpy_finish_mem (by cases mc <;> decide) (memcpy_carry_mem mc) hprev (memcpy_src_sub mc)
      intro a v hv
      have h1 := horig a v ((horig0Eq a).symm ▸ hv)
      rw [horigAtRet] at h1
      simpa only [Control.gateByte, ext] using h1
    have hcalU : ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue g = sCall.regValue g := by
      intro g hg
      have h1 : u.regValue g = s.regValue g := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · exact kp 3 (by decide)
        · exact kp 5 (by decide)
        · exact kp 12 (by decide)
        · exact kp 13 (by decide)
        · exact kp 14 (by decide)
        · exact kp 15 (by decide)
      exact h1.trans (hcal g hg)
    have hregsU : (stageRegsOf mc.stageOut).Holds env u :=
      SymRegs.Holds.of_calleeSaved (memcpy_carry_regs mc) hprevRegs trivial
        (by rw [spU, hrsp, hcallRsp]; decide) hcalU
    have hstEq : mc.stageOut = happyStageIn mc.nextBlk := by cases mc <;> rfl
    have hpcEq : mc.retPC = BitVec.ofNat 64 (happyBlk mc.nextBlk).startPC := by cases mc <;> decide
    exact enter_happyBlock mc.nextBlk (solo_of_selected invU selU noChildU) noChildU
      (by rw [stkU, stk]; rfl) phCont recCont (mon.snoc_silent rfl esNil (by rw [ext]))
      (hstEq ▸ envOk_advance_memcpy mc hok) (hstEq ▸ hmemU) (hstEq ▸ hregsU) (hripEq.trans hpcEq)
  · cases rem with
    | zero =>
      exfalso; cases hop : r.op with
      | ret => exact hret hop
      | plain _ | moves _ => simp [memcpyBounded, hop] at hbnd
    | succ rem' =>
      obtain ⟨esNil, soloU, matU, hbndU, hcalStep, hnsm, stkU, keepOrig⟩ :=
        memcpy_row_step m solo mat hret hbnd step
      have hrspU : u.regValue .rsp = 0x4479c8 := (hcalStep 4 (by simp)).trans hrsp
      have hcalU : ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue g = sCall.regValue g := by
        intro g hg
        have h1 : u.regValue g = s.regValue g := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hcalStep 3 (by simp)
          · exact hcalStep 5 (by simp)
          · exact hcalStep 12 (by simp)
          · exact hcalStep 13 (by simp)
          · exact hcalStep 14 (by simp)
          · exact hcalStep 15 (by simp)
        exact h1.trans (hcal g hg)
      exact .happyMemcpy d env mc rem' r0 r.next sCall s0 soloU noChildU
        f_mc f_phase f_rec (stkU.trans stk) phCont recCont
        (mon.snoc_silent rfl esNil hnsm) hok r0Eq hprev hprevRegs hcallRsp slot0 hrspU hcalU
        matU hbndU (fun a v hv => keepOrig a v (horig a v hv))

private theorem cryptoId_static (cid : LoadCryptoId) :
    cid.wrapper.text = cid.image.text ∧
    cid.targetPC.toNat = cid.wrapper.text.base + cid.wrapper.offset ∧
    ReleasePC.reached cid.targetPC.toNat = false ∧
    gateCallLength cid.callPC.toNat = some 5 ∧
    relativeBranchAt cid.callPC.toNat = some cid.targetPC ∧
    (∀ r ∈ ReleasePC.cryptoCalls, r.1 = cid.callPC.toNat → r.2.2 = cid.retPC) ∧
    (0x400000 ≤ cid.callPC.toNat ∧ cid.callPC.toNat < 0x407000) ∧
    ReleasePC.reached cid.retPC = true ∧
    cid.callPC.toNat ∈ (Crypto.operation cid.wrapper).2.sites ∧
    cid.targetPC.toNat = (Crypto.operation cid.wrapper).2.entry ∧
    cid.outLo ≤ cid.outHi := by
  cases cid <;> refine ⟨by rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide, by decide, by decide⟩

private theorem cryptoId_rsp_get4 (cid : LoadCryptoId) :
    (stageRegsOf cid.stageIn).get 4 = .const64 0x4479d0 := by
  cases cid <;> rfl

private theorem enter_happyCrypto
    {h : List Edge} (authEcdh : Crypto.SetupAt Crypto.ecdhOp h) (authPub : Crypto.SetupAt Crypto.publicOp h)
    {base s w i u es w' d env} (cid : LoadCryptoId)
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    {f_phase f_rec} (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (mon : LoadMonPhase d h) (hok : EnvOk d cid.stageIn env)
    (hmem : (stageMemOf cid.stageIn).Holds env s) (hregs : (stageRegsOf cid.stageIn).Holds env s)
    (atPC : s.RIP = cid.callPC) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have hst := cryptoId_static cid
  obtain ⟨esNil, selU, ripU, spU, kp, ext, stkU, callInfo, cCert, rC, nC, pathC, liveC⟩ :=
    crypto_call_enters hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1
      inv invU sel atPC step
  subst esNil
  have m := inv.endpoint.refined.machine
  have mU := invU.endpoint.refined.machine
  have hspBefore : s.regValue .rsp = 0x4479d0 :=
    symReg_eq_of_holds (k := 4) (by decide) hregs (cryptoId_rsp_get4 cid)
  have hspAfter : u.regValue .rsp = 0x4479c8 := by rw [spU, hspBefore]; decide
  have hcallee : ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue g = s.regValue g := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact kp 3 (by decide)
    · exact kp 5 (by decide)
    · exact kp 12 (by decide)
    · exact kp 13 (by decide)
    · exact kp 14 (by decide)
    · exact kp 15 (by decide)
  have hkeepOut : ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < cid.outLo ∨ cid.outHi ≤ a) →
      Control.gateByte u a = Control.gateByte s a := by
    intro a hlo _ _
    apply gateByte_applyByteStores_outside m sel ext
    intro q hq
    rw [hspBefore] at hq
    have hrng := writeBytes_mem_range' (by decide) q hq
    have h44 : ((0x4479d0 : BitVec 64) - 8).toNat = 0x4479c8 := rfl
    rw [h44] at hrng; omega
  have hcallOut : cid.image.output u = (cid.outLo, cid.outHi - cid.outLo) ∧
      (match cid.image with
       | .p256 => reg u .rcx = cid.outLo
       | .aesGcm => reg u .r8 = cid.outLo
       | .hkdf => (match cid.wrapper with | .extract => reg u .r9 | _ => reg u .r8) = cid.outLo) := by
    cases cid with
    | sec1 | ecdh | pub =>
      have hrcx : reg u .rcx = 0x447bb0 := reg_nat_after_call (r := .rcx) (by decide) kp hregs rfl
      have hr8  : reg u .r8  = 0x49 := reg_nat_after_call (r := .r8) (by decide) kp hregs rfl
      exact ⟨by unfold CryptoImage.output; dsimp only; exact Prod.ext hrcx hr8, hrcx⟩
    | extEae | extPsk | extInfo | extSecret =>
      have hr9 : reg u .r9 = 0x447b10 := reg_nat_after_call (r := .r9) (by decide) kp hregs rfl
      have hrip : u.RIP.toNat = 0x20001420 := by rw [ripU]; rfl
      exact ⟨by unfold CryptoImage.output; dsimp only; rw [hrip]; simp only [↓reduceIte]; exact Prod.ext hr9 rfl, hr9⟩
    | expShared =>
      have hr8 : reg u .r8 = 0x4479f0 := reg_nat_after_call (r := .r8) (by decide) kp hregs rfl
      have hr9 : reg u .r9 = 0x20 := reg_nat_after_call (r := .r9) (by decide) kp hregs rfl
      have hrip : u.RIP.toNat ≠ 0x20001420 := by rw [ripU]; decide
      exact ⟨by unfold CryptoImage.output; dsimp only; simp only [hrip, ↓reduceIte]; exact Prod.ext hr8 hr9, hr8⟩
    | expKey =>
      have hr8 : reg u .r8 = 0x4479f0 := reg_nat_after_call (r := .r8) (by decide) kp hregs rfl
      have hr9 : reg u .r9 = 0x10 := reg_nat_after_call (r := .r9) (by decide) kp hregs rfl
      have hrip : u.RIP.toNat ≠ 0x20001420 := by rw [ripU]; decide
      exact ⟨by unfold CryptoImage.output; dsimp only; simp only [hrip, ↓reduceIte]; exact Prod.ext hr8 hr9, hr8⟩
    | expNonce =>
      have hr8 : reg u .r8 = 0x4479f0 := reg_nat_after_call (r := .r8) (by decide) kp hregs rfl
      have hr9 : reg u .r9 = 0xc := reg_nat_after_call (r := .r9) (by decide) kp hregs rfl
      have hrip : u.RIP.toNat ≠ 0x20001420 := by rw [ripU]; decide
      exact ⟨by unfold CryptoImage.output; dsimp only; simp only [hrip, ↓reduceIte]; exact Prod.ext hr8 hr9, hr8⟩
    | expExp =>
      have hr8 : reg u .r8 = 0x4479f0 := reg_nat_after_call (r := .r8) (by decide) kp hregs rfl
      have hr9 : reg u .r9 = 0x20 := reg_nat_after_call (r := .r9) (by decide) kp hregs rfl
      have hrip : u.RIP.toNat ≠ 0x20001420 := by rw [ripU]; decide
      exact ⟨by unfold CryptoImage.output; dsimp only; simp only [hrip, ↓reduceIte]; exact Prod.ext hr8 hr9, hr8⟩
    | openKw =>
      have hr8 : reg u .r8 = 0x447b30 := reg_nat_after_call (r := .r8) (by decide) kp hregs rfl
      have hr9 : reg u .r9 = 0x20 := reg_nat_after_call (r := .r9) (by decide) kp hregs rfl
      have hrip : u.RIP.toNat ≠ 0x30001380 := by rw [ripU]; decide
      exact ⟨by unfold CryptoImage.output; dsimp only; simp only [hrip, ↓reduceIte, Nat.add_zero]; exact Prod.ext hr8 hr9, hr8⟩
    | expReq =>
      have hr8 : reg u .r8 = 0x447ac8 := reg_nat_after_call (r := .r8) (by decide) kp hregs rfl
      have hr9 : reg u .r9 = 0x10 := reg_nat_after_call (r := .r9) (by decide) kp hregs rfl
      have hrip : u.RIP.toNat ≠ 0x20001420 := by rw [ripU]; decide
      exact ⟨by unfold CryptoImage.output; dsimp only; simp only [hrip, ↓reduceIte]; exact Prod.ext hr8 hr9, hr8⟩
    | expRep =>
      have hr8 : reg u .r8 = 0x447ac8 := reg_nat_after_call (r := .r8) (by decide) kp hregs rfl
      have hr9 : reg u .r9 = 0x10 := reg_nat_after_call (r := .r9) (by decide) kp hregs rfl
      have hrip : u.RIP.toNat ≠ 0x20001420 := by rw [ripU]; decide
      exact ⟨by unfold CryptoImage.output; dsimp only; simp only [hrip, ↓reduceIte]; exact Prod.ext hr8 hr9, hr8⟩
  have hobs : (Crypto.operation cid.wrapper).2.observed u (cid.args d env hok) := by
    have extPC := ext; rw [atPC] at extPC
    cases cid with
    | sec1 => exact obs_sec1Op m sel mU selU hok hmem hregs spU kp extPC
    | ecdh =>
      obtain ⟨_, ⟨a, ha⟩, _⟩ := authEcdh inv.reached inv (by rw [atPC]; decide) callInfo (by rw [ripU]; decide)
      change Crypto.ecdhOp.observed u (d.key, d.body.extract 0 65)
      exact (ecdhOp_args_eq m sel mU selU hok hmem hregs kp extPC ha) ▸ ha
    | pub =>
      obtain ⟨_, ⟨a, ha⟩, _⟩ := authPub inv.reached inv (by rw [atPC]; decide) callInfo (by rw [ripU]; decide)
      change Crypto.publicOp.observed u d.key
      exact (publicOp_args_eq m sel mU selU hok hmem hregs kp extPC ha) ▸ ha
    | extEae => exact obs_extractOp_eae m sel mU selU hok hmem hregs kp extPC
    | expShared => exact obs_expandOp_shared m sel mU selU hok hmem hregs kp extPC
    | extPsk => exact obs_extractOp_psk m sel mU selU hmem hregs kp extPC
    | extInfo => exact obs_extractOp_info m sel mU selU hmem hregs kp extPC
    | extSecret => exact obs_extractOp_secret m sel mU selU hok hmem hregs kp extPC
    | expKey => exact obs_expandOp_key m sel mU selU hok hmem hregs kp extPC
    | expNonce => exact obs_expandOp_nonce m sel mU selU hok hmem hregs kp extPC
    | expExp => exact obs_expandOp_exp m sel mU selU hok hmem hregs kp extPC
    | openKw => exact obs_openOp m sel mU selU hok hmem hregs kp extPC
    | expReq => exact obs_expandOp_req m sel mU selU hok hmem hregs kp extPC
    | expRep => exact obs_expandOp_rep m sel mU selU hok hmem hregs kp extPC
  exact .happyCrypto d env cid (solo_of_selected invU selU noChildU) noChildU
    ⟨⟨s, .run i, u, []⟩, 5⟩ f_phase f_rec (stk ▸ stkU) phCont recCont
    (mon.snoc_silent rfl rfl (by rw [ext])) hok h [] ⟨s, .run i, u, []⟩ rfl
    callInfo atPC ripU selU.1 hspBefore hspAfter hcallOut.1 hcallOut.2 hobs hcallee
    hmem hregs hkeepOut (fun _ hm => by cases hm) cCert rC nC pathC liveC

private theorem step_happyAfter
    {h : List Edge} (authEcdh : Crypto.SetupAt Crypto.ecdhOp h) (authPub : Crypto.SetupAt Crypto.publicOp h)
    {base s w i u es w' d env} {k : Fin 37} {f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (mon : LoadMonPhase d h) (hok : EnvOk d (happyStageOut k) env)
    (hmem : (stageMemOf (happyStageOut k)).Holds env s)
    (hregs : (stageRegsOf (happyStageOut k)).Holds env s)
    (hzf : zfHolds s (happyBlk k).endSt.zf)
    (atPC : s.RIP = BitVec.ofNat 64 (happyBlk k).endPC) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  rcases k with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact enter_happyCrypto authEcdh authPub .sec1 inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 1, _ =>
    exact happy_jump_next ⟨1, by decide⟩ ⟨2, by decide⟩ (.jcc8 4 0x1b) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf false rfl; simp [jumpNextPC, condHolds, hz]; rfl)
  | 2, _ =>
    have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hregs rfl
    obtain ⟨esNil, selU, ripU, spU, slotU, kp, ext, stkU⟩ :=
      load_memcpy_got_call (.inl ⟨rfl, rfl⟩) m sel atPC hsp step
    exact enter_happyMemcpy .got1 inv invU sel noChildU stk phCont recCont mon hok hmem hregs hsp
      esNil selU ripU spU slotU kp ext _ (stk ▸ stkU)
      (reg_eq_after_call (r := .rdi) (by decide) kp hregs rfl)
      (reg_eq_after_call (r := .rsi) (by decide) kp hregs rfl)
      (reg_eq_after_call (r := .rdx) (by decide) kp hregs rfl)
  | 3, _ =>
    exact happy_jump_next ⟨3, by decide⟩ ⟨4, by decide⟩ (.jcc32 5 0x7ec) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf true rfl; simp [jumpNextPC, condHolds, hz]; rfl)
  | 4, _ => exact enter_happyCrypto authEcdh authPub .ecdh inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 5, _ =>
    exact happy_jump_next ⟨5, by decide⟩ ⟨6, by decide⟩ (.jcc8 4 0x34) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf false rfl; simp [jumpNextPC, condHolds, hz]; rfl)
  | 6, _ =>
    exact happy_jump_next ⟨6, by decide⟩ ⟨7, by decide⟩ (.jcc32 5 0x3ab) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf true rfl; simp [jumpNextPC, condHolds, hz]; rfl)
  | 7, _ => exact enter_happyCrypto authEcdh authPub .pub inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 8, _ =>
    exact happy_jump_next ⟨8, by decide⟩ ⟨9, by decide⟩ (.jcc8 4 0x1b) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf false rfl; simp [jumpNextPC, condHolds, hz]; rfl)
  | 9, _ =>
    have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hregs rfl
    obtain ⟨esNil, selU, ripU, spU, slotU, kp, ext, stkU⟩ :=
      load_memcpy_got_call (.inr ⟨rfl, rfl⟩) m sel atPC hsp step
    exact enter_happyMemcpy .got2 inv invU sel noChildU stk phCont recCont mon hok hmem hregs hsp
      esNil selU ripU spU slotU kp ext _ (stk ▸ stkU)
      (reg_eq_after_call (r := .rdi) (by decide) kp hregs rfl)
      (reg_eq_after_call (r := .rsi) (by decide) kp hregs rfl)
      (reg_eq_after_call (r := .rdx) (by decide) kp hregs rfl)
  | 10, _ =>
    exact happy_jump_next ⟨10, by decide⟩ ⟨11, by decide⟩ (.jcc32 4 0xb47) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf true rfl; simp [jumpNextPC, condHolds, hz, branchTarget]; rfl)
  | 11, _ =>
    have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hregs rfl
    have hr12 : s.regValue .r12 = 0x4067f0 := symReg_eq_of_holds (k := 12) (by decide) hregs rfl
    obtain ⟨esNil, selU, ripU, spU, slotU, kp, ext, stkU⟩ :=
      load_memcpy_r12_call (.inl rfl) m sel atPC hsp hr12 step
    exact enter_happyMemcpy .r12_1 inv invU sel noChildU stk phCont recCont mon hok hmem hregs hsp
      esNil selU ripU spU slotU kp ext _ (stk ▸ stkU)
      (reg_eq_after_call (r := .rdi) (by decide) kp hregs rfl)
      (reg_eq_after_call (r := .rsi) (by decide) kp hregs rfl)
      (reg_eq_after_call (r := .rdx) (by decide) kp hregs rfl)
  | 12, _ =>
    have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hregs rfl
    have hr12 : s.regValue .r12 = 0x4067f0 := symReg_eq_of_holds (k := 12) (by decide) hregs rfl
    obtain ⟨esNil, selU, ripU, spU, slotU, kp, ext, stkU⟩ :=
      load_memcpy_r12_call (.inr rfl) m sel atPC hsp hr12 step
    exact enter_happyMemcpy .r12_2 inv invU sel noChildU stk phCont recCont mon hok hmem hregs hsp
      esNil selU ripU spU slotU kp ext _ (stk ▸ stkU)
      (reg_eq_after_call (r := .rdi) (by decide) kp hregs rfl)
      (reg_eq_after_call (r := .rsi) (by decide) kp hregs rfl)
      (reg_eq_after_call (r := .rdx) (by decide) kp hregs rfl)
  | 13, _ => exact enter_happyCrypto authEcdh authPub .extEae inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 14, _ => exact enter_happyCrypto authEcdh authPub .expShared inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 15, _ =>
    exact happy_jump_next ⟨15, by decide⟩ ⟨16, by decide⟩ (.jcc32 4 0x4fa) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf true rfl; simp [jumpNextPC, condHolds, hz, branchTarget]; rfl)
  | 16, _ =>
    exact happy_jump_next ⟨16, by decide⟩ ⟨17, by decide⟩ (.jcc32 5 0xffffebcb) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf true rfl; simp [jumpNextPC, condHolds, hz]; rfl)
  | 17, _ => exact enter_happyCrypto authEcdh authPub .extPsk inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 18, _ => exact enter_happyCrypto authEcdh authPub .extInfo inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 19, _ => exact enter_happyCrypto authEcdh authPub .extSecret inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 20, _ => exact enter_happyCrypto authEcdh authPub .expKey inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 21, _ =>
    exact happy_jump_next ⟨21, by decide⟩ ⟨22, by decide⟩ (.jcc32 4 0x2d6) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf true rfl; simp [jumpNextPC, condHolds, hz, branchTarget]; rfl)
  | 22, _ => exact enter_happyCrypto authEcdh authPub .expNonce inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 23, _ =>
    exact happy_jump_next ⟨23, by decide⟩ ⟨24, by decide⟩ (.jcc8 4 0x49) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf true rfl; simp [jumpNextPC, condHolds, hz, branchTarget]; rfl)
  | 24, _ => exact enter_happyCrypto authEcdh authPub .expExp inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 25, _ =>
    exact happy_jump_next ⟨25, by decide⟩ ⟨26, by decide⟩ (.jcc32 4 0xb5f) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf true rfl; simp [jumpNextPC, condHolds, hz, branchTarget]; rfl)
  | 26, _ =>
    exact happy_jump_next ⟨26, by decide⟩ ⟨27, by decide⟩ (.jmp32 0xfffff445) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun _ _ => by simp [jumpNextPC, branchTarget]; rfl)
  | 27, _ =>
    exact happy_jump_next ⟨27, by decide⟩ ⟨28, by decide⟩ (.jcc8 4 0x12) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf true rfl; simp [jumpNextPC, condHolds, hz, branchTarget]; rfl)
  | 28, _ => exact enter_happyCrypto authEcdh authPub .openKw inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 29, _ =>
    exact happy_jump_next ⟨29, by decide⟩ ⟨30, by decide⟩ (.jcc32 4 0x105) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf true rfl; simp [jumpNextPC, condHolds, hz, branchTarget]; rfl)
  | 30, _ => exact enter_happyCrypto authEcdh authPub .expReq inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 31, _ =>
    exact happy_jump_next ⟨31, by decide⟩ ⟨32, by decide⟩ (.jcc32 4 0x85) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf true rfl; simp [jumpNextPC, condHolds, hz, branchTarget]; rfl)
  | 32, _ => exact enter_happyCrypto authEcdh authPub .expRep inv invU step sel noChildU stk phCont recCont mon hok hmem hregs atPC
  | 33, _ =>
    exact happy_jump_next ⟨33, by decide⟩ ⟨34, by decide⟩ (.jcc32 4 0x630) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf true rfl; simp [jumpNextPC, condHolds, hz, branchTarget]; rfl)
  | 34, _ =>
    exact happy_jump_next ⟨34, by decide⟩ ⟨35, by decide⟩ (.jmp32 0xffffcc8c) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun _ _ => by simp [jumpNextPC, branchTarget]; rfl)
  | 35, _ =>
    exact happy_jump_next ⟨35, by decide⟩ ⟨36, by decide⟩ (.jcc32 4 0x2d7e) inv invU step sel noChildU stk phCont recCont
      mon hok hmem hregs hzf atPC rfl (by simp [loadJumps] <;> decide) (by decide +kernel)
      (fun fl hf => by have hz := hf false rfl; simp [jumpNextPC, condHolds, hz]; rfl)
  | 36, _ =>
    -- 0x402bda: jmp 0x4057e4 (happy epilogue! rax = 0, openLoad succeeded!)
    have atPC' : s.RIP = 0x402bda := atPC
    obtain ⟨esNil, selU, ext, _, kp, ripU⟩ := loadJump_step (pc := 0x402bda) (jf := .jmp32 0x2c05)
      (by simp [loadJumps]) m sel atPC' step
    have hdest : u.RIP = 0x4057e4 := ripU.trans (by simp [jumpNextPC, branchTarget])
    have hax0 : u.regValue .rax = 0 := (kp 0).trans (symReg_eq_of_holds (k := 0) (by decide) hregs rfl)
    have hmonOk : loadOutcomeMon true (h ++ [⟨s, .run i, u, es⟩]) := by
      have hmU := mon.snoc_silent (e := ⟨s, .run i, u, es⟩) rfl esNil (by rw [ext])
      unfold LoadMonPhase at hmU
      rw [openLoad_of_envOk55 hok] at hmU
      exact ⟨env.kw, ⟨env.req, env.rep⟩, hmU⟩
    have hm55 : stageMem55.Holds env s := hmem
    have mU := invU.endpoint.refined.machine
    have hok55 : EnvOk d 55 env := hok
    have hstored : LoadStored true (h ++ [⟨s, .run i, u, es⟩]) u := fun _ => by
      have hph := mon.snoc_silent (e := ⟨s, .run i, u, es⟩) rfl esNil (by rw [ext])
      unfold LoadMonPhase at hph
      rw [openLoad_of_envOk55 hok] at hph
      have reqAt : bytesAt s 0x451060 env.req :=
        bytesAt_full_of_symMem (id := .req) m sel (hok55.req_size (by decide)) (by decide) hm55
      have repAt : bytesAt s 0x451070 env.rep :=
        bytesAt_full_of_symMem (id := .rep) m sel (hok55.rep_size (by decide)) (by decide) hm55
      have kwAt : bytesAt s 0x4510a0 env.kw :=
        bytesAt_full_of_symMem (id := .kw) m sel (hok55.kw_size (by decide)) (by decide) hm55
      exact ⟨env.kw, ⟨env.req, env.rep⟩, hph, hok55.kw_size (by decide),
        ⟨hok55.req_size (by decide), hok55.rep_size (by decide), bytesAt_of_ext ext reqAt,
          bytesAt_of_ext ext repAt⟩, bytesAt_of_ext ext kwAt⟩
    exact .epilogue true (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [atPC']; decide +kernel)).trans stk) phCont recCont hmonOk hstored
      (by rw [hdest]; decide) (fun _ => hax0) (fun h => by rw [hdest] at h; cases h)
  | _ + 37, hn => exact absurd hn (by omega)

/-- Invoke the wrapper contract using only its setup at this archived CALL. -/
private theorem load_result_of_history (wrapper : CryptoBridge.Wrapper) {h pre : List Edge}
    (facts : Crypto.AtCallOn h (Crypto.operation wrapper).2) {between post : List Edge} {e : Edge} {ret t w}
    (cut : h = pre ++ e :: between) (inv : Invariant installed (pre ++ e :: post) t w)
    (source : e.before.RIP.toNat ∈ (Crypto.operation wrapper).2.sites)
    (call : CryptoCall (Crypto.operation wrapper).2.image e ret)
    (entry : e.after.RIP.toNat = (Crypto.operation wrapper).2.entry)
    (inside : ∀ edge ∈ post, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = ret ∧
      reg edge.before .rsp = reg e.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = ret ∧ reg t .rsp = reg e.before .rsp)
    (image : ImageCertificate (Crypto.operation wrapper).2.image)
    (args : (Crypto.operation wrapper).1) (seen : (Crypto.operation wrapper).2.observed e.after args) :
    (Crypto.operation wrapper).2.result e.after t args := by
  obtain ⟨_,prior,interval⟩ := crypto_interval_of_history inv call entry inside returned
  have setup := facts.1 cut prior.reached prior source call entry
  obtain ⟨r,v,ready,valid,footprint⟩ := setup.2.2 args seen
  obtain ⟨_,_,run⟩ := facts.2.1 r args ready valid
  obtain ⟨c,same⟩ := image.onRam wrapper args r v rfl prior.reached prior.endpoint call entry
    setup.1 seen ready valid footprint run
  exact facts.2.2 prior.reached call interval args seen c (same.symm ▸ ready) (same.symm ▸ valid)

set_option maxHeartbeats 2400000 in
private theorem step_happyCrypto
    {h : List Edge}
    (p256Cert : ImageCertificate .p256) (hkdfCert : ImageCertificate .hkdf)
    (aesCert : ImageCertificate .aesGcm)
    (authSec1 : Crypto.AtCallOn h Crypto.sec1Op) (authEcdh : Crypto.AtCallOn h Crypto.ecdhOp)
    (authPub : Crypto.AtCallOn h Crypto.publicOp) (authExt : Crypto.AtCallOn h Crypto.extractOp)
    (authExp : Crypto.AtCallOn h Crypto.expandOp) (authOpen : Crypto.AtCallOn h Crypto.openOp)
    {base s i u es w' d env} {cid : LoadCryptoId} {f_crypto f_phase f_rec preHist postHist callE}
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (solo : Solo pid1 s) (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_crypto :: f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (mon : LoadMonPhase d h) (hok : EnvOk d cid.stageIn env)
    (histEq : h = preHist ++ callE :: postHist)
    (callInfo : CryptoCall cid.image callE cid.retPC)
    (callPC : callE.before.RIP = cid.callPC)
    (callAfterRIP : callE.after.RIP = cid.targetPC)
    (callAfterSel : callE.after.external.current = some pid1)
    (callRspBefore : callE.before.regValue .rsp = 0x4479d0)
    (callRspAfter : callE.after.regValue .rsp = 0x4479c8)
    (callOutEq : cid.image.output callE.after = (cid.outLo, cid.outHi - cid.outLo))
    (callOutReg : match cid.image with
      | .p256 => reg callE.after .rcx = cid.outLo
      | .aesGcm => reg callE.after .r8 = cid.outLo
      | .hkdf => (match cid.wrapper with | .extract => reg callE.after .r9 | _ => reg callE.after .r8) = cid.outLo)
    (callObs : (Crypto.operation cid.wrapper).2.observed callE.after (cid.args d env hok))
    (callCallee : ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
      callE.after.regValue g = callE.before.regValue g)
    (prevMem : (stageMemOf cid.stageIn).Holds env callE.before)
    (prevRegs : (stageRegsOf cid.stageIn).Holds env callE.before)
    (keepOut : ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < cid.outLo ∨ cid.outHi ≤ a) →
      Control.gateByte s a = Control.gateByte callE.before a)
    (inside : ∀ edge ∈ postHist, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = cid.retPC ∧
      reg edge.before .rsp = reg callE.before .rsp))
    (cCert : CertifiedInvocation cid.image callE cid.retPC)
    (rC : RamState) (nC : Nat)
    (pathC : LinuxUserProofs.Bridge.Path cCert.boundary nC rC cCert.final)
    (liveC : cCert.live rC s) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have hst := cryptoId_static cid
  obtain ⟨esNil, soloU, nsmEq, keepStep, insideU, nextOrDone⟩ :=
    crypto_live_step step solo sel hst.2.2.2.2.2.2.2.1 callAfterSel pathC liveC inside
  have hwrapEq : cCert.wrapper = cid.wrapper :=
    cCert.measured cid.wrapper (by rw [callAfterRIP]; exact hst.2.1)
  have keepOutU : ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < cid.outLo ∨ cid.outHi ≤ a) →
      Control.gateByte u a = Control.gateByte callE.before a := by
    intro a hlo hhi hdisj
    have hlim : a < LinuxUserProofs.Memory.userLimit := by unfold LinuxUserProofs.Memory.userLimit; omega
    have hout : ¬ cCert.wrapper.writeFootprint (cid.image.output callE.after)
        (callE.after.regValue .rsp).toNat (callE.before.regValue .rsp).toNat a := by
      rw [hwrapEq, callOutEq, callRspAfter, callRspBefore]
      exact crypto_outside_footprint cid.wrapper hst.2.2.2.2.2.2.2.2.2.2 hlo hhi hdisj
    exact (keepStep a hlim hout).trans (keepOut a hlo hhi hdisj)
  have monU := mon.snoc_silent (e := ⟨s, .run i, u, es⟩) rfl esNil nsmEq
  rcases nextOrDone with ⟨r', n', path', live', stkU⟩ | ⟨ripU, rspU, parU, regKeep, stkU⟩
  · exact .happyCrypto d env cid soloU noChildU f_crypto f_phase f_rec (stkU.trans stk) phCont recCont
      monU hok preHist (postHist ++ [⟨s, .run i, u, es⟩]) callE (by simp [histEq, List.append_assoc])
      callInfo callPC callAfterRIP callAfterSel callRspBefore callRspAfter callOutEq callOutReg callObs
      callCallee prevMem prevRegs keepOutU insideU cCert r' n' path' live'
  · have invU' : Invariant installed (preHist ++ callE :: (postHist ++ [⟨s, .run i, u, es⟩])) u w' := by
      simpa only [histEq, List.append_assoc, List.cons_append] using invU
    have retCond : ParentUser u ∧ u.RIP.toNat = cid.retPC ∧ reg u .rsp = reg callE.before .rsp :=
      ⟨parU, ripU, by unfold reg; rw [rspU]⟩
    have uCallee : ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
        u.regValue g = callE.before.regValue g := fun g hg => (regKeep g hg).trans (callCallee g hg)
    have stkPop : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_phase :: f_rec :: base := by
      rw [stkU, stk]; rfl
    have hripBV : u.RIP = BitVec.ofNat 64 cid.retPC := by
      cases cid <;> exact BitVec.eq_of_toNat_eq ripU
    cases cid with
    | sec1 =>
      change EnvOk d 1 env at hok
      change stageMem1.Holds env callE.before at prevMem
      change stageRegs1.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x447bb0 ∨ 0x447bf9 ≤ a) → _ at keepOutU
      have res := load_result_of_history .sec1 authSec1 histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond p256Cert _ callObs
      cases hdec : Standards.SECG.ECC.Points.decodePublicKey Hpke.domain (fun _ => none) (d.body.extract 0 65) with
      | none =>
        have hfail : ¬ success u := by simpa [Crypto.operation, Crypto.sec1Op, Crypto.p256Result, LoadCryptoId.args, hdec] using res
        have hrbx : u.regValue .rbx = 0x44e040 :=
          (uCallee .rbx (by simp)).trans (symReg_eq_of_holds (k := 3) (by decide) prevRegs rfl)
        exact .sec1Fail soloU noChildU f_phase f_rec stkPop phCont recCont
          (reject_of_openLoad monU (openLoad_of_bad_point d hdec)) hrbx (rspU.trans callRspBefore)
          (by rw [hripBV]; decide) (by rw [Sec1FailState, hripBV]; exact hfail)
      | some pt =>
        have hres : success u ∧ wordAt u (reg callE.after .rcx)
            (Standards.SECG.ECC.Points.encodePoint Hpke.domain false pt).size ∧
            bytesAt u (reg callE.after .rcx + 8) (Standards.SECG.ECC.Points.encodePoint Hpke.domain false pt) := by
          simpa [Crypto.operation, Crypto.sec1Op, Crypto.p256Result, LoadCryptoId.args, hdec] using res
        have hencEq : Standards.SECG.ECC.Points.encodePoint Hpke.domain false pt = d.body.extract 0 65 := by
          apply sec1_reencode_eq (by rw [ByteArray.size_extract, d.bodySize]; decide) _ hdec
          have h0 : 0 < (d.body.extract 0 65).data.size := by change 0 < (d.body.extract 0 65).size; rw [ByteArray.size_extract, d.bodySize]; decide
          have h0b : 0 < d.body.data.size := by change 0 < d.body.size; rw [d.bodySize]; decide
          rw [Array.getElem?_eq_getElem h0]
          have h1 : (d.body.extract 0 65).data[0]'h0 = d.body.data[0]'h0b := by simp [ByteArray.extract, ByteArray.copySlice, Array.getElem_extract]
          rw [h1]; have ht := hok.tag4; rw [Array.getElem?_eq_getElem h0b] at ht; exact ht
        have hencSz : (d.body.extract 0 65).size = 65 := by rw [ByteArray.size_extract, d.bodySize]; decide
        have houtM : callOutMem_sec1Op.Holds env u :=
          callOutMem_p256_body65_holds (by rw [hok.bodyEq, d.bodySize]; decide)
            (by rw [callOutReg, hencEq, hencSz] at hres; exact hres.2.1)
            (by rw [callOutReg, hencEq, ← hok.bodyEq] at hres; exact hres.2.2)
        have hmemU : stageMem2.Holds env u :=
          SymMem.Holds.of_frameCarry callCarryMem_sec1Op prevMem houtM keepOutU
        have hregsU : stageRegs2.Holds env u :=
          SymRegs.Holds.of_calleeSaved callCarryRegs_sec1Op prevRegs
            (symReg_eax_zero_of_success hres.1) rspU uCallee
        have hok' : EnvOk d 2 env :=
          ⟨hok.keyEq, hok.bodyEq, hok.tag4,
            fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
            fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
            fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
            fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
            fun p => absurd p (by decide)⟩
        exact enter_happyBlock 1 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | ecdh =>
      change EnvOk d 7 env at hok
      change stageMem7.Holds env callE.before at prevMem
      change stageRegs7.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x447bb0 ∨ 0x447bf9 ≤ a) → _ at keepOutU
      have res := load_result_of_history .ecdh authEcdh histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond p256Cert
        (LoadCryptoId.args .ecdh d env hok) callObs
      cases hdh : Hpke.dh d.key (d.body.extract 0 65) with
      | none =>
        have hsome : (Hpke.dh d.key (d.body.extract 0 65)).isSome = true := callObs.2
        rw [hdh] at hsome; cases hsome
      | some dh =>
        have hres : success u ∧ wordAt u (reg callE.after .rcx) dh.size ∧ bytesAt u (reg callE.after .rcx + 8) dh := by
          simpa [Crypto.operation, Crypto.ecdhOp, Crypto.p256Result, LoadCryptoId.args, hdh] using res
        have hsz : dh.size = 32 := dh_size_32 hdh
        let env' : LoadEnv := { env with dh := dh }
        have heqEnv : ∀ id', id' ≠ .dh → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
        have houtM : callOutMem_ecdhOp.Holds env' u :=
          callOutMem_p256_holds (id := .dh) (len := 32) (by decide) hsz
            (by rw [callOutReg, hsz] at hres; exact hres.2.1) (by rw [callOutReg] at hres; exact hres.2.2)
        have hmemU : stageMem8.Holds env' u :=
          SymMem.Holds.of_frameCarry callCarryMem_ecdhOp (prevMem.of_env_eq noBuf_ecdh.1 heqEnv) houtM keepOutU
        have hregsU : stageRegs8.Holds env' u :=
          SymRegs.Holds.of_calleeSaved callCarryRegs_ecdhOp (prevRegs.of_env_eq noBuf_ecdh.2 heqEnv)
            (symReg_eax_zero_of_success hres.1) rspU uCallee
        have hok' : EnvOk d 8 env' :=
          ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hdh,
            fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
            fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
            fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
            fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide)⟩
        exact enter_happyBlock 5 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | pub =>
      change EnvOk d 11 env at hok
      change stageMem11.Holds env callE.before at prevMem
      change stageRegs11.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x447bb0 ∨ 0x447bf9 ≤ a) → _ at keepOutU
      have res := load_result_of_history .publicKey authPub histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond p256Cert
        (LoadCryptoId.args .pub d env hok) callObs
      cases hpk : Hpke.publicKey d.key with
      | none =>
        have hsome : (Hpke.publicKey d.key).isSome = true := callObs.2.2
        rw [hpk] at hsome; cases hsome
      | some pkR =>
        have hres : success u ∧ wordAt u (reg callE.after .rcx) pkR.size ∧ bytesAt u (reg callE.after .rcx + 8) pkR := by
          simpa [Crypto.operation, Crypto.publicOp, Crypto.p256Result, LoadCryptoId.args, hpk] using res
        have hsz : pkR.size = 65 := publicKey_size_65 hpk
        let env' : LoadEnv := { env with pkR := pkR }
        have heqEnv : ∀ id', id' ≠ .pkR → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
        have houtM : callOutMem_publicOp.Holds env' u :=
          callOutMem_p256_holds (id := .pkR) (len := 65) (by decide) hsz
            (by rw [callOutReg, hsz] at hres; exact hres.2.1) (by rw [callOutReg] at hres; exact hres.2.2)
        have hmemU : stageMem12.Holds env' u :=
          SymMem.Holds.of_frameCarry callCarryMem_publicOp (prevMem.of_env_eq noBuf_pub.1 heqEnv) houtM keepOutU
        have hregsU : stageRegs12.Holds env' u :=
          SymRegs.Holds.of_calleeSaved callCarryRegs_publicOp (prevRegs.of_env_eq noBuf_pub.2 heqEnv)
            (symReg_eax_zero_of_success hres.1) rspU uCallee
        have hok' : EnvOk d 12 env' :=
          ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hok.dhEq (by decide), fun _ => hpk,
            fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
            fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
            fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
            fun p => absurd p (by decide), fun p => absurd p (by decide)⟩
        exact enter_happyBlock 8 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | extEae =>
      change EnvOk d 21 env at hok
      change stageMem21.Holds env callE.before at prevMem
      change stageRegs21.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x447b10 ∨ 0x447b30 ≤ a) → _ at keepOutU
      have res := load_result_of_history .extract authExt histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond hkdfCert
        (LoadCryptoId.args .extEae d env hok) callObs
      dsimp only [Crypto.operation, Crypto.extractOp, LoadCryptoId.args] at res
      obtain ⟨bs, hbs⟩ : ∃ bs, bs = Hpke.labeledExtract Hpke.kem .empty "eae_prk" env.dh := ⟨_, rfl⟩
      let env' : LoadEnv := { env with eae := bs }
      have heqEnv : ∀ id', id' ≠ .eae → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
      have houtM : callOutMem_extractOp_eae.Holds env' u :=
        callOutMem_buf_holds (id := .eae) (len := 32) (by change bs.size = 32; rw [hbs]; exact labeledExtract_size_32 _ _ _ _)
          (by rw [show reg callE.after .r9 = 0x447b10 from callOutReg, ← hbs] at res; exact res)
      have hmemU : stageMem22.Holds env' u :=
        SymMem.Holds.of_frameCarry callCarryMem_extractOp_eae (prevMem.of_env_eq noBuf_extEae.1 heqEnv) houtM keepOutU
      have hregsU : stageRegs22.Holds env' u :=
        SymRegs.Holds.of_calleeSaved callCarryRegs_extractOp_eae (prevRegs.of_env_eq noBuf_extEae.2 heqEnv) trivial rspU uCallee
      have hok' : EnvOk d 22 env' :=
        ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hok.dhEq (by decide), fun _ => hok.pkREq (by decide),
          fun _ => hbs, fun p => absurd p (by decide), fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide)⟩
      exact enter_happyBlock 14 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | expShared =>
      change EnvOk d 23 env at hok
      change stageMem23.Holds env callE.before at prevMem
      change stageRegs23.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x4479f0 ∨ 0x447a10 ≤ a) → _ at keepOutU
      have res := load_result_of_history .expand authExp histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond hkdfCert
        (LoadCryptoId.args .expShared d env hok) callObs
      dsimp only [Crypto.operation, Crypto.expandOp, LoadCryptoId.args] at res
      obtain ⟨bs, hbs, hsuc, hbytes⟩ := res
      let env' : LoadEnv := { env with shared := bs }
      have heqEnv : ∀ id', id' ≠ .shared → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
      have houtM : callOutMem_expandOp_shared.Holds env' u :=
        callOutMem_buf_holds (id := .shared) (len := 32) (labeledExpand_size_le32 (by decide) (by decide) hbs)
          (by rw [show reg callE.after .r8 = 0x4479f0 from callOutReg] at hbytes; exact hbytes)
      have hmemU : stageMem24.Holds env' u :=
        SymMem.Holds.of_frameCarry callCarryMem_expandOp_shared (prevMem.of_env_eq noBuf_expShared.1 heqEnv) houtM keepOutU
      have hregsU : stageRegs24.Holds env' u :=
        SymRegs.Holds.of_calleeSaved callCarryRegs_expandOp_shared (prevRegs.of_env_eq noBuf_expShared.2 heqEnv)
          (symReg_eax_zero_of_success hsuc) rspU uCallee
      have hok' : EnvOk d 24 env' :=
        ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hok.dhEq (by decide), fun _ => hok.pkREq (by decide),
          fun _ => hok.eaeEq (by decide), fun _ => hbs, fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide)⟩
      exact enter_happyBlock 15 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | extPsk =>
      change EnvOk d 27 env at hok
      change stageMem27.Holds env callE.before at prevMem
      change stageRegs27.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x447b10 ∨ 0x447b30 ≤ a) → _ at keepOutU
      have res := load_result_of_history .extract authExt histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond hkdfCert
        (LoadCryptoId.args .extPsk d env hok) callObs
      dsimp only [Crypto.operation, Crypto.extractOp, LoadCryptoId.args] at res
      obtain ⟨bs, hbs⟩ : ∃ bs, bs = Hpke.labeledExtract Hpke.suite .empty "psk_id_hash" .empty := ⟨_, rfl⟩
      let env' : LoadEnv := { env with psk := bs }
      have heqEnv : ∀ id', id' ≠ .psk → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
      have houtM : callOutMem_extractOp_psk.Holds env' u :=
        callOutMem_buf_holds (id := .psk) (len := 32) (by change bs.size = 32; rw [hbs]; exact labeledExtract_size_32 _ _ _ _)
          (by rw [show reg callE.after .r9 = 0x447b10 from callOutReg, ← hbs] at res; exact res)
      have hmemU : stageMem28.Holds env' u :=
        SymMem.Holds.of_frameCarry callCarryMem_extractOp_psk (prevMem.of_env_eq noBuf_extPsk.1 heqEnv) houtM keepOutU
      have hregsU : stageRegs28.Holds env' u :=
        SymRegs.Holds.of_calleeSaved callCarryRegs_extractOp_psk (prevRegs.of_env_eq noBuf_extPsk.2 heqEnv) trivial rspU uCallee
      have hok' : EnvOk d 28 env' :=
        ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hok.dhEq (by decide), fun _ => hok.pkREq (by decide),
          fun _ => hok.eaeEq (by decide), fun _ => hok.shEq (by decide), fun _ => hbs,
          fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide)⟩
      exact enter_happyBlock 18 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | extInfo =>
      change EnvOk d 29 env at hok
      change stageMem29.Holds env callE.before at prevMem
      change stageRegs29.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x447b10 ∨ 0x447b30 ≤ a) → _ at keepOutU
      have res := load_result_of_history .extract authExt histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond hkdfCert
        (LoadCryptoId.args .extInfo d env hok) callObs
      dsimp only [Crypto.operation, Crypto.extractOp, LoadCryptoId.args] at res
      obtain ⟨bs, hbs⟩ : ∃ bs, bs = Hpke.labeledExtract Hpke.suite .empty "info_hash" Spec.Gate.info := ⟨_, rfl⟩
      let env' : LoadEnv := { env with info := bs }
      have heqEnv : ∀ id', id' ≠ .info → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
      have houtM : callOutMem_extractOp_info.Holds env' u :=
        callOutMem_buf_holds (id := .info) (len := 32) (by change bs.size = 32; rw [hbs]; exact labeledExtract_size_32 _ _ _ _)
          (by rw [show reg callE.after .r9 = 0x447b10 from callOutReg, ← hbs] at res; exact res)
      have hmemU : stageMem30.Holds env' u :=
        SymMem.Holds.of_frameCarry callCarryMem_extractOp_info (prevMem.of_env_eq noBuf_extInfo.1 heqEnv) houtM keepOutU
      have hregsU : stageRegs30.Holds env' u :=
        SymRegs.Holds.of_calleeSaved callCarryRegs_extractOp_info (prevRegs.of_env_eq noBuf_extInfo.2 heqEnv) trivial rspU uCallee
      have hok' : EnvOk d 30 env' :=
        ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hok.dhEq (by decide), fun _ => hok.pkREq (by decide),
          fun _ => hok.eaeEq (by decide), fun _ => hok.shEq (by decide), fun _ => hok.pskEq (by decide),
          fun _ => hbs, fun p => absurd p (by decide), fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide)⟩
      exact enter_happyBlock 19 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | extSecret =>
      change EnvOk d 31 env at hok
      change stageMem31.Holds env callE.before at prevMem
      change stageRegs31.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x447b10 ∨ 0x447b30 ≤ a) → _ at keepOutU
      have res := load_result_of_history .extract authExt histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond hkdfCert
        (LoadCryptoId.args .extSecret d env hok) callObs
      dsimp only [Crypto.operation, Crypto.extractOp, LoadCryptoId.args] at res
      obtain ⟨bs, hbs⟩ : ∃ bs, bs = Hpke.labeledExtract Hpke.suite env.shared "secret" .empty := ⟨_, rfl⟩
      let env' : LoadEnv := { env with secret := bs }
      have heqEnv : ∀ id', id' ≠ .secret → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
      have houtM : callOutMem_extractOp_secret.Holds env' u :=
        callOutMem_buf_holds (id := .secret) (len := 32) (by change bs.size = 32; rw [hbs]; exact labeledExtract_size_32 _ _ _ _)
          (by rw [show reg callE.after .r9 = 0x447b10 from callOutReg, ← hbs] at res; exact res)
      have hmemU : stageMem32.Holds env' u :=
        SymMem.Holds.of_frameCarry callCarryMem_extractOp_secret (prevMem.of_env_eq noBuf_extSecret.1 heqEnv) houtM keepOutU
      have hregsU : stageRegs32.Holds env' u :=
        SymRegs.Holds.of_calleeSaved callCarryRegs_extractOp_secret (prevRegs.of_env_eq noBuf_extSecret.2 heqEnv) trivial rspU uCallee
      have hok' : EnvOk d 32 env' :=
        ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hok.dhEq (by decide), fun _ => hok.pkREq (by decide),
          fun _ => hok.eaeEq (by decide), fun _ => hok.shEq (by decide), fun _ => hok.pskEq (by decide),
          fun _ => hok.infoEq (by decide), fun _ => hbs, fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide)⟩
      exact enter_happyBlock 20 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | expKey =>
      change EnvOk d 33 env at hok
      change stageMem33.Holds env callE.before at prevMem
      change stageRegs33.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x4479f0 ∨ 0x447a00 ≤ a) → _ at keepOutU
      have res := load_result_of_history .expand authExp histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond hkdfCert
        (LoadCryptoId.args .expKey d env hok) callObs
      dsimp only [Crypto.operation, Crypto.expandOp, LoadCryptoId.args] at res
      obtain ⟨bs, hbs, hsuc, hbytes⟩ := res
      let env' : LoadEnv := { env with gcmKey := bs }
      have heqEnv : ∀ id', id' ≠ .gcmKey → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
      have houtM : callOutMem_expandOp_key.Holds env' u :=
        callOutMem_buf_holds (id := .gcmKey) (len := 16) (labeledExpand_size_le32 (by decide) (by decide) hbs)
          (by rw [show reg callE.after .r8 = 0x4479f0 from callOutReg] at hbytes; exact hbytes)
      have hmemU : stageMem34.Holds env' u :=
        SymMem.Holds.of_frameCarry callCarryMem_expandOp_key (prevMem.of_env_eq noBuf_expKey.1 heqEnv) houtM keepOutU
      have hregsU : stageRegs34.Holds env' u :=
        SymRegs.Holds.of_calleeSaved callCarryRegs_expandOp_key (prevRegs.of_env_eq noBuf_expKey.2 heqEnv)
          (symReg_eax_zero_of_success hsuc) rspU uCallee
      have hok' : EnvOk d 34 env' :=
        ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hok.dhEq (by decide), fun _ => hok.pkREq (by decide),
          fun _ => hok.eaeEq (by decide), fun _ => hok.shEq (by decide), fun _ => hok.pskEq (by decide),
          fun _ => hok.infoEq (by decide), fun _ => hok.secEq (by decide), fun _ => hbs,
          fun p => absurd p (by decide), fun p => absurd p (by decide), fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide)⟩
      exact enter_happyBlock 21 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | expNonce =>
      change EnvOk d 36 env at hok
      change stageMem36.Holds env callE.before at prevMem
      change stageRegs36.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x4479f0 ∨ 0x4479fc ≤ a) → _ at keepOutU
      have res := load_result_of_history .expand authExp histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond hkdfCert
        (LoadCryptoId.args .expNonce d env hok) callObs
      dsimp only [Crypto.operation, Crypto.expandOp, LoadCryptoId.args] at res
      obtain ⟨bs, hbs, hsuc, hbytes⟩ := res
      let env' : LoadEnv := { env with nonce := bs }
      have heqEnv : ∀ id', id' ≠ .nonce → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
      have houtM : callOutMem_expandOp_nonce.Holds env' u :=
        callOutMem_buf_holds (id := .nonce) (len := 12) (labeledExpand_size_le32 (by decide) (by decide) hbs)
          (by rw [show reg callE.after .r8 = 0x4479f0 from callOutReg] at hbytes; exact hbytes)
      have hmemU : stageMem37.Holds env' u :=
        SymMem.Holds.of_frameCarry callCarryMem_expandOp_nonce (prevMem.of_env_eq noBuf_expNonce.1 heqEnv) houtM keepOutU
      have hregsU : stageRegs37.Holds env' u :=
        SymRegs.Holds.of_calleeSaved callCarryRegs_expandOp_nonce (prevRegs.of_env_eq noBuf_expNonce.2 heqEnv)
          (symReg_eax_zero_of_success hsuc) rspU uCallee
      have hok' : EnvOk d 37 env' :=
        ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hok.dhEq (by decide), fun _ => hok.pkREq (by decide),
          fun _ => hok.eaeEq (by decide), fun _ => hok.shEq (by decide), fun _ => hok.pskEq (by decide),
          fun _ => hok.infoEq (by decide), fun _ => hok.secEq (by decide), fun _ => hok.gKeyEq (by decide),
          fun _ => hbs, fun p => absurd p (by decide), fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide)⟩
      exact enter_happyBlock 23 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | expExp =>
      change EnvOk d 39 env at hok
      change stageMem39.Holds env callE.before at prevMem
      change stageRegs39.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x4479f0 ∨ 0x447a10 ≤ a) → _ at keepOutU
      have res := load_result_of_history .expand authExp histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond hkdfCert
        (LoadCryptoId.args .expExp d env hok) callObs
      dsimp only [Crypto.operation, Crypto.expandOp, LoadCryptoId.args] at res
      obtain ⟨bs, hbs, hsuc, hbytes⟩ := res
      let env' : LoadEnv := { env with exp := bs }
      have heqEnv : ∀ id', id' ≠ .exp → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
      have houtM : callOutMem_expandOp_exp.Holds env' u :=
        callOutMem_buf_holds (id := .exp) (len := 32) (labeledExpand_size_le32 (by decide) (by decide) hbs)
          (by rw [show reg callE.after .r8 = 0x4479f0 from callOutReg] at hbytes; exact hbytes)
      have hmemU : stageMem40.Holds env' u :=
        SymMem.Holds.of_frameCarry callCarryMem_expandOp_exp (prevMem.of_env_eq noBuf_expExp.1 heqEnv) houtM keepOutU
      have hregsU : stageRegs40.Holds env' u :=
        SymRegs.Holds.of_calleeSaved callCarryRegs_expandOp_exp (prevRegs.of_env_eq noBuf_expExp.2 heqEnv)
          (symReg_eax_zero_of_success hsuc) rspU uCallee
      have hok' : EnvOk d 40 env' :=
        ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hok.dhEq (by decide), fun _ => hok.pkREq (by decide),
          fun _ => hok.eaeEq (by decide), fun _ => hok.shEq (by decide), fun _ => hok.pskEq (by decide),
          fun _ => hok.infoEq (by decide), fun _ => hok.secEq (by decide), fun _ => hok.gKeyEq (by decide),
          fun _ => hok.nonceEq (by decide), fun _ => hbs, fun p => absurd p (by decide),
          fun p => absurd p (by decide), fun p => absurd p (by decide)⟩
      exact enter_happyBlock 25 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | openKw =>
      change EnvOk d 44 env at hok
      change stageMem44.Holds env callE.before at prevMem
      change stageRegs44.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x447b30 ∨ 0x447b50 ≤ a) → _ at keepOutU
      have res := load_result_of_history .openGcm authOpen histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond aesCert
        (LoadCryptoId.args .openKw d env hok) callObs
      cases hkw : Hpke.gcmOpen env.gcmKey env.nonce .empty (d.body.extract 65 97) with
      | none =>
        have hfail : ¬ success u := by simpa [Crypto.operation, Crypto.openOp, LoadCryptoId.args, hkw] using res
        have hrbx : u.regValue .rbx = 0x44e040 :=
          (uCallee .rbx (by simp)).trans (symReg_eq_of_holds (k := 3) (by decide) prevRegs rfl)
        exact .openFail soloU noChildU f_phase f_rec stkPop phCont recCont
          (reject_of_openLoad monU (openLoad_of_bad_ciphertext hok hkw)) hrbx (rspU.trans callRspBefore)
          (.inl ⟨hripBV, hfail⟩)
      | some kw =>
        have hres : success u ∧ bytesAt u (reg callE.after .r8) kw := by
          simpa [Crypto.operation, Crypto.openOp, LoadCryptoId.args, hkw] using res
        have hsz : kw.size = 16 := gcmOpen_size_16 (by rw [ByteArray.size_extract, d.bodySize]; decide) hkw
        let env' : LoadEnv := { env with kw := kw }
        have heqEnv : ∀ id', id' ≠ .kw → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
        have houtM : callOutMem_openOp.Holds env' u :=
          callOutMem_buf_holds (id := .kw) (len := 16) hsz (by rw [show reg callE.after .r8 = 0x447b30 from callOutReg] at hres; exact hres.2)
        have hmemU : stageMem45.Holds env' u :=
          SymMem.Holds.of_frameCarry callCarryMem_openOp (prevMem.of_env_eq noBuf_openKw.1 heqEnv) houtM keepOutU
        have hregsU : stageRegs45.Holds env' u :=
          SymRegs.Holds.of_calleeSaved callCarryRegs_openOp (prevRegs.of_env_eq noBuf_openKw.2 heqEnv)
            (symReg_eax_zero_of_success hres.1) rspU uCallee
        have hok' : EnvOk d 45 env' :=
          ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hok.dhEq (by decide), fun _ => hok.pkREq (by decide),
            fun _ => hok.eaeEq (by decide), fun _ => hok.shEq (by decide), fun _ => hok.pskEq (by decide),
            fun _ => hok.infoEq (by decide), fun _ => hok.secEq (by decide), fun _ => hok.gKeyEq (by decide),
            fun _ => hok.nonceEq (by decide), fun _ => hok.expEq (by decide), fun _ => hkw,
            fun p => absurd p (by decide), fun p => absurd p (by decide)⟩
        exact enter_happyBlock 29 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | expReq =>
      change EnvOk d 47 env at hok
      change stageMem47.Holds env callE.before at prevMem
      change stageRegs47.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x447ac8 ∨ 0x447ad8 ≤ a) → _ at keepOutU
      have res := load_result_of_history .expand authExp histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond hkdfCert
        (LoadCryptoId.args .expReq d env hok) callObs
      dsimp only [Crypto.operation, Crypto.expandOp, LoadCryptoId.args] at res
      obtain ⟨bs, hbs, hsuc, hbytes⟩ := res
      let env' : LoadEnv := { env with req := bs }
      have heqEnv : ∀ id', id' ≠ .req → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
      have houtM : callOutMem_expandOp_req.Holds env' u :=
        callOutMem_buf_holds (id := .req) (len := 16) (labeledExpand_size_le32 (by decide) (by decide) hbs)
          (by rw [show reg callE.after .r8 = 0x447ac8 from callOutReg] at hbytes; exact hbytes)
      have hmemU : stageMem48.Holds env' u :=
        SymMem.Holds.of_frameCarry callCarryMem_expandOp_req (prevMem.of_env_eq noBuf_expReq.1 heqEnv) houtM keepOutU
      have hregsU : stageRegs48.Holds env' u :=
        SymRegs.Holds.of_calleeSaved callCarryRegs_expandOp_req (prevRegs.of_env_eq noBuf_expReq.2 heqEnv)
          (symReg_eax_zero_of_success hsuc) rspU uCallee
      have hok' : EnvOk d 48 env' :=
        ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hok.dhEq (by decide), fun _ => hok.pkREq (by decide),
          fun _ => hok.eaeEq (by decide), fun _ => hok.shEq (by decide), fun _ => hok.pskEq (by decide),
          fun _ => hok.infoEq (by decide), fun _ => hok.secEq (by decide), fun _ => hok.gKeyEq (by decide),
          fun _ => hok.nonceEq (by decide), fun _ => hok.expEq (by decide), fun _ => hok.kwEq (by decide),
          fun _ => hbs, fun p => absurd p (by decide)⟩
      exact enter_happyBlock 31 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV
    | expRep =>
      change EnvOk d 50 env at hok
      change stageMem50.Holds env callE.before at prevMem
      change stageRegs50.Holds env callE.before at prevRegs
      change ∀ a, 0x4479d0 ≤ a → a < 0x554728 → (a < 0x447ac8 ∨ 0x447ad8 ≤ a) → _ at keepOutU
      have res := load_result_of_history .expand authExp histEq invU'
        (by rw [callPC]; decide) callInfo (by rw [callAfterRIP]; decide) insideU retCond hkdfCert
        (LoadCryptoId.args .expRep d env hok) callObs
      dsimp only [Crypto.operation, Crypto.expandOp, LoadCryptoId.args] at res
      obtain ⟨bs, hbs, hsuc, hbytes⟩ := res
      let env' : LoadEnv := { env with rep := bs }
      have heqEnv : ∀ id', id' ≠ .rep → env'.buf id' = env.buf id' := fun id' hne => by cases id' <;> first | exact (hne rfl).elim | rfl
      have houtM : callOutMem_expandOp_rep.Holds env' u :=
        callOutMem_buf_holds (id := .rep) (len := 16) (labeledExpand_size_le32 (by decide) (by decide) hbs)
          (by rw [show reg callE.after .r8 = 0x447ac8 from callOutReg] at hbytes; exact hbytes)
      have hmemU : stageMem51.Holds env' u :=
        SymMem.Holds.of_frameCarry callCarryMem_expandOp_rep (prevMem.of_env_eq noBuf_expRep.1 heqEnv) houtM keepOutU
      have hregsU : stageRegs51.Holds env' u :=
        SymRegs.Holds.of_calleeSaved callCarryRegs_expandOp_rep (prevRegs.of_env_eq noBuf_expRep.2 heqEnv)
          (symReg_eax_zero_of_success hsuc) rspU uCallee
      have hok' : EnvOk d 51 env' :=
        ⟨hok.keyEq, hok.bodyEq, hok.tag4, fun _ => hok.dhEq (by decide), fun _ => hok.pkREq (by decide),
          fun _ => hok.eaeEq (by decide), fun _ => hok.shEq (by decide), fun _ => hok.pskEq (by decide),
          fun _ => hok.infoEq (by decide), fun _ => hok.secEq (by decide), fun _ => hok.gKeyEq (by decide),
          fun _ => hok.nonceEq (by decide), fun _ => hok.expEq (by decide), fun _ => hok.kwEq (by decide),
          fun _ => hok.reqEq (by decide), fun _ => hbs⟩
      exact enter_happyBlock 33 soloU noChildU stkPop phCont recCont monU hok' hmemU hregsU hripBV

/-! ### Step 3: `sec1Fail`, `openFail`, `failBlock`, and `failJump` -/

private theorem setWidth8_mergeGPR8 (v : BitVec 8) (old : BitVec 64) :
    (mergeGPR 8 v old).setWidth 8 = v := by
  rw [← storedByte_zero_eq_setWidth8, storedByte_mergeGPR8]
  simp only [↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  exact Nat.mod_eq_of_lt v.isLt

private theorem check_s1f0 : checkLoadInsn 0x401f00 (.testR32R32 0xc0) = true := by decide +kernel
private theorem check_s1f1 : checkLoadInsn 0x401f02 (.setccR8 5 0xc0) = true := by decide +kernel
private theorem check_s1f2 : checkLoadInsn 0x401f05 (.cmpM64Imm8 0x48 (.sib 4 none 0 (.d32 0x1e0)) 0x41) = true := by decide +kernel
private theorem check_s1f3 : checkLoadInsn 0x401f0e (.setccR8Rex 5 0x40 0xc5) = true := by decide +kernel
private theorem check_s1f4 : checkLoadInsn 0x401f12 (.orR8R8Rex 0x40 0xc5) = true := by decide +kernel
private theorem check_s1f5 : checkLoadInsn 0x401f15 (.cmpR8Imm8Rex 0x40 0xfd 0x1) = true := by decide +kernel
private theorem check_of0  : checkLoadInsn 0x404d51 (.testR32R32 0xc0) = true := by decide +kernel

private theorem sec1Fail_of_sameView {s u : KernelState} (v : SameProcessView s u)
    (pc : s.RIP ∈ Sec1FailPCs) (st : Sec1FailState s) : Sec1FailState u := by
  have hrip : u.RIP = s.RIP := sameView_rip v
  have hflg : u.RFLAGS = s.RFLAGS := sameView_rflags v
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := sameView_reg v
  simp only [Sec1FailPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    (unfold Sec1FailState at st ⊢; rw [hrip, h1]; rw [h1] at st; simpa only [hreg, hflg] using st)

private theorem step_sec1Fail {base h s w i u es w' f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (rejected : LoadRejected (h ++ [⟨s, .run i, u, es⟩]))
    (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0)
    (pc : s.RIP ∈ Sec1FailPCs) (st : Sec1FailState s) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  simp only [Sec1FailPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x401f00: test %eax, %eax
    rw [Sec1FailState, hpc] at st
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m sel 0x401f00 (.testR32R32 0xc0) check_s1f0 hpc trivial step
    have selU := selected_of_tables sel tab
    have kp := kp_nil holds rfl
    have ripU : u.RIP = 0x401f02 := holds.rip
    have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := by
      have hz : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          (((s.regValue .rax).setWidth 32 &&& (s.regValue .rax).setWidth 32) == 0) := holds.flags.2.2.2.1
      rw [hz, BitVec.and_self]; exact beq_eq_false_iff_ne.mpr st
    exact .sec1Fail (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont rejected
      ((kp 3).trans rbx) ((kp 4).trans rsp) (by rw [ripU]; decide) (by rw [Sec1FailState, ripU]; exact hzf)
  · -- 0x401f02: setne %al
    rw [Sec1FailState, hpc] at st
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m sel 0x401f02 (.setccR8 5 0xc0) check_s1f1 hpc trivial step
    have selU := selected_of_tables sel tab
    have hcond : condHolds 5 (StatusFlags.ofRFLAGS (attemptState s i.bits).RFLAGS) = true := by
      change (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = true; rw [st]; rfl
    have kp : ∀ r : BitVec 5, r ≠ 0 → u.GPR[gprIndex r] = s.GPR[gprIndex r] :=
      kp_reg (n := 64) (d := 0) holds rfl
    have ripU : u.RIP = 0x401f05 := by simpa [LoadOp.effect, atFlags, setccR8Effect] using holds.rip
    have hal : (u.regValue .rax).setWidth 8 = 1 := by
      have hw : u.regValue .rax = mergeGPR 8 (if condHolds 5 (StatusFlags.ofRFLAGS (attemptState s i.bits).RFLAGS) then 1 else 0) (s.regValue .rax) := holds.writes
      rw [hw, hcond]; simp only [↓reduceIte]; exact setWidth8_mergeGPR8 1 _
    exact .sec1Fail (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont rejected
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp)
      (by rw [ripU]; decide) (by rw [Sec1FailState, ripU]; exact hal)
  · -- 0x401f05: cmpq $0x41, 0x1e0(%rsp)
    rw [Sec1FailState, hpc] at st
    have haddr : (AddrMode.sib 4 none 0 (.d32 0x1e0)).addr s (0x401f05 + BitVec.ofNat 64 (4 + (AddrMode.sib 4 none 0 (.d32 0x1e0)).tail.length)) = 0x447bb0 := by
      change s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64 = 0x447bb0; rw [rsp]; decide
    have hmemOk : 0x408000 ≤ ((AddrMode.sib 4 none 0 (.d32 0x1e0)).addr s (0x401f05 + BitVec.ofNat 64 (4 + (AddrMode.sib 4 none 0 (.d32 0x1e0)).tail.length))).toNat ∧
        ((AddrMode.sib 4 none 0 (.d32 0x1e0)).addr s (0x401f05 + BitVec.ofNat 64 (4 + (AddrMode.sib 4 none 0 (.d32 0x1e0)).tail.length))).toNat + 8 ≤ 0x554728 := by
      rw [haddr]; decide
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m sel 0x401f05 (.cmpM64Imm8 0x48 (.sib 4 none 0 (.d32 0x1e0)) 0x41) check_s1f2 hpc hmemOk step
    have selU := selected_of_tables sel tab
    have kp := kp_nil holds rfl
    have ripU : u.RIP = 0x401f0e := holds.rip
    exact .sec1Fail (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont rejected
      ((kp 3).trans rbx) ((kp 4).trans rsp) (by rw [ripU]; decide)
      (by rw [Sec1FailState, ripU]; rw [show u.regValue .rax = s.regValue .rax from kp 0]; exact st)
  · -- 0x401f0e: setne %bpl
    rw [Sec1FailState, hpc] at st
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m sel 0x401f0e (.setccR8Rex 5 0x40 0xc5) check_s1f3 hpc trivial step
    have selU := selected_of_tables sel tab
    have kp : ∀ r : BitVec 5, r ≠ 5 → u.GPR[gprIndex r] = s.GPR[gprIndex r] :=
      kp_reg (n := 64) (d := 5) holds rfl
    have ripU : u.RIP = 0x401f12 := by simpa [LoadOp.effect, atFlags, setccR8Effect] using holds.rip
    have hbpl : (u.regValue .rbp).setWidth 8 = 0 ∨ (u.regValue .rbp).setWidth 8 = 1 := by
      have hw : u.regValue .rbp = mergeGPR 8 (if condHolds 5 (StatusFlags.ofRFLAGS (attemptState s i.bits).RFLAGS) then 1 else 0) (s.regValue .rbp) := holds.writes
      rw [hw, setWidth8_mergeGPR8]
      cases condHolds 5 (StatusFlags.ofRFLAGS (attemptState s i.bits).RFLAGS) <;> simp
    exact .sec1Fail (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont rejected
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp)
      (by rw [ripU]; decide) (by rw [Sec1FailState, ripU]; exact ⟨by rw [show u.regValue .rax = s.regValue .rax from kp 0 (by decide)]; exact st, hbpl⟩)
  · -- 0x401f12: or %al, %bpl
    rw [Sec1FailState, hpc] at st
    obtain ⟨hal, hbpl⟩ := st
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m sel 0x401f12 (.orR8R8Rex 0x40 0xc5) check_s1f4 hpc trivial step
    have selU := selected_of_tables sel tab
    have kp := kp_reg holds 5 rfl
    have ripU : u.RIP = 0x401f15 := holds.rip
    have hbpl1 : (u.regValue .rbp).setWidth 8 = 1 := by
      have hw : u.regValue .rbp = mergeGPR 8 ((s.regValue .rbp).setWidth 8 ||| (s.regValue .rax).setWidth 8) (s.regValue .rbp) := holds.writes
      rw [hw, setWidth8_mergeGPR8, hal]
      rcases hbpl with h0 | h0 <;> rw [h0] <;> decide
    exact .sec1Fail (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont rejected
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp)
      (by rw [ripU]; decide) (by rw [Sec1FailState, ripU]; exact hbpl1)
  · -- 0x401f15: cmp $1, %bpl
    rw [Sec1FailState, hpc] at st
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m sel 0x401f15 (.cmpR8Imm8Rex 0x40 0xfd 0x1) check_s1f5 hpc trivial step
    have selU := selected_of_tables sel tab
    have kp := kp_nil holds rfl
    have ripU : u.RIP = 0x401f19 := holds.rip
    have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true := by
      have hz : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rbp).setWidth 8 - (1 : BitVec 8).signExtend 8 == 0) :=
        holds.flags.2.2.2.1
      rw [hz, st]; decide
    exact .sec1Fail (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont rejected
      ((kp 3).trans rbx) ((kp 4).trans rsp) (by rw [ripU]; decide)
      (by rw [Sec1FailState, ripU]; exact ⟨by rw [show u.regValue .rbp = s.regValue .rbp from kp 5]; exact st, hzf⟩)
  · -- 0x401f19: je 0x401f36 -> fblkSec1
    rw [Sec1FailState, hpc] at st
    obtain ⟨hbpl, hzf⟩ := st
    obtain ⟨_, selU, _, _, kp, ripU⟩ := loadJump_step (pc := 0x401f19) (jf := .jcc8 4 0x1b) (by simp [loadJumps]) m sel hpc step
    have hdest : u.RIP = 0x401f36 := by simp [jumpNextPC, condHolds, hzf, branchTarget] at ripU; exact ripU
    have rbxU : u.regValue .rbx = 0x44e040 := (kp 3).trans rbx
    have rspU : u.regValue .rsp = 0x4479d0 := (kp 4).trans rsp
    have bplU : storedByte (u.GPR[5]) 0 = 1 := by
      apply UInt8.eq_of_toBitVec_eq
      rw [storedByte_zero_eq_setWidth8]
      exact (congrArg (BitVec.setWidth 8) (show u.GPR[5] = s.GPR[5] from kp 5)).trans hbpl
    have hrF : fblkSec1.initSt.regs.Holds dummyEnv u := by
      intro r
      have h16 : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
                 r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 := by omega
      rcases h16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp only [h, fblkSec1, SymRegs.get, SymReg.Holds, SymByte.ByteHolds]
      all_goals first | trivial | exact rbxU | exact rspU | exact ⟨bplU, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    exact .failBlock .fSec1 0 (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont rejected
      (SymBlock.enter LoadFailId.fSec1.check LoadFailId.fSec1.ne hdest ⟨hrF, (fun _ h => by cases h), (fun _ h => by cases h)⟩)

private theorem step_openFail {base h s w i u es w' f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (rejected : LoadRejected (h ++ [⟨s, .run i, u, es⟩]))
    (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0)
    (atPC : (s.RIP = 0x404d51 ∧ (s.regValue .rax).setWidth 32 ≠ 0) ∨
      (s.RIP = 0x404d53 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false)) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  rcases atPC with ⟨hpc, hnz⟩ | ⟨hpc, hzf⟩
  · obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m sel 0x404d51 (.testR32R32 0xc0) check_of0 hpc trivial step
    have selU := selected_of_tables sel tab
    have kp := kp_nil holds rfl
    have ripU : u.RIP = 0x404d53 := holds.rip
    have hzfU : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := by
      have hz : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          (((s.regValue .rax).setWidth 32 &&& (s.regValue .rax).setWidth 32) == 0) := holds.flags.2.2.2.1
      rw [hz, BitVec.and_self]; exact beq_eq_false_iff_ne.mpr hnz
    exact .openFail (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont rejected
      ((kp 3).trans rbx) ((kp 4).trans rsp) (.inr ⟨ripU, hzfU⟩)
  · obtain ⟨_, selU, _, _, kp, ripU⟩ := loadJump_step (pc := 0x404d53) (jf := .jcc32 4 0x105) (by simp [loadJumps]) m sel hpc step
    have hdest : u.RIP = 0x404d59 := by simp [jumpNextPC, condHolds, hzf] at ripU; exact ripU
    have rbxU : u.regValue .rbx = 0x44e040 := (kp 3).trans rbx
    have rspU : u.regValue .rsp = 0x4479d0 := (kp 4).trans rsp
    have hrF : fblkOpen1.initSt.regs.Holds dummyEnv u := by
      intro r
      have h16 : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
                 r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 := by omega
      rcases h16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp only [h, fblkOpen1, SymRegs.get, SymReg.Holds]
      all_goals first | trivial | exact rbxU | exact rspU
    exact .failBlock .fOpen1 0 (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont rejected
      (SymBlock.enter LoadFailId.fOpen1.check LoadFailId.fOpen1.ne hdest ⟨hrF, (fun _ h => by cases h), (fun _ h => by cases h)⟩)

private theorem failId_end_rbx (fid : LoadFailId) : fid.blk.endSt.regs.get 3 = .const64 0x44e040 := by
  cases fid <;> rfl
private theorem failId_end_rsp (fid : LoadFailId) : fid.blk.endSt.regs.get 4 = .const64 0x4479d0 := by
  cases fid <;> rfl

private theorem step_failBlock {base h s w i u es w'} {fid : LoadFailId} {idx f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (rejected : LoadRejected (h ++ [⟨s, .run i, u, es⟩]))
    (hat : fid.blk.At dummyEnv s idx) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨_, selU, _, stkEq, _, hnext⟩ := SymBlock.step fid.check inv.endpoint.refined.machine sel hat step
  rcases hnext with hat' | ⟨hrip, hend⟩
  · exact .failBlock fid (idx + 1) (solo_of_selected invU selU noChildU) noChildU
      f_phase f_rec (stkEq.trans stk) phCont recCont rejected hat'
  · exact .failJump fid (solo_of_selected invU selU noChildU) noChildU
      f_phase f_rec (stkEq.trans stk) phCont recCont rejected
      (symReg_eq_of_holds (k := 3) (by decide) hend.1 (failId_end_rbx fid))
      (symReg_eq_of_holds (k := 4) (by decide) hend.1 (failId_end_rsp fid))
      hend.2.2 hrip

private theorem step_failJump {base h s w i u es w'} {fid : LoadFailId} {f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (rejected : LoadRejected (h ++ [⟨s, .run i, u, es⟩]))
    (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0)
    (hzf : zfHolds s fid.blk.endSt.zf) (atPC : s.RIP = BitVec.ofNat 64 fid.blk.endPC) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  cases fid with
  | f2973 =>
    obtain ⟨_, selU, _, _, _, ripU⟩ := loadJump_step (pc := 0x402a59) (jf := .jcc32 4 0x2d7e) (by simp [loadJumps]) m sel atPC step
    have hz : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true := hzf true rfl
    have hdest : u.RIP = 0x4057dd := by simp [jumpNextPC, condHolds, hz, branchTarget] at ripU; exact ripU
    exact .epilogue false (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [atPC]; decide +kernel)).trans stk) phCont recCont rejected
      (fun h => by cases h) (by rw [hdest]; decide) (fun h => (h hdest).elim) (fun _ => rfl)
  | fSec1 =>
    obtain ⟨_, selU, _, _, kp, ripU⟩ := loadJump_step (pc := 0x402181) (jf := .jcc32 5 0x7ec) (by simp [loadJumps]) m sel atPC step
    have hz : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := hzf false rfl
    have hdest : u.RIP = 0x402973 := by simp [jumpNextPC, condHolds, hz, branchTarget] at ripU; exact ripU
    have rbxU : u.regValue .rbx = 0x44e040 := (kp 3).trans rbx
    have rspU : u.regValue .rsp = 0x4479d0 := (kp 4).trans rsp
    have hrF : fblk2973.initSt.regs.Holds dummyEnv u := by
      intro r
      have h16 : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
                 r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 := by omega
      rcases h16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp only [h, fblk2973, SymRegs.get, SymReg.Holds]
      all_goals first | trivial | exact rbxU | exact rspU
    exact .failBlock .f2973 0 (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [atPC]; decide +kernel)).trans stk) phCont recCont rejected
      (SymBlock.enter LoadFailId.f2973.check LoadFailId.f2973.ne hdest ⟨hrF, (fun _ h => by cases h), (fun _ h => by cases h)⟩)
  | fOpen1 =>
    obtain ⟨_, selU, _, _, kp, ripU⟩ := loadJump_step (pc := 0x404e59) (jf := .jmp32 0x43e) (by simp [loadJumps]) m sel atPC step
    have hdest : u.RIP = 0x40529c := ripU.trans (by simp [jumpNextPC, branchTarget])
    have rbxU : u.regValue .rbx = 0x44e040 := (kp 3).trans rbx
    have rspU : u.regValue .rsp = 0x4479d0 := (kp 4).trans rsp
    have hrF : fblkOpen2.initSt.regs.Holds dummyEnv u := by
      intro r
      have h16 : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
                 r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 := by omega
      rcases h16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp only [h, fblkOpen2, SymRegs.get, SymReg.Holds]
      all_goals first | trivial | exact rbxU | exact rspU
    exact .failBlock .fOpen2 0 (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [atPC]; decide +kernel)).trans stk) phCont recCont rejected
      (SymBlock.enter LoadFailId.fOpen2.check LoadFailId.fOpen2.ne hdest ⟨hrF, (fun _ h => by cases h), (fun _ h => by cases h)⟩)
  | fOpen2 =>
    obtain ⟨_, selU, _, _, kp, ripU⟩ := loadJump_step (pc := 0x40557c) (jf := .jmp32 0xffffd352) (by simp [loadJumps]) m sel atPC step
    have hdest : u.RIP = 0x4028d3 := ripU.trans (by simp [jumpNextPC, branchTarget])
    have rbxU : u.regValue .rbx = 0x44e040 := (kp 3).trans rbx
    have rspU : u.regValue .rsp = 0x4479d0 := (kp 4).trans rsp
    have hrF : fblk28d3.initSt.regs.Holds dummyEnv u := by
      intro r
      have h16 : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
                 r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 := by omega
      rcases h16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp only [h, fblk28d3, SymRegs.get, SymReg.Holds]
      all_goals first | trivial | exact rbxU | exact rspU
    exact .failBlock .f28d3 0 (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [atPC]; decide +kernel)).trans stk) phCont recCont rejected
      (SymBlock.enter LoadFailId.f28d3.check LoadFailId.f28d3.ne hdest ⟨hrF, (fun _ h => by cases h), (fun _ h => by cases h)⟩)
  | f28d3 =>
    obtain ⟨_, selU, _, _, _, ripU⟩ := loadJump_step (pc := 0x402a59) (jf := .jcc32 4 0x2d7e) (by simp [loadJumps]) m sel atPC step
    have hz : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true := hzf true rfl
    have hdest : u.RIP = 0x4057dd := by simp [jumpNextPC, condHolds, hz, branchTarget] at ripU; exact ripU
    exact .epilogue false (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [atPC]; decide +kernel)).trans stk) phCont recCont rejected
      (fun h => by cases h) (by rw [hdest]; decide) (fun h => (h hdest).elim) (fun _ => rfl)

/-! ### Step 4: `epilogue`, `recordDone`, `wipe`, `mainAfter`, `openCall`, `openPost`, `postStore` -/

private theorem loadOutcomeMon_snoc {isOk h e} (hm : loadOutcomeMon isOk h)
    (noCall : e.call = none) (esNil : e.events = [])
    (nsmEq : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    loadOutcomeMon isOk (h ++ [e]) :=
  loadOutcomeMon_of_session hm (loadMonAt_snoc_silent noCall (by simp [esNil]) nsmEq)

private theorem step_epilogue {h s} (liveFrames : LiveFrames h s)
    (retAligned : Control.selected s → Census.Prov.RetAlignedAt h s)
    {base w i u es w' isOk f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400fd3)
    (mon : loadOutcomeMon isOk h) (stored : LoadStored isOk h s) (pc : s.RIP ∈ EpiloguePCs)
    (hval : s.RIP ≠ 0x4057dd → s.regValue .rax = loadOutcomeVal isOk)
    (hfail : s.RIP = 0x4057dd → isOk = false) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have popStep (row : GateEffectSite) (dst : BitVec 5) (hdst : dst ≠ 0) (hpc : s.RIP = row.pc)
      (hne : row.pc ≠ 0x4057dd) (hnext : row.pc + BitVec.ofNat 64 row.bytes.length ∈ EpiloguePCs)
      (hnextNe : row.pc + BitVec.ofNat 64 row.bytes.length ≠ 0x4057dd)
      (noMem : ∀ st', (row.effect st').writes.flatMap writeBytes = [])
      (hrip : ∀ st', (row.effect st').rip = row.pc + BitVec.ofNat 64 row.bytes.length)
      (hwr : ∀ st', ∃ v1 v2 : BitVec 64, (row.effect st').writes =
        [⟨(Operand.reg dst : Operand 64), v1⟩, ⟨(Operand.reg 4 : Operand 64), v2⟩])
      (keeps : gateKeepsFrames row.pc.toNat = true) :
      SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step row noMem hrip m sel hpc step
    obtain ⟨_, _, hw⟩ := hwr (attemptState s i.bits)
    have kp := kp_reg_reg holds dst 4 hw
    have haxU : u.regValue .rax = loadOutcomeVal isOk := (kp 0 hdst.symm (by decide)).trans (hval (hpc ▸ hne))
    exact .epilogue isOk (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (hpc ▸ keeps)).trans stk) phCont recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext) (ripU ▸ hnext) (fun _ => haxU)
      (fun h => (hnextNe (ripU.symm.trans h)).elim)
  simp only [EpiloguePCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x4057dd: mov $-1, %rax
    have hisF : isOk = false := hfail hpc
    subst hisF
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row4057dd (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have hax : u.regValue .rax = loadOutcomeVal false := by
      have hw : u.regValue .rax = (0xffffffff : BitVec 32).signExtend 64 := holds.writes
      rw [hw]; decide
    exact .epilogue false (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext]))
      (fun h => by cases h) (by rw [ripU]; decide) (fun _ => hax) (fun _ => rfl)
  · -- 0x4057e4: add $0x5f8, %rsp
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row4057e4 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 4 rfl
    exact .epilogue isOk (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext) (by rw [ripU]; decide)
      (fun _ => (kp 0 (by decide)).trans (hval (by rw [hpc]; decide)))
      (fun h => by rw [ripU] at h; cases h)
  · exact popStep ReqEndRows.row4057eb 3 (by decide) hpc (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, _, rfl⟩) (by decide +kernel)
  · exact popStep ReqEndRows.row4057ec 12 (by decide) hpc (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, _, rfl⟩) (by decide +kernel)
  · exact popStep ReqEndRows.row4057ee 13 (by decide) hpc (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, _, rfl⟩) (by decide +kernel)
  · exact popStep ReqEndRows.row4057f0 14 (by decide) hpc (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, _, rfl⟩) (by decide +kernel)
  · exact popStep ReqEndRows.row4057f2 15 (by decide) hpc (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, _, rfl⟩) (by decide +kernel)
  · exact popStep ReqEndRows.row4057f4 5 (by decide) hpc (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, _, rfl⟩) (by decide +kernel)
  · -- 0x4057f5: ret -> 0x400025
    obtain ⟨esNil, selU, ripU, ext, kp, stkU⟩ :=
      load_ret_step liveFrames retAligned (retPC := 0x4057f5) (by decide) inv sel hpc stk step
    have hrip25 : u.RIP = 0x400025 := ripU.trans phCont
    have haxU : u.regValue .rax = loadOutcomeVal isOk := (kp 0 (by decide)).trans (hval (by rw [hpc]; decide))
    exact .recordDone isOk (solo_of_selected invU selU noChildU) noChildU f_rec stkU recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext) (by rw [hrip25]; decide)
      (by rw [hrip25]; simp [haxU])

private theorem step_recordDone {h s} (frames : Sub.Pid1Stack.Pid1Frames h s) (liveFrames : LiveFrames h s)
    (retAligned : Control.selected s → Census.Prov.RetAlignedAt h s)
    {base w i u es w' isOk f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_rec :: base) (recCont : f_rec.continuation = 0x400fd3)
    (mon : loadOutcomeMon isOk h) (stored : LoadStored isOk h s) (pc : s.RIP ∈ RecordDonePCs)
    (hval : if s.RIP ∈ ([0x400025, 0x400028, 0x40002a, 0x400046] : List (BitVec 64))
      then s.regValue .rax = loadOutcomeVal isOk else s.regValue .r11 = loadOutcomeVal isOk) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  simp only [RecordDonePCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x400025: mov %r12, %rsp
    have hax : s.regValue .rax = loadOutcomeVal isOk := by simpa [hpc] using hval
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row400025 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have ripU' : u.RIP = 0x400028 := ripU
    have kp := kp_reg holds 4 rfl
    exact .recordDone isOk (solo_of_selected invU selU noChildU) noChildU f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext) (by rw [ripU']; decide)
      (by rw [ripU']; rw [ite_eq_left_iff.mpr (fun h => (h (by decide)).elim)]; exact (kp 0 (by decide)).trans hax)
  · -- 0x400028: pop %r12
    have hax : s.regValue .rax = loadOutcomeVal isOk := by simpa [hpc] using hval
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row400028 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have ripU' : u.RIP = 0x40002a := ripU
    have kp := kp_reg_reg holds 12 4 rfl
    exact .recordDone isOk (solo_of_selected invU selU noChildU) noChildU f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext) (by rw [ripU']; decide)
      (by rw [ripU']; rw [ite_eq_left_iff.mpr (fun h => (h (by decide)).elim)]; exact (kp 0 (by decide) (by decide)).trans hax)
  · -- 0x40002a: mov %rax, %r11
    have hax : s.regValue .rax = loadOutcomeVal isOk := by simpa [hpc] using hval
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row40002a (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have ripU' : u.RIP = 0x40002d := ripU
    have hr11 : u.regValue .r11 = loadOutcomeVal isOk := holds.writes.trans hax
    exact .recordDone isOk (solo_of_selected invU selU noChildU) noChildU f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext) (by rw [ripU']; decide)
      (by rw [ripU']; simp only [List.mem_cons, List.not_mem_nil, or_false]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; exact hr11)
  · -- 0x40002d: lea ..., %rdi
    have hr11 : s.regValue .r11 = loadOutcomeVal isOk := by simpa [hpc] using hval
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row40002d (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have ripU' : u.RIP = 0x400034 := ripU
    have kp := kp_reg holds 7 rfl
    exact .recordDone isOk (solo_of_selected invU selU noChildU) noChildU f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext) (by rw [ripU']; decide)
      (by rw [ripU']; simp only [List.mem_cons, List.not_mem_nil, or_false]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; exact (kp 11 (by decide)).trans hr11)
  · -- 0x400034: mov $0x8000, %ecx
    have hr11 : s.regValue .r11 = loadOutcomeVal isOk := by simpa [hpc] using hval
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row400034 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have ripU' : u.RIP = 0x400039 := ripU
    have kp := kp_reg holds 1 rfl
    exact .recordDone isOk (solo_of_selected invU selU noChildU) noChildU f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext) (by rw [ripU']; decide)
      (by rw [ripU']; simp only [List.mem_cons, List.not_mem_nil, or_false]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; exact (kp 11 (by decide)).trans hr11)
  · -- 0x400039: xor %eax, %eax
    have hr11 : s.regValue .r11 = loadOutcomeVal isOk := by simpa [hpc] using hval
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row400039 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have ripU' : u.RIP = 0x40003b := ripU
    have kp := kp_reg holds 0 rfl
    exact .recordDone isOk (solo_of_selected invU selU noChildU) noChildU f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext) (by rw [ripU']; decide)
      (by rw [ripU']; simp only [List.mem_cons, List.not_mem_nil, or_false]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; exact (kp 11 (by decide)).trans hr11)
  · -- 0x40003b: rep stosq
    have hr11 : s.regValue .r11 = loadOutcomeVal isOk := by simpa [hpc] using hval
    obtain ⟨esNil, selU, ripU, hr11U, hnsm⟩ := record_stosq_step_r11 m sel hpc step
    have hr11' : u.regValue .r11 = loadOutcomeVal isOk := hr11U.trans hr11
    have keep := keep_of_writeSpec WriteCensus.SpecialRows.w40003b inv sel hpc step
      (record_stos_apart inv sel hpc)
    exact .recordDone isOk (solo_of_selected invU selU noChildU) noChildU f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) recCont
      (loadOutcomeMon_snoc mon rfl esNil hnsm)
      (stored.of_keep (e := ⟨s, .run i, u, es⟩) m sel invU.endpoint.refined.machine selU rfl esNil hnsm keep)
      (by rcases ripU with r | r <;> rw [r] <;> decide)
      (by rcases ripU with r | r <;> rw [r] <;> simp [hr11'])
  · -- 0x40003e: call 0x400047
    have hr11 : s.regValue .r11 = loadOutcomeVal isOk := by simpa [hpc] using hval
    obtain ⟨esNil, selU, ripU, _, _, kp, ext, stkU⟩ :=
      direct_call_with_slot (dest := 0x400047) m sel (by rw [hpc]; decide +kernel) (by rw [hpc]; decide +kernel) step
    subst esNil
    have keep := keep_of_writeSpec WriteCensus.W400014.write40003e inv sel hpc step
      (call_40003e_apart frames sel hpc)
    exact .wipe isOk (solo_of_selected invU selU noChildU) noChildU ⟨⟨s, .run i, u, []⟩, 5⟩ f_rec
      (stk ▸ stkU) (by simp [CallFrame.continuation, hpc]) recCont
      (loadOutcomeMon_snoc mon rfl rfl (by rw [ext]))
      (stored.of_keep (e := ⟨s, .run i, u, []⟩) m sel invU.endpoint.refined.machine selU rfl rfl
        (by rw [ext]) keep) (by rw [ripU]; decide)
      ((kp 11 (by decide)).trans hr11)
  · -- 0x400043: mov %r11, %rax
    have hr11 : s.regValue .r11 = loadOutcomeVal isOk := by simpa [hpc] using hval
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row400043 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have ripU' : u.RIP = 0x400046 := ripU
    have haxU : u.regValue .rax = loadOutcomeVal isOk := holds.writes.trans hr11
    exact .recordDone isOk (solo_of_selected invU selU noChildU) noChildU f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext) (by rw [ripU']; decide)
      (by rw [ripU']; rw [ite_eq_left_iff.mpr (fun h => (h (by decide)).elim)]; exact haxU)
  · -- 0x400046: ret -> 0x400fd3
    have hax : s.regValue .rax = loadOutcomeVal isOk := by simpa [hpc] using hval
    obtain ⟨esNil, selU, ripU, ext, kp, stkU⟩ :=
      load_ret_step liveFrames retAligned (retPC := 0x400046) (by decide) inv sel hpc stk step
    exact .mainAfter isOk (solo_of_selected invU selU noChildU) noChildU stkU
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext)
      (.inl ⟨ripU.trans recCont, (kp 0 (by decide)).trans hax⟩)

private theorem step_wipe {h s} (liveFrames : LiveFrames h s)
    (retAligned : Control.selected s → Census.Prov.RetAlignedAt h s)
    {base w i u es w' isOk f_wipe f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_wipe :: f_rec :: base)
    (wipeCont : f_wipe.continuation = 0x400043) (recCont : f_rec.continuation = 0x400fd3)
    (mon : loadOutcomeMon isOk h) (stored : LoadStored isOk h s) (pc : s.RIP ∈ LoadWipePCs)
    (hr11 : s.regValue .r11 = loadOutcomeVal isOk) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have plainWipe (row : GateEffectSite) (dst : BitVec 5) (hdst : dst ≠ 11) (hpc : s.RIP = row.pc)
      (hnext : row.pc + BitVec.ofNat 64 row.bytes.length ∈ LoadWipePCs)
      (noMem : ∀ st', (row.effect st').writes.flatMap writeBytes = [])
      (hrip : ∀ st', (row.effect st').rip = row.pc + BitVec.ofNat 64 row.bytes.length)
      (hwr : ∀ st', ∃ v : BitVec 64, (row.effect st').writes = [⟨(Operand.reg dst : Operand 64), v⟩])
      (keeps : gateKeepsFrames row.pc.toNat = true) :
      SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step row noMem hrip m sel hpc step
    obtain ⟨_, hw⟩ := hwr (attemptState s i.bits)
    have kp := kp_reg holds dst hw
    exact .wipe isOk (solo_of_selected invU selU noChildU) noChildU f_wipe f_rec
      ((keep_stk (hpc ▸ keeps)).trans stk) wipeCont recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext) (ripU ▸ hnext)
      ((kp 11 hdst.symm).trans hr11)
  simp only [LoadWipePCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · exact plainWipe ReqEndRows.row400047 0 (by decide) hpc (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) (by decide +kernel)
  · exact plainWipe ReqEndRows.row400049 7 (by decide) hpc (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) (by decide +kernel)
  · exact plainWipe ReqEndRows.row400050 1 (by decide) hpc (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) (by decide +kernel)
  · exact plainWipe ReqEndRows.row400057 1 (by decide) hpc (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) (by decide +kernel)
  · obtain ⟨esNil, selU, ripU, hr11U, hnsm⟩ := image_wipe_run_r11 m sel .p256 (by decide) hpc step
    have keep := keep_of_writeSpec WriteCensus.SpecialRows.w40005a inv sel hpc step
      (image_stos_apart .p256 (by decide) inv sel hpc)
    exact .wipe isOk (solo_of_selected invU selU noChildU) noChildU f_wipe f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) wipeCont recCont
      (loadOutcomeMon_snoc mon rfl esNil hnsm)
      (stored.of_keep (e := ⟨s, .run i, u, es⟩) m sel invU.endpoint.refined.machine selU rfl esNil hnsm keep)
      (by rcases ripU with r | r <;> rw [r, hpc] <;> decide) (hr11U.trans hr11)
  · exact plainWipe ReqEndRows.row40005c 7 (by decide) hpc (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) (by decide +kernel)
  · exact plainWipe ReqEndRows.row400063 1 (by decide) hpc (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) (by decide +kernel)
  · exact plainWipe ReqEndRows.row40006a 1 (by decide) hpc (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) (by decide +kernel)
  · obtain ⟨esNil, selU, ripU, hr11U, hnsm⟩ := image_wipe_run_r11 m sel .hkdf (by decide) hpc step
    have keep := keep_of_writeSpec WriteCensus.SpecialRows.w40006d inv sel hpc step
      (image_stos_apart .hkdf (by decide) inv sel hpc)
    exact .wipe isOk (solo_of_selected invU selU noChildU) noChildU f_wipe f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) wipeCont recCont
      (loadOutcomeMon_snoc mon rfl esNil hnsm)
      (stored.of_keep (e := ⟨s, .run i, u, es⟩) m sel invU.endpoint.refined.machine selU rfl esNil hnsm keep)
      (by rcases ripU with r | r <;> rw [r, hpc] <;> decide) (hr11U.trans hr11)
  · exact plainWipe ReqEndRows.row40006f 7 (by decide) hpc (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) (by decide +kernel)
  · exact plainWipe ReqEndRows.row400076 1 (by decide) hpc (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) (by decide +kernel)
  · exact plainWipe ReqEndRows.row40007d 1 (by decide) hpc (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) (by decide +kernel)
  · obtain ⟨esNil, selU, ripU, hr11U, hnsm⟩ := image_wipe_run_r11 m sel .aes (by decide) hpc step
    have keep := keep_of_writeSpec WriteCensus.SpecialRows.w400080 inv sel hpc step
      (image_stos_apart .aes (by decide) inv sel hpc)
    exact .wipe isOk (solo_of_selected invU selU noChildU) noChildU f_wipe f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) wipeCont recCont
      (loadOutcomeMon_snoc mon rfl esNil hnsm)
      (stored.of_keep (e := ⟨s, .run i, u, es⟩) m sel invU.endpoint.refined.machine selU rfl esNil hnsm keep)
      (by rcases ripU with r | r <;> rw [r, hpc] <;> decide) (hr11U.trans hr11)
  · -- 0x400082: ret -> 0x400043
    obtain ⟨esNil, selU, ripU, ext, kp, stkU⟩ :=
      load_ret_step liveFrames retAligned (retPC := 0x400082) (by decide) inv sel hpc stk step
    have hrip43 : u.RIP = 0x400043 := ripU.trans wipeCont
    exact .recordDone isOk (solo_of_selected invU selU noChildU) noChildU f_rec stkU recCont
      (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext) (by rw [hrip43]; decide)
      (by rw [hrip43]; simp only [List.mem_cons, List.not_mem_nil, or_false]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; exact (kp 11 (by decide)).trans hr11)

private theorem check_main0 : checkLoadInsn 0x400fd3 (.testR64R64 0x48 0xc0) = true := by decide +kernel
private theorem check_post0 : checkLoadInsn 0x400fe1 (.cmpR64Imm8 0x48 0xf8 0xfc) = true := by decide +kernel
private theorem check_post1 : checkLoadInsn 0x400fe7 (.cmpRaxImm32 0x48 0x7fffffff) = true := by decide +kernel

private theorem step_mainAfter {base h s w i u es w' isOk}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = base) (mon : loadOutcomeMon isOk h) (stored : LoadStored isOk h s)
    (atPC : (s.RIP = 0x400fd3 ∧ s.regValue .rax = loadOutcomeVal isOk) ∨
      (s.RIP = 0x400fd6 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).SF = !isOk) ∨
      (s.RIP = 0x400fdc ∧ isOk = true)) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  rcases atPC with ⟨hpc, hax⟩ | ⟨hpc, hsf⟩ | ⟨hpc, hisT⟩
  · -- 0x400fd3: test %rax, %rax
    obtain ⟨esNil, hnsm, tab, holds, _⟩ := LoadOp.step m sel 0x400fd3 (.testR64R64 0x48 0xc0) check_main0 hpc trivial step
    have selU := selected_of_tables sel tab
    have ripU : u.RIP = 0x400fd6 := holds.rip
    have hsfU : (StatusFlags.ofRFLAGS u.RFLAGS).SF = !isOk := by
      have hs : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb :=
        holds.flags.2.2.2.2.1
      rw [hs, BitVec.and_self, hax]
      cases isOk <;> decide
    have keep := keep_of_writeSpec WriteCensus.W400980P2.write400fd3 inv sel hpc step
      (fun _ _ _ no => no)
    exact .mainAfter isOk (solo_of_selected invU selU noChildU) noChildU
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      (loadOutcomeMon_snoc mon rfl esNil hnsm)
      (stored.of_keep (e := ⟨s, .run i, u, es⟩) m sel invU.endpoint.refined.machine selU rfl esNil hnsm keep)
      (.inr (.inl ⟨ripU, hsfU⟩))
  · -- 0x400fd6: js 0x40114b
    obtain ⟨esNil, selU, ext, _, _, ripU⟩ := loadJump_step (pc := 0x400fd6) (jf := .jcc32 8 0x16f) (by simp [loadJumps]) m sel hpc step
    cases isOk with
    | false =>
      have hcond : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = true := hsf
      have hdest : u.RIP = 0x40114b := by unfold jumpNextPC at ripU; dsimp only at ripU; rw [hcond] at ripU; exact ripU.trans (by decide)
      exact (load_enterSite_some_at_stop selU (.inl hdest) notStop).elim
    | true =>
      have hcond : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := hsf
      have hdest : u.RIP = 0x400fdc := by unfold jumpNextPC at ripU; dsimp only at ripU; rw [hcond] at ripU; exact ripU.trans (by decide)
      exact .mainAfter true (solo_of_selected invU selU noChildU) noChildU
        ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
        (loadOutcomeMon_snoc mon rfl esNil (by rw [ext])) (stored.of_ext rfl esNil ext)
        (.inr (.inr ⟨hdest, rfl⟩))
  · -- 0x400fdc: call 0x4003b0
    subst hisT
    obtain ⟨esNil, selU, ripU, _, _, _, ext, stkU⟩ :=
      direct_call_with_slot (dest := 0x4003b0) m sel (by rw [hpc]; decide +kernel) (by rw [hpc]; decide +kernel) step
    subst esNil
    exact .openCall (solo_of_selected invU selU noChildU) noChildU ⟨⟨s, .run i, u, []⟩, 5⟩
      (stk ▸ stkU) (by simp [CallFrame.continuation, hpc])
      (loadOutcomeMon_snoc mon rfl rfl (by rw [ext]))
      (by rw [ripU]; decide) (by rw [OpenCallState, ripU]; trivial)

private theorem openCall_of_sameView {s u : KernelState} (v : SameProcessView s u)
    (pc : s.RIP ∈ OpenCallPCs) (st : OpenCallState s) : OpenCallState u := by
  have hrip : u.RIP = s.RIP := sameView_rip v
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := sameView_reg v
  simp only [OpenCallPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h1 | h1 | h1 | h1 | h1 <;>
    (unfold OpenCallState at st ⊢; rw [hrip, h1]; rw [h1] at st; simpa only [hreg] using st)

private theorem step_openCall {base h s w i u es w' f_open}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_open :: base) (openCont : f_open.continuation = 0x400fe1)
    (mon : ∃ kw keys, (monAt installed h).session.phase = .creating kw keys)
    (pc : s.RIP ∈ OpenCallPCs) (st : OpenCallState s) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  simp only [OpenCallPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc
  · -- 0x4003b0: mov $0x4070ef, %rdi
    obtain ⟨esNil, hnsm, tab, holds, _⟩ := LoadOp.step m sel 0x4003b0 (.movR64Imm32 0x48 0xc7 0x4070ef) check_open_mov0 hpc trivial step
    have selU := selected_of_tables sel tab
    have ripU : u.RIP = 0x4003b7 := holds.rip
    exact .openCall (solo_of_selected invU selU noChildU) noChildU f_open
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) openCont
      (by rw [loadMonAt_snoc_silent rfl (by simp [esNil]) hnsm]; exact mon)
      (by rw [ripU]; decide) (by rw [OpenCallState, ripU]; exact holds.writes)
  · -- 0x4003b7: mov $0x800c1, %esi
    rw [OpenCallState, hpc] at st
    obtain ⟨esNil, hnsm, tab, holds, _⟩ := LoadOp.step m sel 0x4003b7 (.movR32Imm32 0xbe 0x800c1) check_open_mov1 hpc trivial step
    have selU := selected_of_tables sel tab
    have kp := kp_reg holds 6 rfl
    have ripU : u.RIP = 0x4003bc := holds.rip
    exact .openCall (solo_of_selected invU selU noChildU) noChildU f_open
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) openCont
      (by rw [loadMonAt_snoc_silent rfl (by simp [esNil]) hnsm]; exact mon)
      (by rw [ripU]; decide) (by rw [OpenCallState, ripU]; exact ⟨(kp 7 (by decide)).trans st, holds.writes⟩)
  · -- 0x4003bc: mov $0x124, %edx
    rw [OpenCallState, hpc] at st
    obtain ⟨esNil, hnsm, tab, holds, _⟩ := LoadOp.step m sel 0x4003bc (.movR32Imm32 0xba 0x124) check_open_mov2 hpc trivial step
    have selU := selected_of_tables sel tab
    have kp := kp_reg holds 2 rfl
    have ripU : u.RIP = 0x4003c1 := holds.rip
    exact .openCall (solo_of_selected invU selU noChildU) noChildU f_open
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) openCont
      (by rw [loadMonAt_snoc_silent rfl (by simp [esNil]) hnsm]; exact mon)
      (by rw [ripU]; decide) (by rw [OpenCallState, ripU]; exact ⟨(kp 7 (by decide)).trans st.1, (kp 6 (by decide)).trans st.2, holds.writes⟩)
  · -- 0x4003c1: mov $2, %eax
    rw [OpenCallState, hpc] at st
    obtain ⟨esNil, hnsm, tab, holds, _⟩ := LoadOp.step m sel 0x4003c1 (.movR32Imm32 0xb8 0x2) check_open_mov3 hpc trivial step
    have selU := selected_of_tables sel tab
    have kp := kp_reg holds 0 rfl
    have ripU : u.RIP = 0x4003c6 := holds.rip
    exact .openCall (solo_of_selected invU selU noChildU) noChildU f_open
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) openCont
      (by rw [loadMonAt_snoc_silent rfl (by simp [esNil]) hnsm]; exact mon)
      (by rw [ripU]; decide) (by rw [OpenCallState, ripU]; exact ⟨(kp 7 (by decide)).trans st.1, (kp 6 (by decide)).trans st.2.1, (kp 2 (by decide)).trans st.2.2, holds.writes⟩)
  · -- 0x4003c6: syscall -> openPending
    rw [OpenCallState, hpc] at st
    obtain ⟨hdi, hsi, hdx, hax⟩ := st
    obtain ⟨task, entry, esNil, uExt, uCur, uFound, phS, setupU, procU, fromIssue, retPC, nrEq, argsEq⟩ :=
      create_open_syscall_issue_full m sel hpc step
    have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [uExt]; rfl
    have hnr2 : Engine.syscallNumber entry.context = 2 := by
      rw [nrEq]; change (((s.regValue .rax).setWidth 32).setWidth 64) = 2; rw [hax]; decide
    have ha1 : (Engine.syscallArguments entry.context).arg1 = 0x4070ef := by rw [argsEq]; exact hdi
    have ha2 : (Engine.syscallArguments entry.context).arg2 = 0x800c1 := by rw [argsEq]; exact hsi
    have ha3 : (Engine.syscallArguments entry.context).arg3 = 0o444 := by rw [argsEq]; exact hdx
    have domNone : ProcessDomain u.external none := noChildU ▸ invU.endpoint.refined.lifetime.domain
    exact .openPending noChildU f_open ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) openCont
      task entry uCur uFound phS setupU procU domNone fromIssue retPC hnr2 ha1 ha2 ha3
      (by rw [loadMonAt_snoc_silent rfl (by simp [esNil]) hnsm]; exact mon)

private theorem openPost_of_sameView {base h h' s u} (v : SameProcessView s u)
    (stkEq : callStack h' = callStack h) (pc : s.RIP ∈ OpenPostPCs)
    (st : OpenPostState base h s) : OpenPostState base h' u := by
  have hrip : u.RIP = s.RIP := sameView_rip v
  have hflg : u.RFLAGS = s.RFLAGS := sameView_rflags v
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := sameView_reg v
  simp only [OpenPostPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h1 | h1 | h1 | h1 | h1 <;>
    (unfold OpenPostState at st ⊢; rw [hrip, h1]; rw [h1] at st; simpa only [stkEq, hreg, hflg] using st)

private theorem step_openPost {h s} (liveFrames : LiveFrames h s)
    (retAligned : Control.selected s → Census.Prov.RetAlignedAt h s)
    {base w i u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (pc : s.RIP ∈ OpenPostPCs) (st : OpenPostState base h s)
    (reject : 0x7fffffff < (s.regValue .rax).toNat → LoadRejected (h ++ [⟨s, .run i, u, es⟩])) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  simp only [OpenPostPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc
  · -- 0x4003c8: ret -> 0x400fe1
    rw [OpenPostState, hpc] at st
    obtain ⟨⟨f_open, stk, openCont⟩, hne⟩ := st
    obtain ⟨_, selU, ripU, _, kp, stkU⟩ :=
      load_ret_step liveFrames retAligned (retPC := 0x4003c8) (by decide) inv sel hpc stk step
    have hrip : u.RIP = 0x400fe1 := ripU.trans openCont
    exact .openPost (solo_of_selected invU selU noChildU) noChildU (by rw [hrip]; decide)
      (by rw [OpenPostState, hrip]; exact ⟨stkU, by rw [show u.regValue .rax = s.regValue .rax from kp 0 (by decide)]; exact hne⟩)
      (by rw [show u.regValue .rax = s.regValue .rax from kp 0 (by decide)]; exact reject)
  · -- 0x400fe1: cmp $-4, %rax
    rw [OpenPostState, hpc] at st
    obtain ⟨stk, hne⟩ := st
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m sel 0x400fe1 (.cmpR64Imm8 0x48 0xf8 0xfc) check_post0 hpc trivial step
    have selU := selected_of_tables sel tab
    have ripU : u.RIP = 0x400fe5 := holds.rip
    have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := by
      have hz : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax - (0xfc : BitVec 8).signExtend 64 == 0) :=
        holds.flags.2.2.2.1
      rw [hz]
      apply beq_eq_false_iff_ne.mpr
      intro h0
      have h1 := congrArg (· + (0xfc : BitVec 8).signExtend 64) h0
      simp only [BitVec.sub_add_cancel] at h1
      exact hne (h1.trans (by decide))
    exact .openPost (solo_of_selected invU selU noChildU) noChildU (by rw [ripU]; decide)
      (by rw [OpenPostState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans stk, hzf⟩)
      (by rw [show u.regValue .rax = s.regValue .rax from kp_nil holds rfl 0]; exact reject)
  · -- 0x400fe5: je 0x400fdc (not taken!)
    rw [OpenPostState, hpc] at st
    obtain ⟨stk, hzf⟩ := st
    obtain ⟨_, selU, _, _, kp, ripU⟩ := loadJump_step (pc := 0x400fe5) (jf := .jcc8 4 0xf5) (by simp [loadJumps]) m sel hpc step
    have hdest : u.RIP = 0x400fe7 := by simp [jumpNextPC, condHolds, hzf] at ripU; exact ripU
    exact .openPost (solo_of_selected invU selU noChildU) noChildU (by rw [hdest]; decide)
      (by rw [OpenPostState, hdest]; exact (keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      (by rw [show u.regValue .rax = s.regValue .rax from kp 0]; exact reject)
  · -- 0x400fe7: cmp $0x7fffffff, %rax
    rw [OpenPostState, hpc] at st
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m sel 0x400fe7 (.cmpRaxImm32 0x48 0x7fffffff) check_post1 hpc trivial step
    have selU := selected_of_tables sel tab
    have ripU : u.RIP = 0x400fed := holds.rip
    exact .openPost (solo_of_selected invU selU noChildU) noChildU (by rw [ripU]; decide)
      (by
        rw [OpenPostState, ripU]
        refine ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st, ?_⟩
        intro cf zf
        have borrow : (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .rax).toNat < 0x7fffffff) :=
          holds.flags.1
        have zero : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax - 0x7fffffff == 0) :=
          holds.flags.2.2.2.1
        rw [cf] at borrow
        rw [zf] at zero
        have ge := of_decide_eq_false borrow.symm
        have ne := beq_eq_false_iff_ne.mp zero.symm
        have neq : (s.regValue .rax).toNat ≠ 0x7fffffff := by
          intro eq
          have same : s.regValue .rax = 0x7fffffff := BitVec.eq_of_toNat_eq eq
          exact ne (by rw [same]; decide)
        rw [show u.regValue .rax = s.regValue .rax from kp_nil holds rfl 0]
        omega)
      (by rw [show u.regValue .rax = s.regValue .rax from kp_nil holds rfl 0]; exact reject)
  · -- 0x400fed: ja 0x40114b
    rw [OpenPostState, hpc] at st
    obtain ⟨_, selU, _, _, _, ripU⟩ := loadJump_step (pc := 0x400fed) (jf := .jcc32 7 0x158) (by simp [loadJumps]) m sel hpc step
    cases hcond : condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) with
    | true =>
      have hdest : u.RIP = 0x40114b := by unfold jumpNextPC at ripU; dsimp only at ripU; rw [hcond] at ripU; exact ripU.trans (by decide)
      exact (load_enterSite_some_at_stop selU (.inl hdest) notStop).elim
    | false =>
      have hdest : u.RIP = 0x400ff3 := by unfold jumpNextPC at ripU; dsimp only at ripU; rw [hcond] at ripU; exact ripU.trans (by decide)
      have hrE : blkPostStore.initSt.regs.Holds dummyEnv u := fun r => by
        have h16 : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
                   r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 := by omega
        rcases h16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp only [h, blkPostStore, SymRegs.get, SymReg.Holds] <;> trivial
      exact .postStore 0 (solo_of_selected invU selU noChildU) noChildU
        ((keep_stk (by rw [hpc]; decide +kernel)).trans st.1)
        (SymBlock.enter auxBlocks_ok.2.1 auxBlocks_ne.2.1 hdest ⟨hrE, (fun _ h => by cases h), (fun _ h => by cases h)⟩)

private theorem step_postStore {base h s w i u es w' idx}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = base) (hat : blkPostStore.At dummyEnv s idx) :
    SoloLoadInv base (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨_, selU, _, stkEq, _, hnext⟩ := SymBlock.step auxBlocks_ok.2.1 inv.endpoint.refined.machine sel hat step
  rcases hnext with hat' | ⟨hrip, _⟩
  · exact .postStore (idx + 1) (solo_of_selected invU selU noChildU) noChildU (stkEq.trans stk) hat'
  · exact .postJump (solo_of_selected invU selU noChildU) noChildU (stkEq.trans stk) hrip

/-! ### Top-level single-step and path induction for `SoloLoadInv` -/

set_option maxHeartbeats 2400000 in
private theorem pending_reply_outcome {h s w u es answers task entry}
    (inv : Invariant installed h s w) (mi : MachineInv s) (miU : MachineInv u)
    (curS : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry)
    (nr2 : Engine.syscallNumber entry.context = 2)
    (arg1 : (Engine.syscallArguments entry.context).arg1 = 0x4070ef)
    (arg2 : (Engine.syscallArguments entry.context).arg2 = 0x800c1)
    (arg3 : (Engine.syscallArguments entry.context).arg3 = 0o444)
    (retPC : entry.returnPoint.rip = 0x4003c8)
    (mon : ∃ kw keys, (monAt installed h).session.phase = .creating kw keys)
    (step : Engine.step P s (.reply answers) = .next u es) :
    (∀ kw keys, (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session.phase ≠ .creating kw keys) ∧
    (0x7fffffff < (u.regValue .rax).toNat → LoadRejected (h ++ [⟨s, .reply answers, u, es⟩])) := by
  obtain ⟨kw0, keys0, phase⟩ := mon
  obtain ⟨esNil, uSel, _, _, _, _, uNsm, _, _⟩ :=
    create_reply_not_eintr inv mi miU curS found phaseS nr2 arg1 arg2 arg3 retPC step
  obtain ⟨c, hCall, cPid, cNr, cArgs⟩ :=
    pending_reply_call_facts (u := u) (answers := answers) (es := es) curS found phaseS
  have hNr2 : c.nr = 2 := by rw [cNr, nr2]; decide
  have flags : c.args.arg2 = 0x800c1 := by rw [cArgs]; exact arg2
  obtain ⟨tU, tUfound, tUuser⟩ : ∃ t, u.external.task? pid1 = some t ∧ t.phase = .user := by
    have user := uSel.2
    cases ht : u.external.task? pid1 with
    | none => rw [ht] at user; contradiction
    | some t =>
      refine ⟨t, rfl, ?_⟩
      rw [ht] at user
      cases ph : t.phase <;> simp_all [Task.Phase.isUser]
  obtain ⟨caller, hpend, _, _⟩ := pendingSyscall?_of curS found phaseS
  have cRes : c.result = some ((Machine.ThreadContext.capture u).get .rax).toInt := by
    unfold Edge.call at hCall
    simp only [curS, hpend, tUfound, tUuser, bind, Option.bind, pure] at hCall
    cases Option.some.inj hCall
    rfl
  have idle := creating_idle phase
  have short := inv.endpoint.memory.sendPending.creating phase
  have outNil : es.filterMap installed.vsock.output = [] := by rw [esNil]; rfl
  have nsmObs := nsm_silent (e := ⟨s, .reply answers, u, es⟩) uNsm
  obtain ⟨sess, _⟩ :=
    create_reply_fields (m := installed) (h := h) phase idle short outNil nsmObs hCall cPid hNr2 flags cRes
  constructor
  · intro kw keys eq
    change (monitor installed ⟨h ++ [⟨s, .reply answers, u, es⟩], none⟩).session.phase = _ at eq
    rw [sess] at eq
    split at eq <;> simp at eq
  · intro high
    have neg := Pid1Entries.FileAt.createResult_negative inv mi miU step hCall cPid hNr2
      (by rw [cArgs]; exact arg1) flags (by rw [cArgs]; exact arg3) cRes high
    change (monitor installed ⟨h ++ [⟨s, .reply answers, u, es⟩], none⟩).session.phase = _
    rw [sess]
    have bad : ¬ ((Machine.ThreadContext.capture u).get .rax).toInt ≥ 0 := Int.not_le.mpr neg
    simp [bad]

private theorem soloLoadInv_step_at
    {base h s w d u es w'} (frames : Sub.Pid1Stack.Pid1Frames h s)
    (liveFrames : LiveFrames h s) (retAligned : Control.selected s → Census.Prov.RetAlignedAt h s)
    (mi : MachineInv s) (miU : MachineInv u)
    (p256Cert : ImageCertificate .p256) (hkdfCert : ImageCertificate .hkdf)
    (aesCert : ImageCertificate .aesGcm)
    (authSec1 : Crypto.AtCallOn h Crypto.sec1Op) (authEcdh : Crypto.AtCallOn h Crypto.ecdhOp)
    (authPub : Crypto.AtCallOn h Crypto.publicOp) (authExt : Crypto.AtCallOn h Crypto.extractOp)
    (authExp : Crypto.AtCallOn h Crypto.expandOp) (authOpen : Crypto.AtCallOn h Crypto.openOp)
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es) (notStop : enterSite u = none)
    (cur : SoloLoadInv base h s) :
    SoloLoadInv base (h ++ [⟨s, d, u, es⟩]) u := by
  let e : Edge := ⟨s, d, u, es⟩
  cases cur with
  | prologue ld solo noChild keyAt bodyAt mon pc st =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_prologue inv invU step (selected_of_solo solo) noChildU keyAt bodyAt mon pc st
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have ripEq : u.RIP = s.RIP := sameView_rip v
      exact .prologue ld (v.solo solo) noChildU (bytesAt_of_sameView v keyAt) (bytesAt_of_sameView v bodyAt)
        (by unfold LoadMonPhase at mon ⊢; rw [hms]; exact mon) (ripEq ▸ pc)
        (loadPrologue_of_sameView v stkEq pc st)
  | dispatch ld solo noChild f_phase f_rec stk phCont recCont rbx rsp keyAt bodyAt mon atPC =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_dispatch inv invU step (selected_of_solo solo) noChildU stk phCont recCont rbx rsp keyAt bodyAt mon atPC
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      have hflg : u.RFLAGS = s.RFLAGS := sameView_rflags v
      have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := sameView_reg v
      exact .dispatch ld (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont
        ((hreg .rbx).trans rbx) ((hreg .rsp).trans rsp)
        (bytesAt_of_sameView v keyAt) (bytesAt_of_sameView v bodyAt)
        (by unfold LoadMonPhase at mon ⊢; rw [hms]; exact mon) (by rw [hrip, hflg]; exact atPC)
  | happyBlock ld env k idx s0 solo noChild f_phase f_rec stk phCont recCont mon hok hprev hout hat =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_happyBlock inv invU step (selected_of_solo solo) noChildU stk phCont recCont mon hok hprev hout hat
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      exact .happyBlock ld env k idx s0 (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont
        (by unfold LoadMonPhase at mon ⊢; rw [hms]; exact mon) hok hprev
        (fun a ha => (gateByte_of_sameView v a).trans (hout a ha)) (hat.of_sameView v)
  | happyAfter ld env k solo noChild f_phase f_rec stk phCont recCont mon hok hmem hregs hzf atPC =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_happyAfter (authEcdh.1 (List.append_nil h).symm) (authPub.1 (List.append_nil h).symm) inv invU step (selected_of_solo solo) noChildU stk phCont recCont
        mon hok hmem hregs hzf atPC
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      have hflg : u.RFLAGS = s.RFLAGS := sameView_rflags v
      exact .happyAfter ld env k (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont
        (by unfold LoadMonPhase at mon ⊢; rw [hms]; exact mon) hok (hmem.of_sameView v) (hregs.of_sameView v)
        (fun b hb => by rw [hflg]; exact hzf b hb) (hrip.trans atPC)
  | happyMemcpy ld env mc rem r0 r sCall s0 solo noChild f_mc f_phase f_rec stk phCont recCont mon hok
      r0Eq hprev hprevRegs hcallRsp slot0 hrsp hcal mat hbnd horig =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_happyMemcpy inv invU step solo (selected_of_solo solo) noChildU stk phCont recCont
        mon hok r0Eq hprev hprevRegs hcallRsp slot0 hrsp hcal mat hbnd horig
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hreg : ∀ r' : X86.Syntax.Reg, u.regValue r' = s.regValue r' := sameView_reg v
      exact .happyMemcpy ld env mc rem r0 r sCall s0 (v.solo solo) noChildU f_mc f_phase f_rec (stkEq.trans stk) phCont recCont
        (by unfold LoadMonPhase at mon ⊢; rw [hms]; exact mon) hok r0Eq hprev hprevRegs hcallRsp slot0
        ((hreg .rsp).trans hrsp) (fun g hg => (hreg g).trans (hcal g hg))
        (memcpy_matches_of_sameView v mat) hbnd (fun a val hv => (gateByte_of_sameView v _).trans (horig a val hv))
  | happyCrypto ld env cid solo noChild f_crypto f_phase f_rec stk phCont recCont mon hok preHist postHist
      callE histEq callInfo callPC callAfterRIP callAfterSel callRspBefore callRspAfter callOutEq callOutReg
      callObs callCallee prevMem prevRegs keepOut inside cCert rC nC pathC liveC =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_happyCrypto p256Cert hkdfCert aesCert authSec1 authEcdh authPub authExt authExp authOpen
        invU step solo (selected_of_solo solo) noChildU stk phCont recCont mon hok histEq callInfo
        callPC callAfterRIP callAfterSel callRspBefore callRspAfter callOutEq callOutReg callObs
        callCallee prevMem prevRegs keepOut inside cCert rC nC pathC liveC
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have other : CryptoBridge.Other pid1 s d := fun i eq _ => (notRun i eq).elim
      have nextLive := cCert.cert.frame liveC other step trivial
      have notAtRetS : ¬ (ParentUser s ∧ s.RIP.toNat = cid.retPC ∧ reg s .rsp = reg callE.before .rsp) := by
        rintro ⟨_, hrip, hrsp⟩
        exact cCert.inside liveC solo.current ⟨BitVec.toNat_inj.mp (hrip.trans cCert.returnPC.symm),
          (BitVec.toNat_inj.mp hrsp).trans cCert.returnSP.symm⟩
      have insideU : ∀ edge ∈ postHist ++ [e], ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = cid.retPC ∧
          reg edge.before .rsp = reg callE.before .rsp) := fun edge hm => by
        rcases List.mem_append.mp hm with old | last
        · exact inside edge old
        · exact List.mem_singleton.mp last ▸ notAtRetS
      exact .happyCrypto ld env cid (v.solo solo) noChildU f_crypto f_phase f_rec (stkEq.trans stk) phCont recCont
        (by unfold LoadMonPhase at mon ⊢; rw [hms]; exact mon) hok preHist (postHist ++ [e]) callE
        (by simp [e, histEq, List.append_assoc]) callInfo callPC callAfterRIP callAfterSel callRspBefore callRspAfter
        callOutEq callOutReg callObs callCallee prevMem prevRegs
        (fun a hlo hhi hd => (gateByte_of_sameView v a).trans (keepOut a hlo hhi hd))
        insideU cCert rC nC pathC nextLive
  | sec1Fail solo noChild f_phase f_rec stk phCont recCont rejected rbx rsp pc st =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_sec1Fail inv invU step (selected_of_solo solo) noChildU stk phCont recCont
        (by unfold LoadRejected; rw [loadRunSession mi (selected_of_solo solo) step]; exact rejected) rbx rsp pc st
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      have hreg : ∀ r' : X86.Syntax.Reg, u.regValue r' = s.regValue r' := sameView_reg v
      exact .sec1Fail (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont
        (by unfold LoadRejected; rw [hms]; exact rejected)
        ((hreg .rbx).trans rbx) ((hreg .rsp).trans rsp) (hrip ▸ pc) (sec1Fail_of_sameView v pc st)
  | openFail solo noChild f_phase f_rec stk phCont recCont rejected rbx rsp atPC =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_openFail inv invU step (selected_of_solo solo) noChildU stk phCont recCont
        (by unfold LoadRejected; rw [loadRunSession mi (selected_of_solo solo) step]; exact rejected) rbx rsp atPC
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      have hflg : u.RFLAGS = s.RFLAGS := sameView_rflags v
      have hreg : ∀ r' : X86.Syntax.Reg, u.regValue r' = s.regValue r' := sameView_reg v
      exact .openFail (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont
        (by unfold LoadRejected; rw [hms]; exact rejected)
        ((hreg .rbx).trans rbx) ((hreg .rsp).trans rsp) (by rw [hrip, hflg, hreg .rax]; exact atPC)
  | failBlock fid idx solo noChild f_phase f_rec stk phCont recCont rejected hat =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_failBlock inv invU step (selected_of_solo solo) noChildU stk phCont recCont
        (by unfold LoadRejected; rw [loadRunSession mi (selected_of_solo solo) step]; exact rejected) hat
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      exact .failBlock fid idx (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont
        (by unfold LoadRejected; rw [hms]; exact rejected) (hat.of_sameView v)
  | failJump fid solo noChild f_phase f_rec stk phCont recCont rejected rbx rsp hzf atPC =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_failJump inv invU step (selected_of_solo solo) noChildU stk phCont recCont
        (by unfold LoadRejected; rw [loadRunSession mi (selected_of_solo solo) step]; exact rejected) rbx rsp hzf atPC
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      have hflg : u.RFLAGS = s.RFLAGS := sameView_rflags v
      have hreg : ∀ r' : X86.Syntax.Reg, u.regValue r' = s.regValue r' := sameView_reg v
      exact .failJump fid (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont
        (by unfold LoadRejected; rw [hms]; exact rejected)
        ((hreg .rbx).trans rbx) ((hreg .rsp).trans rsp) (fun b hb => by rw [hflg]; exact hzf b hb) (hrip.trans atPC)
  | epilogue isOk solo noChild f_phase f_rec stk phCont recCont mon stored pc hval hfail =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_epilogue liveFrames retAligned inv invU step (selected_of_solo solo) noChildU stk phCont recCont mon stored pc hval hfail
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      have hax : u.regValue .rax = s.regValue .rax := sameView_reg v .rax
      exact .epilogue isOk (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont
        (loadOutcomeMon_of_session mon hms) (stored.of_view (e := e) v hms) (hrip ▸ pc) (fun h => hax.trans (hval (hrip ▸ h))) (fun h => hfail (hrip ▸ h))
  | recordDone isOk solo noChild f_rec stk recCont mon stored pc hval =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_recordDone frames liveFrames retAligned inv invU step (selected_of_solo solo) noChildU stk recCont mon stored pc hval
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      have hax : u.regValue .rax = s.regValue .rax := sameView_reg v .rax
      have hr11 : u.regValue .r11 = s.regValue .r11 := sameView_reg v .r11
      exact .recordDone isOk (v.solo solo) noChildU f_rec (stkEq.trans stk) recCont
        (loadOutcomeMon_of_session mon hms) (stored.of_view (e := e) v hms) (hrip ▸ pc) (by rw [hrip, hax, hr11]; exact hval)
  | wipe isOk solo noChild f_wipe f_rec stk wipeCont recCont mon stored pc hr11 =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_wipe liveFrames retAligned inv invU step (selected_of_solo solo) noChildU stk wipeCont recCont mon stored pc hr11
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      have hr11U : u.regValue .r11 = s.regValue .r11 := sameView_reg v .r11
      exact .wipe isOk (v.solo solo) noChildU f_wipe f_rec (stkEq.trans stk) wipeCont recCont
        (loadOutcomeMon_of_session mon hms) (stored.of_view (e := e) v hms) (hrip ▸ pc) (hr11U.trans hr11)
  | mainAfter isOk solo noChild stk mon stored atPC =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_mainAfter inv invU step notStop (selected_of_solo solo) noChildU stk mon stored atPC
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      have hflg : u.RFLAGS = s.RFLAGS := sameView_rflags v
      have hax : u.regValue .rax = s.regValue .rax := sameView_reg v .rax
      exact .mainAfter isOk (v.solo solo) noChildU (stkEq.trans stk) (loadOutcomeMon_of_session mon hms)
        (stored.of_view (e := e) v hms) (by rw [hrip, hflg, hax]; exact atPC)
  | openCall solo noChild f_open stk openCont mon pc st =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_openCall inv invU step (selected_of_solo solo) noChildU stk openCont mon pc st
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      exact .openCall (v.solo solo) noChildU f_open (stkEq.trans stk) openCont
        (by rw [hms]; exact mon) (hrip ▸ pc) (openCall_of_sameView v pc st)
  | openPending noChild f_open stk openCont task entry curS found phaseS setupS procReady domNone
      fromIssue retPC nr2 arg1 arg2 arg3 mon =>
    by_cases isReply : ∃ answers, d = .reply answers
    · obtain ⟨answers, rfl⟩ := isReply
      obtain ⟨c, hCall, _, cNr, _⟩ := pending_reply_call_facts curS found phaseS
      have hNr2 : c.nr = 2 := by rw [cNr, nr2]; decide
      have noChildU : outstandingChild (h ++ [e]) = none := outstanding_snoc_nr2 noChild hCall hNr2
      obtain ⟨_, uSel, uRIP, uNe4, _, _, _, _, stkU⟩ :=
        create_reply_not_eintr inv mi miU curS found phaseS nr2 arg1 arg2 arg3 retPC step
      exact .openPost (solo_of_selected invU uSel noChildU) noChildU (by rw [uRIP]; decide)
        (by rw [OpenPostState, uRIP]; exact ⟨⟨f_open, stkU.trans stk, openCont⟩, uNe4⟩)
        (pending_reply_outcome inv mi miU curS found phaseS nr2 arg1 arg2 arg3 retPC mon step).2
    · have nonreply : ∀ ans, d ≠ .reply ans := fun ans eq => isReply ⟨ans, eq⟩
      obtain ⟨uCur, uFound, uSetup, uReady, uDom, _, noCall, hms, stkEq⟩ :=
        pending_nonreply_preserves_load mi curS found phaseS setupS procReady domNone nonreply step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      exact .openPending noChildU f_open (stkEq.trans stk) openCont task entry uCur uFound phaseS
        uSetup uReady uDom fromIssue retPC nr2 arg1 arg2 arg3 (by rw [hms]; exact mon)
  | openPost solo noChild pc st reject =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_openPost liveFrames retAligned inv invU step notStop (selected_of_solo solo) noChildU pc st
        (by unfold LoadRejected; rw [loadRunSession mi (selected_of_solo solo) step]; exact reject)
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      exact .openPost (v.solo solo) noChildU (hrip ▸ pc) (openPost_of_sameView v stkEq pc st)
        (by unfold LoadRejected; rw [sameView_reg v .rax, hms]; exact reject)
  | postStore idx solo noChild stk hat =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_postStore inv invU step (selected_of_solo solo) noChildU stk hat
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, _, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      exact .postStore idx (v.solo solo) noChildU (stkEq.trans stk) (hat.of_sameView v)
  | postJump solo noChild stk atPC =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      obtain ⟨_, selU, _, _, _, ripU⟩ := loadJump_step (pc := 0x401000) (jf := .jmp32 0x85)
        (by simp [loadJumps]) inv.endpoint.refined.machine (selected_of_solo solo) atPC step
      have hdest : u.RIP = 0x40108a := ripU.trans (by simp [jumpNextPC, branchTarget])
      exact .recordScrub (solo_of_selected invU selU noChildU) noChildU
        ((keep_stk (by rw [atPC]; decide +kernel)).trans stk) (by rw [hdest]; decide)
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, _, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      exact .postJump (v.solo solo) noChildU (stkEq.trans stk) (hrip.trans atPC)
  | recordScrub solo noChild stk pc =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      obtain ⟨selU, inR, stkU⟩ := recordScrub_run_step inv.endpoint.refined.machine (selected_of_solo solo) pc step notStop
      exact .recordScrub (solo_of_selected invU selU noChildU) noChildU (stkU.trans stk) inR
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, _, stkEq⟩ := solo_nonrun_preserves_load mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have hrip : u.RIP = s.RIP := sameView_rip v
      exact .recordScrub (v.solo solo) noChildU (stkEq.trans stk) (hrip ▸ pc)

private theorem soloLoadInv_step
    (pid1Frames : ∀ {h s w}, Invariant installed h s w → Sub.Pid1Stack.Pid1Frames h s)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (machine : ReachedMachineInv)
    (p256Cert : ImageCertificate .p256) (hkdfCert : ImageCertificate .hkdf)
    (aesCert : ImageCertificate .aesGcm)
    (authSec1 : Crypto.AtCall Crypto.sec1Op) (authEcdh : Crypto.AtCall Crypto.ecdhOp)
    (authPub : Crypto.AtCall Crypto.publicOp) (authExt : Crypto.AtCall Crypto.extractOp)
    (authExp : Crypto.AtCall Crypto.expandOp) (authOpen : Crypto.AtCall Crypto.openOp)
    {base h s w d u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es) (notStop : enterSite u = none)
    (cur : SoloLoadInv base h s) :
    SoloLoadInv base (h ++ [⟨s, d, u, es⟩]) u :=
  soloLoadInv_step_at (pid1Frames inv) (liveFrames inv) (retAligned inv) (machine inv) (machine invU)
    p256Cert hkdfCert aesCert (authSec1.onHistory h) (authEcdh.onHistory h) (authPub.onHistory h)
    (authExt.onHistory h) (authExp.onHistory h) (authOpen.onHistory h) inv invU step notStop cur

private theorem soloLoadInv_path
    (pid1Frames : ∀ {h s w}, Invariant installed h s w → Sub.Pid1Stack.Pid1Frames h s)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (machine : ReachedMachineInv)
    (p256Cert : ImageCertificate .p256) (hkdfCert : ImageCertificate .hkdf)
    (aesCert : ImageCertificate .aesGcm)
    (authSec1 : Crypto.AtCall Crypto.sec1Op) (authEcdh : Crypto.AtCall Crypto.ecdhOp)
    (authPub : Crypto.AtCall Crypto.publicOp) (authExt : Crypto.AtCall Crypto.extractOp)
    (authExp : Crypto.AtCall Crypto.expandOp) (authOpen : Crypto.AtCall Crypto.openOp)
    {base front steps s w}
    (inv : Invariant installed (front ++ steps) s w)
    (clear : ∀ e ∈ steps, enterSite e.before = none) (endClear : enterSite s = none)
    (a : KernelState) (path : DispatcherPath a steps s)
    (startInv : SoloLoadInv base front a) :
    SoloLoadInv base (front ++ steps) s := by
  induction path generalizing front with
  | nil => simpa using startInv
  | @cons a d u es tail b step _ rest ih =>
    let e : Edge := ⟨a, d, u, es⟩
    obtain ⟨_, invA⟩ := inv_step_source inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    obtain ⟨_, invU⟩ := archive_step inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    have clearTail : ∀ x ∈ tail, enterSite x.before = none :=
      fun x mem => clear x (List.mem_cons_of_mem _ mem)
    have uClear : enterSite u = none := by
      cases rest with
      | nil => exact endClear
      | cons => exact clearTail _ List.mem_cons_self
    have nextInv := soloLoadInv_step pid1Frames liveFrames retAligned machine
      p256Cert hkdfCert aesCert authSec1 authEcdh authPub authExt authExp authOpen
      invA invU step uClear startInv
    simpa [e, List.append_assoc] using ih (front := front ++ [e])
      (by simpa [e, List.append_assoc] using inv) clearTail endClear nextInv

/-! ### The stored results at `0x400fdc`

A selected state at `0x400fdc` under `SoloLoadInv` is `mainAfter true`: every other constructor
places `RIP` elsewhere (or deselects PID 1). -/

private theorem runSymSlice_append' {trackMem wb pc xs ys st pc1 st1}
    (h : runSymSlice trackMem wb pc (xs ++ ys) st = some (pc1, st1)) :
    ∃ pc0 st0, runSymSlice trackMem wb pc xs st = some (pc0, st0) ∧
      runSymSlice trackMem wb pc0 ys st0 = some (pc1, st1) := by
  induction xs generalizing pc st with
  | nil => exact ⟨pc, st, rfl, h⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, op⟩
    simp only [List.cons_append, runSymSlice] at h ⊢
    cases hcond : (p == pc && p != 0x400083) with
    | false => rw [hcond] at h; simp at h
    | true =>
      rw [hcond] at h; simp only [↓reduceIte] at h ⊢
      cases hs : st.step p op trackMem with
      | none => rw [hs] at h; cases h
      | some res =>
        rw [hs] at h; rcases res with ⟨st', wr⟩
        dsimp only at h ⊢
        rcases wr with _ | ⟨lo, w⟩
        · simp only [↓reduceIte] at h ⊢; exact ih h
        · cases hb : inBoundsList wb lo w
          · simp [hb] at h
          · simp only [hb, ↓reduceIte] at h ⊢; exact ih h

/-- A running checked block sits at one of its instructions. -/
private theorem SymBlock.At.mem {blk : SymBlock} {env s idx} (hchk : blk.check = true)
    (hat : blk.At env s idx) : ∃ p op, (p, op) ∈ loadTable ∧ s.RIP = BitVec.ofNat 64 p := by
  obtain ⟨pc, st, hlt, hpre, atPC, _⟩ := hat
  unfold SymBlock.check at hchk
  cases hfull : runSymSlice blk.trackMem blk.writeBounds blk.startPC blk.insns blk.initSt with
  | none => rw [hfull] at hchk; cases hchk
  | some fin =>
    have hsplit : blk.insns = blk.insns.take idx ++ blk.insns[idx]'hlt :: blk.insns.drop (idx + 1) := by
      have h1 := (List.take_append_drop idx blk.insns).symm
      rw [List.drop_eq_getElem_cons hlt] at h1
      exact h1
    rw [hsplit] at hfull
    obtain ⟨pc0, st0, hpre0, htail⟩ := runSymSlice_append' hfull
    have hpair := Option.some.inj (hpre.symm.trans hpre0)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rcases helem : blk.insns[idx]'hlt with ⟨ip, op⟩
    rw [helem] at htail
    simp only [runSymSlice] at htail
    cases hcond : (ip == pc && ip != 0x400083) with
    | false => rw [hcond] at htail; simp at htail
    | true =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      obtain ⟨hip, _⟩ := hcond
      subst ip
      exact ⟨pc, op, SymBlock.insns_mem (helem ▸ List.getElem_mem hlt), atPC⟩

private abbrev LoadCut (pc : BitVec 64) : Prop :=
  pc = 0x400fdc ∨ pc = 0x400fd6 ∨ pc = 0x400fed

private theorem loadTable_off_cuts :
    loadTable.all (fun r => !( [0x400fdc, 0x400fd6, 0x400fed] : List (BitVec 64)).contains
      (BitVec.ofNat 64 r.1)) = true := by decide +kernel

private theorem SymBlock.At.off_cuts {blk : SymBlock} {env s idx} (hchk : blk.check = true)
    (hat : blk.At env s idx) (cut : LoadCut s.RIP) : False := by
  obtain ⟨p, op, mem, rip⟩ := hat.mem hchk
  have off := List.all_eq_true.mp loadTable_off_cuts _ mem
  rw [rip] at cut
  rcases cut with eq | eq | eq <;> simp [eq] at off

private theorem happyEnd_off_cuts : ∀ k : Fin 37, ¬ LoadCut (BitVec.ofNat 64 (happyBlk k).endPC) := by
  unfold LoadCut
  decide +kernel

private theorem memcpyPC_off_cuts : ∀ op : Memcpy.Instruction, ¬ LoadCut op.pc := by
  intro op
  unfold LoadCut
  rcases op with p | p | _
  · cases p <;> decide
  · cases p <;> decide
  · decide

private theorem cryptoSite_off_cuts (im : CryptoImage) {pc : Nat} {bytes : List UInt8}
    (site : im.text.Site pc bytes) (cut : pc = 0x400fdc ∨ pc = 0x400fd6 ∨ pc = 0x400fed) : False := by
  have ranges : im.text.base + im.text.lengths.size ≤ 0x400000 ∨ 0x408000 ≤ im.text.base := by
    cases im <;> decide +kernel
  obtain ⟨off, bound, addr, _, _⟩ := site
  omega

private theorem soloLoadInv_at_cut {base h s} {P : Prop} (cur : SoloLoadInv base h s)
    (sel : Control.selected s) (cut : LoadCut s.RIP)
    (onMain : ∀ isOk, loadOutcomeMon isOk h → LoadStored isOk h s →
      ((s.RIP = 0x400fd3 ∧ s.regValue .rax = loadOutcomeVal isOk) ∨
       (s.RIP = 0x400fd6 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).SF = !isOk) ∨
       (s.RIP = 0x400fdc ∧ isOk = true)) → P)
    (onOpen : s.RIP ∈ OpenPostPCs → OpenPostState base h s →
      (0x7fffffff < (s.regValue .rax).toNat → LoadRejected h) → P) : P := by
  have notIn {l : List (BitVec 64)}
      (outside : 0x400fdc ∉ l ∧ 0x400fd6 ∉ l ∧ 0x400fed ∉ l) (inL : s.RIP ∈ l) : False := by
    rcases cut with eq | eq | eq
    · exact outside.1 (eq ▸ inL)
    · exact outside.2.1 (eq ▸ inL)
    · exact outside.2.2 (eq ▸ inL)
  have off {x : BitVec 64} (at_ : s.RIP = x) (out : ¬ LoadCut x) : False := out (at_ ▸ cut)
  cases cur with
  | prologue ld solo noChild keyAt bodyAt mon pc st => exact (notIn (by decide) pc).elim
  | dispatch ld solo noChild f_phase f_rec stk phCont recCont rbx rsp keyAt bodyAt mon atPC =>
    rcases atPC with r | ⟨r, _⟩ <;> exact (off r (by decide)).elim
  | happyBlock ld env k idx s0 solo noChild f_phase f_rec stk phCont recCont mon hok hprev hout hat =>
    exact (hat.off_cuts (happyBlk_check k) cut).elim
  | happyAfter ld env k solo noChild f_phase f_rec stk phCont recCont mon hok hmem hregs hzf atPC =>
    exact (happyEnd_off_cuts k (atPC ▸ cut)).elim
  | happyMemcpy ld env mc rem r0 r sCall s0 solo noChild f_mc f_phase f_rec stk phCont recCont mon hok
      r0Eq hprev hprevRegs hcallRsp slot0 hrsp hcal mat hbnd horig =>
    exact (memcpyPC_off_cuts r.op (mat.1 ▸ cut)).elim
  | happyCrypto ld env cid solo noChild f_crypto f_phase f_rec stk phCont recCont mon hok preHist postHist
      callE histEq callInfo callPC callAfterRIP callAfterSel callRspBefore callRspAfter callOutEq callOutReg
      callObs callCallee prevMem prevRegs keepOut inside cCert rC nC pathC liveC =>
    obtain ⟨bytes, site, _⟩ := cCert.formBytes (cCert.cert.covered liveC sel.1)
    have ip : rC.RIP = s.RIP := (cCert.active liveC sel.1).1.rip
    exact (cryptoSite_off_cuts _ site (by rw [ip]; rcases cut with eq | eq | eq <;> simp [eq])).elim
  | sec1Fail solo noChild f_phase f_rec stk phCont recCont _ rbx rsp pc st => exact (notIn (by decide) pc).elim
  | openFail solo noChild f_phase f_rec stk phCont recCont _ rbx rsp atPC =>
    rcases atPC with ⟨r, _⟩ | ⟨r, _⟩ <;> exact (off r (by decide)).elim
  | failBlock fid idx solo noChild f_phase f_rec stk phCont recCont _ hat =>
    exact (hat.off_cuts fid.check cut).elim
  | failJump fid solo noChild f_phase f_rec stk phCont recCont _ rbx rsp hzf atPC =>
    exact (off atPC (by cases fid <;> decide)).elim
  | epilogue isOk solo noChild f_phase f_rec stk phCont recCont mon stored pc hval hfail =>
    exact (notIn (by decide) pc).elim
  | recordDone isOk solo noChild f_rec stk recCont mon stored pc hval => exact (notIn (by decide) pc).elim
  | wipe isOk solo noChild f_wipe f_rec stk wipeCont recCont mon stored pc hr11 =>
    exact (notIn (by decide) pc).elim
  | mainAfter isOk solo noChild stk mon stored atPC =>
    exact onMain isOk mon stored atPC
  | openCall solo noChild f_open stk openCont mon pc st => exact (notIn (by decide) pc).elim
  | openPending noChild f_open stk openCont task entry curS found phaseS setupS procReady domNone
      fromIssue retPC nr2 arg1 arg2 arg3 mon =>
    have user := sel.2
    rw [found] at user
    simp [phaseS, Task.Phase.isUser] at user
  | openPost _ _ pc st reject => exact onOpen pc st reject
  | postStore idx solo noChild stk hat => exact (hat.off_cuts auxBlocks_ok.2.1 cut).elim
  | postJump solo noChild stk atPC => exact (off atPC (by decide)).elim
  | recordScrub solo noChild stk pc => exact (notIn (by decide) pc).elim

private theorem soloLoadInv_at_fdc {base h s} (cur : SoloLoadInv base h s) (sel : Control.selected s)
    (rip : s.RIP = 0x400fdc) : LoadStored true h s := by
  apply soloLoadInv_at_cut cur sel (Or.inl rip)
  · intro isOk _ stored atPC
    rcases atPC with ⟨r, _⟩ | ⟨r, _⟩ | ⟨_, rfl⟩
    · rw [rip] at r; exact absurd r (by decide)
    · rw [rip] at r; exact absurd r (by decide)
    · exact stored
  · intro mem _ _
    exact absurd (rip ▸ mem) (by decide)

private theorem soloLoadInv_rejected {base h s} (cur : SoloLoadInv base h s) (sel : Control.selected s)
    (branch : (s.RIP = 0x400fd6 ∧ s.RFLAGS.getLsbD 7 = true) ∨
      (s.RIP = 0x400fed ∧ s.RFLAGS.getLsbD 0 = false ∧ s.RFLAGS.getLsbD 6 = false)) :
    LoadRejected h := by
  have cut : LoadCut s.RIP := Or.inr (branch.imp And.left And.left)
  apply soloLoadInv_at_cut cur sel cut
  · intro isOk mon _ pcs
    rcases pcs with ⟨r, _⟩ | ⟨r, sf⟩ | ⟨r, _⟩ <;>
      rcases branch with ⟨pc, sign⟩ | ⟨pc, _, _⟩ <;>
      try exact absurd (r.symm.trans pc) (by decide)
    change s.RFLAGS.getLsbD 7 = !isOk at sf
    rw [sign] at sf
    cases isOk
    · exact mon
    · contradiction
  · intro mem st reject
    rcases branch with ⟨pc, _⟩ | ⟨pc, cf, zf⟩
    · exact absurd (pc ▸ mem) (by decide)
    · rw [OpenPostState, pc] at st
      exact reject (st.2 cf zf)

/-! ### Quiet edges between the LOAD marker and `0x400fdc`

Every edge from a `SoloLoadInv` state is quiet (no call, no event, no NSM request, actor PID 1 or
none), except the reply to the pending `open`, after which the phase is no longer `.creating`.
The phase at `0x400fdc` is `.creating`, so every edge of the walk is quiet. -/

private structure LoadQuiet (e : Edge) : Prop where
  call : e.call = none
  events : e.events = []
  nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests
  actor : e.actor = some pid1 ∨ e.actor = none

private theorem LoadQuiet.session {h e} (q : LoadQuiet e) :
    (monAt installed (h ++ [e])).session = (monAt installed h).session :=
  loadMonAt_snoc_silent q.call (by simp [q.events]) q.nsm

private theorem LoadQuiet.rx {h e} (q : LoadQuiet e) : rxAt installed (h ++ [e]) = rxAt installed h := by
  have ns := nsm_silent (e := e) q.nsm
  have noCall := q.call
  have events := q.events
  rcases q.actor with actor | actor <;>
    simp [rxAt, received, List.filterMap_append, noCall, actor, events, ns, bind, Option.bind, guard,
      failure, Alternative.failure]

private theorem LoadQuiet.frames {h e} (q : LoadQuiet e) :
    framesAt installed (h ++ [e]) = framesAt installed h := by
  have events := q.events
  simp [framesAt, sessionFrames, vsockOut, events]

private theorem LoadQuiet.raw {h e} (q : LoadQuiet e) : rawAt installed (h ++ [e]) = rawAt installed h := by
  have events := q.events
  simp [rawAt, vsockOut, events]

private theorem quiet_all : ∀ {g es : List Edge}, (∀ e ∈ es, LoadQuiet e) →
    (monAt installed (g ++ es)).session = (monAt installed g).session ∧
    rxAt installed (g ++ es) = rxAt installed g ∧ framesAt installed (g ++ es) = framesAt installed g ∧
    rawAt installed (g ++ es) = rawAt installed g
  | g, [], _ => by simp
  | g, e :: es, q => by
    have qe := q e List.mem_cons_self
    obtain ⟨a, b, c, d⟩ := quiet_all (g := g ++ [e]) (es := es)
      (fun x hx => q x (List.mem_cons_of_mem _ hx))
    have eq : g ++ e :: es = (g ++ [e]) ++ es := by simp
    rw [eq]
    exact ⟨a.trans qe.session, b.trans qe.rx, c.trans qe.frames, d.trans qe.raw⟩

private def LoadEdgeOk (g : List Edge) (e : Edge) : Prop :=
  LoadQuiet e ∨ ∀ kw keys, (monAt installed (g ++ [e])).session.phase ≠ .creating kw keys

private def LoadPathOk : List Edge → List Edge → Prop
  | _, [] => True
  | g, e :: es => LoadEdgeOk g e ∧ LoadPathOk (g ++ [e]) es

private theorem pathOk_quiet : ∀ {es g : List Edge} {kw keys}, LoadPathOk g es →
    (monAt installed (g ++ es)).session.phase = .creating kw keys → ∀ e ∈ es, LoadQuiet e
  | [], _, _, _, _, _ => by simp
  | e :: es, g, kw, keys, ⟨ok, rest⟩, ph => by
    have ph' : (monAt installed ((g ++ [e]) ++ es)).session.phase = .creating kw keys := by
      simpa using ph
    have restQ := pathOk_quiet rest ph'
    have keepTail := (quiet_all (g := g ++ [e]) restQ).1
    have qe : LoadQuiet e := by
      rcases ok with q | notC
      · exact q
      · exact absurd (by rw [← keepTail]; exact ph') (notC kw keys)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact qe
    · exact restQ x hx

private theorem solo_nonrun_quiet {s u : KernelState} {d : Decision} {es : List Event}
    (mi : MachineInv s) (solo : Solo pid1 s) (nonrun : ∀ i, d ≠ .run i)
    (step : Engine.step P s d = .next u es) : LoadQuiet ⟨s, d, u, es⟩ := by
  obtain ⟨task, found, user⟩ := solo.user
  cases d with
  | run i => exact (nonrun i rfl).elim
  | reply answers =>
    rw [VM.engine_reply_user answers solo.current found user] at step; cases step
  | resume tid answers =>
    have clear : ∀ v, s.external.task? tid = some v → ∀ entry wait, v.phase ≠ .blocked entry wait := by
      intro v hv entry wait
      obtain rfl := solo.only _ _ hv
      obtain rfl := Option.some.inj (hv.symm.trans found)
      rw [user]; exact fun h => by cases h
    rw [VM.engine_resume_notBlocked tid answers clear] at step; cases step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [VM.engine_reap_noExternalZombie pid solo.zombies] at step; cases step
  | trigger id answers =>
    rcases VM.engine_trigger_every Machine.Profile.platform s id answers with
      rej | ⟨_, _, _, _, lookup, kind, _, _, _⟩
    · rw [rej] at step; cases step
    · exact (mi.timers id _ _ lookup kind).elim
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst eq
      rw [VM.engine_schedule_current solo.current found (.inl user)] at step
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
      exact ⟨rfl, rfl, rfl, .inl rfl⟩
    · have missing : s.external.task? tid = none := by
        cases htk : s.external.task? tid with
        | none => rfl
        | some v => exact (eq (solo.only tid v htk)).elim
      rw [VM.engine_schedule_absent missing] at step; cases step
  | network sid ev =>
    have view := congrArg EngineSocketView.machine (network_view step)
    change withoutNetworkObjects u = withoutNetworkObjects s at view
    have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests :=
      (congrArg (fun x : KernelState => x.external.drivers.nsmRequests) view).trans rfl
    exact ⟨rfl, network_no_events mi.sockets step, hnsm, .inr rfl⟩

private theorem pending_nonreply_quiet {s u : KernelState} {d : Decision} {es : List Event}
    {task : Task} {entry : SyscallEntry}
    (mi : MachineInv s)
    (curS : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry) (noChild : ProcessDomain s.external none)
    (nonreply : ∀ answers, d ≠ .reply answers)
    (step : Engine.step P s d = .next u es) : LoadQuiet ⟨s, d, u, es⟩ := by
  have notRun : ∀ i, d ≠ .run i := by
    intro i eq; subst eq
    have hnot : s.external.userExecution? pid1 = none := by
      cases hu : s.external.userExecution? pid1 with
      | none => rfl
      | some ue =>
        have h1 := TaskAt.lookup ue.toTaskAt
        rw [found] at h1; cases Option.some.inj h1
        have h2 := ue.user; rw [phaseS] at h2; cases h2
    simp [Engine.step, curS, hnot] at step
  cases d with
  | reply answers => exact (nonreply answers rfl).elim
  | run i => exact (notRun i rfl).elim
  | resume tid answers =>
    have clear : ∀ v, s.external.task? tid = some v → ∀ e' w', v.phase ≠ .blocked e' w' := by
      intro v hv e' w'
      obtain rfl := noChild.onlyTask tid v hv
      obtain rfl := Option.some.inj (hv.symm.trans found)
      rw [phaseS]; exact fun h => by cases h
    rw [VM.engine_resume_notBlocked tid answers clear] at step; cases step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [VM.engine_reap_noExternalZombie pid (noChild.noExternalZombie mi.pid1.pid1Process)] at step
    cases step
  | trigger id answers =>
    rcases VM.engine_trigger_every Machine.Profile.platform s id answers with
      rej | ⟨_, _, _, _, lookup, kind, _, _, _⟩
    · rw [rej] at step; cases step
    · exact (mi.timers id _ _ lookup kind).elim
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst eq
      rw [VM.engine_schedule_current curS found (.inr ⟨entry, phaseS⟩)] at step
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
      exact ⟨rfl, rfl, rfl, .inl rfl⟩
    · have missing : s.external.task? tid = none := by
        cases htk : s.external.task? tid with
        | none => rfl
        | some v => exact (eq (noChild.onlyTask tid v htk)).elim
      rw [VM.engine_schedule_absent missing] at step; cases step
  | network sid ev =>
    have view := congrArg EngineSocketView.machine (network_view step)
    change withoutNetworkObjects u = withoutNetworkObjects s at view
    have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests :=
      (congrArg (fun x : KernelState => x.external.drivers.nsmRequests) view).trans rfl
    exact ⟨rfl, network_no_events mi.sockets step, hnsm, .inr rfl⟩

/-- Every edge from a `SoloLoadInv` state is quiet or leaves the phase `.creating`. -/
private theorem soloLoadInv_edgeOk (machine : ReachedMachineInv) {base h s w w' d u es}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es) (cur : SoloLoadInv base h s) :
    LoadEdgeOk h ⟨s, d, u, es⟩ := by
  have mi := machine inv
  have quietOfSolo (solo : Solo pid1 s) : LoadQuiet ⟨s, d, u, es⟩ := by
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      obtain ⟨esNil, hnsm⟩ := pid1_run_silent mi solo.current step
      exact ⟨rfl, esNil, hnsm, .inl solo.current⟩
    · exact solo_nonrun_quiet mi solo (fun i eq => isRun ⟨i, eq⟩) step
  cases cur with
  | openPending noChild f_open stk openCont task entry curS found phaseS setupS procReady domNone
      fromIssue retPC nr2 arg1 arg2 arg3 mon =>
    by_cases isReply : ∃ answers, d = .reply answers
    · obtain ⟨answers, rfl⟩ := isReply
      exact .inr (pending_reply_outcome inv mi (machine invU) curS found phaseS nr2 arg1 arg2 arg3
        retPC mon step).1
    · exact .inl (pending_nonreply_quiet mi curS found phaseS domNone (fun a eq => isReply ⟨a, eq⟩) step)
  | prologue _ solo => exact .inl (quietOfSolo solo)
  | dispatch _ solo => exact .inl (quietOfSolo solo)
  | happyBlock _ _ _ _ _ solo => exact .inl (quietOfSolo solo)
  | happyAfter _ _ _ solo => exact .inl (quietOfSolo solo)
  | happyMemcpy _ _ _ _ _ _ _ _ solo => exact .inl (quietOfSolo solo)
  | happyCrypto _ _ _ solo => exact .inl (quietOfSolo solo)
  | sec1Fail solo => exact .inl (quietOfSolo solo)
  | openFail solo => exact .inl (quietOfSolo solo)
  | failBlock _ _ solo => exact .inl (quietOfSolo solo)
  | failJump _ solo => exact .inl (quietOfSolo solo)
  | epilogue _ solo => exact .inl (quietOfSolo solo)
  | recordDone _ solo => exact .inl (quietOfSolo solo)
  | wipe _ solo => exact .inl (quietOfSolo solo)
  | mainAfter _ solo => exact .inl (quietOfSolo solo)
  | openCall solo => exact .inl (quietOfSolo solo)
  | openPost solo => exact .inl (quietOfSolo solo)
  | postStore _ solo => exact .inl (quietOfSolo solo)
  | postJump solo => exact .inl (quietOfSolo solo)
  | recordScrub solo => exact .inl (quietOfSolo solo)

/-- `soloLoadInv_path`, also recording that every edge is quiet or leaves `.creating`. -/
private theorem soloLoadInv_path_ok
    (pid1Frames : ∀ {h s w}, Invariant installed h s w → Sub.Pid1Stack.Pid1Frames h s)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (machine : ReachedMachineInv)
    (p256Cert : ImageCertificate .p256) (hkdfCert : ImageCertificate .hkdf)
    (aesCert : ImageCertificate .aesGcm)
    (authSec1 : Crypto.AtCall Crypto.sec1Op) (authEcdh : Crypto.AtCall Crypto.ecdhOp)
    (authPub : Crypto.AtCall Crypto.publicOp) (authExt : Crypto.AtCall Crypto.extractOp)
    (authExp : Crypto.AtCall Crypto.expandOp) (authOpen : Crypto.AtCall Crypto.openOp)
    {base front steps s w}
    (inv : Invariant installed (front ++ steps) s w)
    (clear : ∀ e ∈ steps, enterSite e.before = none) (endClear : enterSite s = none)
    (a : KernelState) (path : DispatcherPath a steps s)
    (startInv : SoloLoadInv base front a) :
    SoloLoadInv base (front ++ steps) s ∧ LoadPathOk front steps := by
  induction path generalizing front with
  | nil => exact ⟨by simpa using startInv, trivial⟩
  | @cons a d u es tail b step _ rest ih =>
    let e : Edge := ⟨a, d, u, es⟩
    obtain ⟨_, invA⟩ := inv_step_source inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    obtain ⟨_, invU⟩ := archive_step inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    have clearTail : ∀ x ∈ tail, enterSite x.before = none :=
      fun x mem => clear x (List.mem_cons_of_mem _ mem)
    have uClear : enterSite u = none := by
      cases rest with
      | nil => exact endClear
      | cons => exact clearTail _ List.mem_cons_self
    have nextInv := soloLoadInv_step pid1Frames liveFrames retAligned machine
      p256Cert hkdfCert aesCert authSec1 authEcdh authPub authExt authExp authOpen
      invA invU step uClear startInv
    have okE : LoadEdgeOk front e := soloLoadInv_edgeOk machine invA invU step startInv
    obtain ⟨endInv, okTail⟩ := ih (front := front ++ [e])
      (by simpa [e, List.append_assoc] using inv) clearTail endClear nextInv
    exact ⟨by simpa [e, List.append_assoc] using endInv,
      show LoadEdgeOk front e ∧ LoadPathOk (front ++ [e]) tail from ⟨okE, okTail⟩⟩

/-! ### No child outstanding at the LOAD marker -/

private theorem load_prologue_run_step' {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (inP : s.RIP ∈ loadProloguePCs)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (u.RIP ∈ loadProloguePCs ∨ u.RIP = 0x4011a0) := by
  simp only [loadProloguePCs, List.mem_cons, List.not_mem_nil, or_false] at inP
  rcases inP with p | p | p | p | p | p | p | p | p
  · have hok : checkLoadInsn (0x400fb8 : BitVec 64).toNat (.movR64Imm32 0x48 0xc7 0x44e040) = true := by decide +kernel
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m active 0x400fb8 (.movR64Imm32 0x48 0xc7 0x44e040) hok p trivial step
    exact ⟨selected_of_tables active tab, .inl (by have r : u.RIP = 0x400fbf := holds.rip; rw [r]; decide)⟩
  · have hok : checkLoadInsn (0x400fbf : BitVec 64).toNat (.movR64Imm32 0x48 0xc6 0x44e008) = true := by decide +kernel
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m active 0x400fbf (.movR64Imm32 0x48 0xc6 0x44e008) hok p trivial step
    exact ⟨selected_of_tables active tab, .inl (by have r : u.RIP = 0x400fc6 := holds.rip; rw [r]; decide)⟩
  · have hok : checkLoadInsn (0x400fc6 : BitVec 64).toNat (.movR32Imm32 0xba 0x4) = true := by decide +kernel
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m active 0x400fc6 (.movR32Imm32 0xba 0x4) hok p trivial step
    exact ⟨selected_of_tables active tab, .inl (by have r : u.RIP = 0x400fcb := holds.rip; rw [r]; decide)⟩
  · have hok : checkLoadInsn (0x400fcb : BitVec 64).toNat (.movR64R64 0x4c 0xf1) = true := by decide +kernel
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m active 0x400fcb (.movR64R64 0x4c 0xf1) hok p trivial step
    exact ⟨selected_of_tables active tab, .inl (by have r : u.RIP = 0x400fce := holds.rip; rw [r]; decide)⟩
  · obtain ⟨_, _, sel, rip, _, _, _⟩ :=
      direct_call_exec (dest := 0x400014) m active (by rw [p]; decide +kernel) (by rw [p]; decide +kernel) step
    exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400014 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400016 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400019 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨_, _, sel, rip, _, _, _⟩ :=
      direct_call_exec (dest := 0x4011a0) m active (by rw [p]; decide +kernel) (by rw [p]; decide +kernel) step
    exact ⟨sel, .inr rip⟩

/-- With a child outstanding at the origin, PID 1's visible context stays in `pcs` (copy of
`no_child_at_prologue`'s walk, ending at any state). -/
private theorem child_stays_in
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {pcs : List (BitVec 64)} {outside : BitVec 64} (notWin : ¬ ChildWindow outside.toNat)
    (stepFn : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      s.RIP ∈ pcs → Engine.step P s (.run i) = .next u es →
      Control.selected u ∧ (u.RIP ∈ pcs ∨ u.RIP = outside))
    {pre mid : List Edge} {s w} {tid : Tid}
    (inv : Invariant installed (pre ++ mid) s w)
    (child : outstandingChild pre = some tid)
    (init : ∀ s0, DispatcherPath s0 mid s →
      ∃ ctx, Control.scrubContext s0 = some ctx ∧ ctx.RIP ∈ pcs) :
    ∃ ctx, Control.scrubContext s = some ctx ∧ ctx.RIP ∈ pcs := by
  have walk : ∀ {a steps b} {front : List Edge} {w'},
      Invariant installed (front ++ steps) b w' →
      DispatcherPath a steps b →
      outstandingChild front = some tid →
      (∃ ctx, Control.scrubContext a = some ctx ∧ ctx.RIP ∈ pcs) →
      ∃ ctx, Control.scrubContext b = some ctx ∧ ctx.RIP ∈ pcs := by
    intro a steps b front w' invAll path
    induction path generalizing front with
    | nil =>
      intro _ ha; exact ha
    | @cons a d u es tail b step _ _ ih =>
      intro hChild ⟨ctx, scrubA, pcA⟩
      let e : Edge := ⟨a, d, u, es⟩
      have split : front ++ e :: tail = front ++ e :: tail := rfl
      obtain ⟨_, invA⟩ := inv_step_source invAll split
      obtain ⟨_, invU⟩ := archive_step invAll split
      have miA := machine invA
      have keepChild : outstandingChild (front ++ [e]) = some tid := by
        rw [outstandingChild_snoc, hChild]
        cases obs : e.call with
        | none => simp [childAfter, obs]
        | some c =>
          have ne1 : c.tid ≠ pid1 := visible_call_other ⟨ctx, scrubA, rfl⟩ obs
          simp [childAfter, obs, ne1]
      have nextScrub : ∃ ctx', Control.scrubContext u = some ctx' ∧ ctx'.RIP ∈ pcs := by
        cases d with
        | network id ev =>
          exact ⟨ctx, (scrubContext_network step).trans scrubA, pcA⟩
        | trigger id ans => exact (Pid1Phase.trigger invA miA step).elim
        | externalPipeEnd _ => external_pipe_end
        | reapExternal pid => exact (Pid1Phase.reapExternal invA miA step).elim
        | schedule t => exact ⟨ctx, schedule_keeps_scrub invA miA step scrubA, pcA⟩
        | reply ans =>
          exact ⟨ctx, visibleKept invA miA (.inl ⟨ans, rfl⟩) step scrubA, pcA⟩
        | resume t ans =>
          exact ⟨ctx, visibleKept invA miA (.inr ⟨t, ans, rfl⟩) step scrubA, pcA⟩
        | run i =>
          by_cases selA : Control.selected a
          · have ctxEq : ctx = Machine.ThreadContext.capture a :=
              Option.some.inj (scrubA.symm.trans (Control.activeContext selA.1 selA.2))
            have pcRun : a.RIP ∈ pcs := by
              have ripEq : a.RIP = ctx.RIP := by rw [ctxEq]; rfl
              rw [ripEq]; exact pcA
            obtain ⟨selU, inP | atPhase⟩ := stepFn invA.endpoint.refined.machine selA pcRun step
            · exact ⟨_, Control.activeContext selU.1 selU.2, inP⟩
            · have inWin := invU.endpoint.refined.lifetime.parent tid keepChild selU.1 selU.2
              rw [atPhase] at inWin
              exact (notWin inWin).elim
          · have ⟨parkedA, notCur⟩ : (∃ t, a.external.task? pid1 = some t ∧ t.phase = .parked ctx) ∧
                a.external.current ≠ some pid1 := by
              cases lookup : a.external.task? pid1 with
              | none => simp [Control.scrubContext, lookup] at scrubA
              | some tk =>
                cases ph : tk.phase with
                | user =>
                  by_cases cur : a.external.current = some pid1
                  · exact (selA ⟨cur, by simp [lookup, ph, Task.Phase.isUser]⟩).elim
                  · simp [Control.scrubContext, lookup, ph, cur, guard, bind, Option.bind, pure] at scrubA
                | parked saved =>
                  have eqS : saved = ctx := by
                    simpa [Control.scrubContext, lookup, ph, bind, Option.bind, pure] using scrubA
                  refine ⟨⟨tk, rfl, eqS ▸ ph⟩, ?_⟩
                  intro cur
                  simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
                    ite_false] at step
                  cases hu : a.external.userExecution? pid1 with
                  | none => rw [hu] at step; cases step
                  | some ue =>
                    have h1 := TaskAt.lookup ue.toTaskAt
                    rw [lookup] at h1
                    cases Option.some.inj h1
                    have h2 := ue.user
                    rw [ph] at h2
                    cases h2
                | _ => simp [Control.scrubContext, lookup, ph, bind, Option.bind] at scrubA
            obtain ⟨⟨tk, fk, phk⟩, _⟩ := run_other_keeps_parked invA miA parkedA notCur step
            exact ⟨ctx, by simp [Control.scrubContext, fk, phk], pcA⟩
      exact ih (front := front ++ [e]) (by simpa using invAll) keepChild nextScrub
  cases mid with
  | nil => exact init s .nil
  | cons first rest =>
    obtain ⟨st, path⟩ := last_segment (e := first) inv.reached
    exact walk inv (.cons st (fun _ => trivial) path) child (init first.before (.cons st (fun _ => trivial) path))

end LoadRegion

/-- The LOAD site's span reaches the creating open's CALL: at a selected `0x400fdc` the current
gate site is `.load`. -/
def LoadCallSite : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400fdc →
    siteAt h s = .load

end ProvableZdr.Gate.Proof.Receive
