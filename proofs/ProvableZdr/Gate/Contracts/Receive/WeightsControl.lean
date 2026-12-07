import ProvableZdr.Gate.Contracts.Receive.WeightsHeader
import ProvableZdr.Gate.Proof.ReceiveRunSilent
import ProvableZdr.Gate.Contracts.Launch.ParentSilent
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Forward control-flow closure for the WEIGHTS receive site

Proves `siteWeightsEmission : SiteEmission MachineInv .weights`, closing the `receiveWeights`
obligation by stepping a single forward invariant `SoloWeightsInv` from the WEIGHTS site marker
`0x400da8` through:
* `prologue`: `0x400da8..0x400dbe`, `0x400014..0x400020`, `0x4011a0..0x4011c0`
* `preCrypto`: `0x40133a..0x401398` (nonce construction + `WeightsCaller` setup)
* `crypto`: `LiveCrypto` (`CertifiedInvocation .aesGcm callE 0x40139d`, returning `OpenReturn`)
* `postCryptoFail` / `postCryptoOk`: `0x40139d..0x403122`
* `header`: delegates `0x40312d..0x4031c5` to `WeightsHeader.HeaderState`
* `writeLoop` / `writePending` / `writePostErr` / `writePostOk`: `0x4031cb..0x40320c` and
  `0x400160..0x400170` (`write` reply kernel `weights_write_reply_post`)
* `afterWriteNotLast` / `afterWriteLast` / `closePending` / `closePost`: `0x40320e..0x4032ad`
  and `0x400220..0x400234` (`close` reply kernel `weights_close_reply_post`)
* `phaseDone` / `recordDone` / `wipe` / `mainDone`: zero-syscall exit regions to site markers
  `{0x40114b, 0x400b5d, 0x400e30}`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.EngineProjection
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge

/-! ### Local register, memory, and stack helpers -/

private theorem gateByte_of_sameView {s u : KernelState} (v : SameProcessView s u) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  unfold Control.gateByte
  simp only [KernelData.task?, KernelData.space?, v.tasks, v.spaces, v.backing]

private theorem memLoad_of_sameView {s u : KernelState} (v : SameProcessView s u) (a : BitVec 64) (n : Nat) :
    memLoad u.external a n = memLoad s.external a n := by
  apply memLoad_congr
  intro i _
  have htk : u.external.task? = s.external.task? := by funext t; simp [KernelData.task?, v.tasks]
  have read (q : Nat) : LinuxUser.Machine.Platform.readByte u.external q =
      LinuxUser.Machine.Platform.readByte s.external q := by
    unfold LinuxUser.Machine.Platform.readByte
    simp only [KernelData.currentSpace?, KernelData.currentTask?, KernelData.space?,
      v.current, htk, v.spaces, v.backing]
  simp only [memByte, X86.Machine.PhysicalMemory.read, read]

private theorem bytesAt_of_sameView {s u : KernelState} (v : SameProcessView s u) {addr : Nat} {bs : ByteArray}
    (h : bytesAt s addr bs) : bytesAt u addr bs := by
  unfold bytesAt Spec.Gate.memory at h ⊢
  simp only [KernelData.task?, KernelData.space?, v.tasks, v.spaces, v.backing]
  exact h

private theorem bytesAt_of_sameView_iff {s u : KernelState} (v : SameProcessView s u) (addr : Nat) (bs : ByteArray) :
    bytesAt u addr bs ↔ bytesAt s addr bs := by
  unfold bytesAt Spec.Gate.memory
  simp only [KernelData.task?, KernelData.space?, v.tasks, v.spaces, v.backing]

private theorem bytesAt_of_tables_backing {s u : KernelState}
    (ht : u.external.tasks = s.external.tasks) (hs : u.external.spaces = s.external.spaces)
    (hb : u.external.backing = s.external.backing) {addr : Nat} {bs : ByteArray}
    (h : bytesAt s addr bs) : bytesAt u addr bs := by
  unfold bytesAt Spec.Gate.memory at h ⊢
  simp only [KernelData.task?, KernelData.space?, ht, hs, hb]
  exact h

private theorem kp_nil {eff : X86Proofs.Effect} {s u : KernelState} (holds : eff.Holds s u)
    (hw : eff.writes = []) :
    ∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r =>
  holds.agrees.agree (.reg r) (by
    intro hm
    simp only [Effect.components, hw, List.map_nil, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false, false_or] at hm
    cases hfl : eff.flags <;> simp only [hfl, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with hm | hm <;> cases hm) rfl

private theorem kp_mem {eff : X86Proofs.Effect} {s u : KernelState} (holds : eff.Holds s u)
    {n : Nat} {a : BitVec 64} {v : BitVec n}
    (hw : eff.writes = [⟨(Operand.mem a : Operand n), v⟩]) :
    ∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r =>
  holds.agrees.agree (.reg r) (by
    intro hm
    simp only [Effect.components, hw, List.map_cons, List.map_nil, Write.component, Operand.component,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false, false_or] at hm
    cases hfl : eff.flags <;> simp only [hfl, List.mem_cons, List.not_mem_nil, or_false] at hm
    · rcases hm with hm | hm <;> cases hm
    · rcases hm with (hm | hm) | hm <;> cases hm) rfl

private theorem kp_reg {eff : X86Proofs.Effect} {s u : KernelState} (holds : eff.Holds s u)
    {n : Nat} (d : BitVec 5) {v : BitVec n}
    (hw : eff.writes = [⟨(Operand.reg d : Operand n), v⟩]) :
    ∀ r : BitVec 5, r ≠ d → u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r hr =>
  holds.agrees.agree (.reg r) (by
    intro hm
    simp only [Effect.components, hw, List.map_cons, List.map_nil, Write.component, Operand.component,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false, false_or] at hm
    cases hfl : eff.flags <;> simp only [hfl, List.mem_cons, List.not_mem_nil, or_false] at hm
    · rcases hm with hm | hm
      · exact hr (Component.reg.inj hm)
      · cases hm
    · rcases hm with (hm | hm) | hm
      · exact hr (Component.reg.inj hm)
      · cases hm
      · cases hm) rfl

private theorem kp_reg_mem {eff : X86Proofs.Effect} {s u : KernelState} (holds : eff.Holds s u)
    {n1 n2 : Nat} (d : BitVec 5) {v1 : BitVec n1} {a : BitVec 64} {v2 : BitVec n2}
    (hw : eff.writes = [⟨(Operand.reg d : Operand n1), v1⟩, ⟨(Operand.mem a : Operand n2), v2⟩]) :
    ∀ r : BitVec 5, r ≠ d → u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r hr =>
  holds.agrees.agree (.reg r) (by
    intro hm
    simp only [Effect.components, hw, List.map_cons, List.map_nil, Write.component, Operand.component,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false, false_or] at hm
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

private theorem bss_word_byte_after_stores {h s} {u : KernelState} {xs : List (Nat × UInt8)}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    (a : BitVec 64) {n : Nat} (word : BitVec n)
    (read : memLoad u.external a n = word) (i : Nat) (bound : i < n / 8)
    (lo : 0x408000 ≤ a.toNat + i) (hi : a.toNat + i < 0x554728) :
    Control.gateByte u (a.toNat + i) = some (storedByte word i) := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  have hchosenU : LinuxUserProofs.Memory.space u.external = sp := by
    simp only [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, ext, active.1]
    change ((s.external.task? pid1).bind (fun x => s.external.space? x.space)).getD {} = sp
    rw [ht]; dsimp only [Option.bind]; rw [hsp]; rfl
  obtain ⟨v0, hgb0⟩ := Option.isSome_iff_exists.mp (m.images.gateBssReadable ht lo hi)
  have hlim : AddressSpace.userAddressLimit = 140737488351232 := by decide
  have huser : AddressSpace.isUserAddress (a.toNat + i) = true := by
    unfold AddressSpace.isUserAddress; simp only [decide_eq_true_eq]; omega
  unfold Control.gateByte at hgb0
  simp only [ht, hsp, huser, bind, Option.bind, ↓reduceIte] at hgb0
  unfold AddressSpace.readByte? at hgb0
  cases hres : sp.resolve (a.toNat + i) with
  | none => simp [hres] at hgb0
  | some loc =>
    rcases loc with ⟨mp, pg, off⟩
    simp only [hres] at hgb0
    have hperm : mp.permissions.allows AddressSpace.Access.read = true := by
      cases hp : mp.permissions.allows AddressSpace.Access.read
      · simp [hp] at hgb0
      · rfl
    have hidx : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmb : memByte u.external (a + BitVec.ofNat 64 i) = u.external.backing.read pg off := by
      rw [memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega), hchosenU, hidx]
      simp [LinuxUserProofs.Memory.byte, LinuxUserProofs.Memory.location, hres]
    rw [← storedByte_memLoad u.external a i bound, read] at hmb
    have huTask : u.external.task? pid1 = some ref.task := by rw [ext]; exact ht
    have huSp : u.external.space? ref.task.space = some sp := by rw [ext]; exact hsp
    simp only [Control.gateByte, huTask, huSp, huser, bind, Option.bind, ↓reduceIte,
      AddressSpace.readByte?, hres, hperm, hmb]

private theorem memLoad_of_gateBytes {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {a : BitVec 64} {n : Nat} {word : BitVec n}
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + n / 8 ≤ 0x554728) (div8 : n % 8 = 0)
    (bytes : ∀ i < n / 8, Control.gateByte s (a.toNat + i) = some (storedByte word i)) :
    memLoad s.external a n = word := by
  apply memLoad_eq_of_memByte div8
  intro i hi'
  have actual := weights_bss_word_byte m active a (memLoad s.external a n) rfl i hi' (by omega) (by omega)
  have eq := Option.some.inj (actual.symm.trans (bytes i hi'))
  rw [← storedByte_memLoad s.external a i hi', eq]

private theorem bytesAt_of_gateByte_eq {h1 h2 s u} {taskS : Task}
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

private theorem bytesAt_applyByteStores_outside {h s u} {xs : List (Nat × UInt8)}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    {addr : Nat} {bs : ByteArray} (old : bytesAt s addr bs)
    (away : ∀ p ∈ xs, p.1 < addr ∨ addr + bs.size ≤ p.1) :
    bytesAt u addr bs := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  have hchosen : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, active.1, ht, hsp]
  have sep := m.separateBacking sp vm
  have goByte : ∀ (a : Nat) (ys : List (Nat × UInt8)) (b : BackingStore), (∀ x ∈ ys, x.1 ≠ a) →
      sp.readByte? (Cleanup.applyByteStores sp b ys) .read a = sp.readByte? b .read a := by
    intro a ys
    induction ys with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro b haway
      change sp.readByte? (Cleanup.applyByteStores sp (LinuxUserProofs.Memory.writeByte sp b y.1 y.2) ys) .read a = _
      rw [ih _ (fun x hx => haway x (List.mem_cons_of_mem _ hx))]
      have hne : y.1 ≠ a := haway y List.mem_cons_self
      have hbyte := LinuxUserProofs.Memory.byte_writeByte_of_location_ne sp b y.1 y.2 a
        (fun cell h1 h2 => hne (sep _ _ _ h1 h2))
      unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location at hbyte
      cases hres : sp.resolve a with
      | none => simp [AddressSpace.readByte?, hres]
      | some tup =>
        rcases tup with ⟨mp, pg, off⟩
        simp only [hres, Option.map_some] at hbyte
        simp [AddressSpace.readByte?, hres, hbyte]
  have goPref : ∀ (n a : Nat), (∀ p ∈ xs, p.1 < a ∨ a + n ≤ p.1) →
      sp.readPrefix (Cleanup.applyByteStores sp s.external.backing xs) .read a n =
      sp.readPrefix s.external.backing .read a n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro a haway
      have h0 : sp.readByte? (Cleanup.applyByteStores sp s.external.backing xs) .read a =
          sp.readByte? s.external.backing .read a :=
        goByte a xs s.external.backing (fun p hp => by have h := haway p hp; omega)
      have htail := ih (a + 1) (fun p hp => by have h := haway p hp; omega)
      simp only [AddressSpace.readPrefix, h0, htail]
  unfold bytesAt Spec.Gate.memory at old ⊢
  have huTask : u.external.task? pid1 = some ref.task := by rw [ext]; exact ht
  have huSp : u.external.space? ref.task.space = some sp := by rw [ext]; exact hsp
  simp only [ht, hsp, huTask, huSp, bind, Option.bind] at old ⊢
  rw [ext, hchosen, goPref bs.size addr away]
  exact old

private theorem memLoad_applyByteStores_outside {h} {s u : KernelState} {xs : List (Nat × UInt8)}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    {a : BitVec 64} {n : Nat}
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + n / 8 ≤ 0x554728) (div8 : n % 8 = 0)
    (away : ∀ p ∈ xs, p.1 < a.toNat ∨ a.toNat + n / 8 ≤ p.1) :
    memLoad u.external a n = memLoad s.external a n := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  have hchosenS : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, active.1, ht, hsp]
  have hchosenU : LinuxUserProofs.Memory.space u.external = sp := by rw [ext]; exact hchosenS
  have sep := m.separateBacking sp vm
  have go : ∀ (q : Nat) (ys : List (Nat × UInt8)) (b : BackingStore), (∀ x ∈ ys, x.1 ≠ q) →
      LinuxUserProofs.Memory.byte sp (Cleanup.applyByteStores sp b ys) q = LinuxUserProofs.Memory.byte sp b q := by
    intro q ys
    induction ys with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro b haway
      change LinuxUserProofs.Memory.byte sp (Cleanup.applyByteStores sp (LinuxUserProofs.Memory.writeByte sp b y.1 y.2) ys) q = _
      rw [ih _ (fun x hx => haway x (List.mem_cons_of_mem _ hx))]
      exact LinuxUserProofs.Memory.byte_writeByte_of_location_ne sp b y.1 y.2 q
        (fun cell h1 h2 => haway y List.mem_cons_self (sep _ _ _ h1 h2))
  apply memLoad_eq_of_memByte div8
  intro i hi'
  have ha : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmb : memByte u.external (a + BitVec.ofNat 64 i) = memByte s.external (a + BitVec.ofNat 64 i) := by
    rw [memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega),
        memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega), hchosenU, ext, hchosenS]
    exact go _ xs s.external.backing (fun p hp => by have h := away p hp; omega)
  rw [hmb, storedByte_memLoad s.external a i hi']

private theorem writeBytes_mem_range {n : Nat} {addr : BitVec 64} {v : BitVec n}
    (noWrap : addr.toNat + n / 8 < 2 ^ 64) :
    ∀ p ∈ writeBytes ⟨(Operand.mem addr : Operand n), v⟩, addr.toNat ≤ p.1 ∧ p.1 < addr.toNat + n / 8 := by
  intro p hp
  simp only [writeBytes, List.mem_map, List.mem_range] at hp
  obtain ⟨idx, hidx, rfl⟩ := hp
  have hadd : (addr + BitVec.ofNat 64 idx).toNat = addr.toNat + idx := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  dsimp only; rw [hadd]; omega

private theorem signExtend_32_64_of_le {n : Nat} (hle : n ≤ 0x7fffffff) :
    (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.toNat_inj.mp
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem chunkSize_pos (j : Nat) : 0 < chunkSize j := by
  unfold chunkSize; split <;> decide

private theorem chunkSize_le (j : Nat) : chunkSize j ≤ 1048576 := by
  unfold chunkSize; split <;> decide

private theorem openChunk_of_gcmOpen {kw j chunk plain}
    (jBound : j < chunkCount) (cSize : chunk.size = chunkSize j + 16)
    (gcm : Hpke.gcmOpen kw (nonce 0 j) "zdr-w/v1".toUTF8 chunk = some plain)
    (hdr : j ≠ 0 ∨ plain.extract 0 Llama2c.hdrLen = octets Llama2c.header) :
    openChunk kw j chunk = some plain := by
  have h1 : (decide (j < chunkCount) && (chunk.size == chunkSize j + 16)) = true := by
    simp [jBound, cSize]
  have h2 : ((j != 0) || (plain.extract 0 Llama2c.hdrLen == octets Llama2c.header)) = true := by
    rcases hdr with hne | heq
    · simp [hne]
    · simp [heq]
  unfold openChunk
  simp only [guard, h1, ↓reduceIte, bind, Option.bind, gcm, h2, pure]

private theorem littleBytes_4_size (j : Nat) : (littleBytes 4 j).size = 4 := by
  unfold littleBytes ByteArray.toList
  iterate 5 (rw [ByteArray.toList.loop]; simp only [be_size, Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, Nat.lt_irrefl])
  rfl

private noncomputable def weightsPhaseJumpRow : GateEffectSite :=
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

set_option maxRecDepth 16384 in
private theorem weights_indirect_step {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (atPC : s.RIP = 0x4011c0)
    (ax : s.regValue .rax = 2)
    (step : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.RIP = 0x40133a ∧ u.external = s.external ∧
    (∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r]) := by
  have esNil : es = [] := (gate_row_silent weightsPhaseJumpRow inv.endpoint.refined.machine active atPC step).1
  obtain ⟨holds, ext⟩ := weightsPhaseJumpRow.step inv.endpoint.refined.machine active atPC step
  have hwNil : (weightsPhaseJumpRow.effect (attemptState s i.bits)).writes = [] := rfl
  have atRowPC : s.RIP = weightsPhaseJumpRow.pc := atPC
  have hstores : pid1Stores s i = [] := by
    simp only [pid1Stores, atRowPC, weightsPhaseJumpRow.placed, weightsPhaseJumpRow.emits, hwNil]; rfl
  have extEq : u.external = s.external := by rw [ext, hstores]; rfl
  have selU : Control.selected u := ⟨by rw [extEq]; exact active.1, by rw [extEq]; exact active.2⟩
  have dest := (dispatcher_jump_row inv active atPC ⟨2, by decide⟩ ax step).1
  have hkp : ∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r] :=
    kp_nil (eff := weightsPhaseJumpRow.effect (attemptState s i.bits)) holds hwNil
  exact ⟨esNil, selU, BitVec.toNat_inj.mp (dest.trans (by decide +kernel)), extEq, hkp⟩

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

private theorem weights_syscall_issue_preserves_file {h s u i es} {issuePC : BitVec 64}
    (which : issuePC = 0x40016e ∨ issuePC = 0x400232)
    (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = issuePC) (step : Engine.step P s (.run i) = .next u es) :
    (∀ fd, descriptorFile? u pid1 fd = descriptorFile? s pid1 fd) ∧
    (∀ addr bs, bytesAt s addr bs → bytesAt u addr bs) := by
  obtain ⟨caller, _, _⟩ := m.user active
  have phUser : caller.task.phase = .user := by
    have user := caller.user; change caller.task.phase.isUser = true at user
    cases hp : caller.task.phase <;> simp [hp, Task.Phase.isUser] at user ⊢
  have setup := m.syscall active
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [atPC]; rcases which with rfl | rfl <;> decide
  have hi : s.RIP.toNat < 0x407000 := by rw [atPC]; rcases which with rfl | rfl <;> decide
  have single : s.RIP.toNat ∉ ReleasePC.repeatString := by rw [atPC]; rcases which with rfl | rfl <;> decide
  have ready := (m.gateAt active lo hi).ready single
  have code : CodeIn (codeRange s.RIP [0x0f, 0x05]) s := by
    rw [atPC]
    apply (m.code active).mono
    rcases which with rfl | rfl
    · apply Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
        (by simp [Img.sections]) 0x16e 2 <;> decide +kernel
    · apply Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
        (by simp [Img.sections]) 0x232 2 <;> decide +kernel
  obtain ⟨bytes, low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have run := Syscall.engineStep_syscall s pid1 caller.task i caller.selected
    (Option.some_get caller.present).symm phUser caller.spacePresent (ready i) setup.lstar setup.sce bytes low
  obtain ⟨huEq, _⟩ := Step.Result.next.inj (step.symm.trans run)
  have ht : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
  have huExt : u.external = s.external.setTask pid1 {caller.task with phase := .syscall (Syscall.entryOf (attemptState s i.bits))} := by
    rw [huEq]; rfl
  refine ⟨fun fd => ?_, fun addr bs hbs => ?_⟩
  · unfold descriptorFile?; rw [huExt, task?_setTask, ht]; rfl
  · unfold bytesAt Spec.Gate.memory at hbs ⊢; rw [huExt, task?_setTask]; rw [ht] at hbs; exact hbs

private theorem outstanding_snoc_write_or_close {h : List Edge} {e : Edge} {c : Call}
    (noChild : outstandingChild h = none) (call : e.call = some c) (nr : c.nr = 1 ∨ c.nr = 3) :
    outstandingChild (h ++ [e]) = none := by
  rw [outstandingChild_snoc, noChild]
  rcases nr with h1 | h3
  · simp [childAfter, call, h1]
  · simp [childAfter, call, h3]

/-! ### Exit-region tables (`phaseDone`, `recordDone`, `wipe`, `mainDone`) -/

private def phaseDonePCs : List (BitVec 64) :=
  [0x4013a8, 0x4013ab, 0x4013ae, 0x4013b2, 0x4013b4, 0x4013b7, 0x4013c0, 0x4013c3,
   0x4013c6, 0x4013c9, 0x4013cb, 0x4013ce, 0x4013d0, 0x4013d3, 0x4013d7, 0x4013db,
   0x4013df, 0x4013e3, 0x4013e7, 0x4013eb, 0x4013ef, 0x4013f3, 0x4013f6, 0x4013f8,
   0x402bd8, 0x402bda, 0x4032b2, 0x4032b5, 0x4032bb, 0x4032c2, 0x4057dd, 0x4057e4,
   0x4057eb, 0x4057ec, 0x4057ee, 0x4057f0, 0x4057f2, 0x4057f4, 0x4057f5]

private def recordDonePCs : List (BitVec 64) :=
  [0x400025, 0x400028, 0x40002a, 0x40002d, 0x400034, 0x400039, 0x40003b, 0x40003e,
   0x400043, 0x400046]

private def weightsWipePCs : List (BitVec 64) :=
  [0x400047, 0x400049, 0x400050, 0x400057, 0x40005a, 0x40005c, 0x400063, 0x40006a,
   0x40006d, 0x40006f, 0x400076, 0x40007d, 0x400080, 0x400082]

private def mainDonePCs : List (BitVec 64) :=
  [0x400dc3, 0x400dc8, 0x400dca, 0x400dcd, 0x400dd4, 0x400dd8, 0x400dda, 0x400ddd,
   0x400de0, 0x400de3, 0x400de5, 0x400de9, 0x400deb, 0x400df2, 0x400df5, 0x400df9,
   0x400dfd, 0x400e01, 0x400e05, 0x400e09, 0x400e0d, 0x400e11, 0x400e15, 0x400e18,
   0x400e1a, 0x400e1d, 0x400e23, 0x400e2a, 0x40108a, 0x401091, 0x401094, 0x401098,
   0x40109c, 0x4010a0, 0x4010a4, 0x4010a8, 0x4010ac, 0x4010b0, 0x4010b4, 0x4010b8,
   0x4010bc, 0x4010c0, 0x4010c4, 0x4010c8, 0x4010cc, 0x4010d0, 0x4010d4, 0x4010d8,
   0x4010dc, 0x4010e0, 0x4010e6, 0x4010e8, 0x4010ed, 0x4010ef, 0x4010f2, 0x4010f9,
   0x4010fd, 0x4010ff, 0x401102, 0x401105, 0x401108, 0x40110a, 0x40110e, 0x401110,
   0x401117, 0x40111a, 0x40111e, 0x401122, 0x401126, 0x40112a, 0x40112e, 0x401132,
   0x401136, 0x40113a, 0x40113d, 0x40113f, 0x401146]

private def weightsStopPCs : List (BitVec 64) := [0x40114b, 0x400b5d, 0x400e30]
private def weightsStopNats : List Nat := [0x40114b, 0x400b5d, 0x400e30]

private def allWeightsStraight : List (BitVec 64 × BitVec 64) :=
  WeightsRowsA.straightList ++ WeightsRowsB.straightList ++ ReqEndRows.reqEndStraight

private theorem allWeights_straight_step {pc next} (mem : (pc, next) ∈ allWeightsStraight)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = pc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = next := by
  simp only [allWeightsStraight, List.mem_append] at mem
  rcases mem with (mA | mB) | mR
  · exact WeightsRowsA.straight_step mA m active atPC step
  · exact WeightsRowsB.straight_step mB m active atPC step
  · exact ReqEndRows.reqEnd_straight_step mR m active atPC step

private theorem weights_enterSite_some_at_stop {u : KernelState} (sel : Control.selected u)
    (atStop : u.RIP = 0x40114b ∨ u.RIP = 0x400b5d ∨ u.RIP = 0x400e30)
    (notStop : enterSite u = none) : False := by
  have hcur : (u.external.current != some pid1) = false := by simp [sel.1]
  have husr : (!(u.external.task? pid1).any fun t => t.phase.isUser) = false := by simp [sel.2]
  rcases atStop with h | h | h
  · have hnat : u.RIP.toNat = 0x40114b := by rw [h]; rfl
    simp [enterSite, hcur, husr, hnat, ReleasePC.failHeaders] at notStop
  · have hnat : u.RIP.toNat = 0x400b5d := by rw [h]; rfl
    simp [enterSite, hcur, husr, hnat, ReleasePC.failHeaders, ReleasePC.readFrame] at notStop
  · have hnat : u.RIP.toNat = 0x400e30 := by rw [h]; rfl
    simp [enterSite, hcur, husr, hnat, ReleasePC.failHeaders, ReleasePC.readFrame, ReleasePC.ready] at notStop

private structure ExitTableOk (region special : List (BitVec 64)) : Prop where
  covered : (region.map BitVec.toNat).all (fun n =>
    (special.map BitVec.toNat).contains n ||
    (allWeightsStraight.map (·.1.toNat)).contains n ||
    (weightsJumps.map (·.1.toNat)).contains n) = true
  straight : allWeightsStraight.all (fun p =>
    !((region.map BitVec.toNat).contains p.1.toNat && !(special.map BitVec.toNat).contains p.1.toNat) ||
    (region.map BitVec.toNat).contains p.2.toNat) = true
  jumps : weightsJumps.all (fun p =>
    !((region.map BitVec.toNat).contains p.1.toNat && !(special.map BitVec.toNat).contains p.1.toNat) ||
    (((region.map BitVec.toNat).contains (p.2.target p.1).toNat || weightsStopNats.contains (p.2.target p.1).toNat) &&
      (!p.2.conditional ||
        ((region.map BitVec.toNat).contains (BitVec.add p.1 (BitVec.ofNat 64 p.2.length)).toNat ||
          weightsStopNats.contains (BitVec.add p.1 (BitVec.ofNat 64 p.2.length)).toNat)))) = true
  keeps : ∀ pc ∈ region, pc ∉ special → gateKeepsFrames pc.toNat = true

private theorem mem_of_nat_contains {l : List (BitVec 64)} {x : BitVec 64}
    (h : (l.map BitVec.toNat).contains x.toNat = true) : x ∈ l := by
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp (List.mem_of_elem_eq_true h)
  exact (BitVec.toNat_inj.mp eq) ▸ hy

private theorem exit_region_step {region special : List (BitVec 64)}
    (okTable : ExitTableOk region special)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (mem : s.RIP ∈ region) (notSpec : s.RIP ∉ special)
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none) :
    Control.selected u ∧ u.RIP ∈ region ∧ stackChange ⟨s, .run i, u, es⟩ = .keep := by
  have keeps := okTable.keeps s.RIP mem notSpec
  have inR : (region.map BitVec.toNat).contains s.RIP.toNat = true :=
    List.contains_iff_mem.mpr (List.mem_map_of_mem (f := BitVec.toNat) mem)
  have notSp : (special.map BitVec.toNat).contains s.RIP.toNat = false := by
    cases hc : (special.map BitVec.toNat).contains s.RIP.toNat
    · rfl
    · exact (notSpec (mem_of_nat_contains hc)).elim
  have cov := List.all_eq_true.mp okTable.covered s.RIP.toNat (List.mem_map_of_mem (f := BitVec.toNat) mem)
  simp only [notSp, Bool.false_or, Bool.or_eq_true] at cov
  rcases cov with inSt | inJm
  · obtain ⟨⟨a, b⟩, hmem, eqA⟩ := List.mem_map.mp (List.mem_of_elem_eq_true inSt)
    have eqPC : s.RIP = a := (BitVec.toNat_inj.mp eqA).symm
    have chk := List.all_eq_true.mp okTable.straight (a, b) hmem
    rw [← eqPC] at chk
    simp only [inR, notSp, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or] at chk
    obtain ⟨selU, ripU⟩ := allWeights_straight_step hmem m active eqPC step
    exact ⟨selU, ripU ▸ mem_of_nat_contains chk, stackChange_of_keepPC keeps⟩
  · obtain ⟨⟨a, f⟩, hmem, eqA⟩ := List.mem_map.mp (List.mem_of_elem_eq_true inJm)
    have eqPC : s.RIP = a := (BitVec.toNat_inj.mp eqA).symm
    have chk := List.all_eq_true.mp okTable.jumps (a, f) hmem
    rw [← eqPC] at chk
    simp only [inR, notSp, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, Bool.or_eq_true] at chk
    obtain ⟨_, selU, _, _, dest⟩ := weights_jump_step hmem m active eqPC step
    have stopAbsurd : u.RIP ∈ weightsStopPCs → False := fun hs =>
      weights_enterSite_some_at_stop selU (by simpa [weightsStopPCs] using hs) notStop
    have stopMem : ∀ x : BitVec 64, weightsStopNats.contains x.toNat = true → x ∈ weightsStopPCs := fun x hx =>
      mem_of_nat_contains (l := weightsStopPCs) hx
    rw [← eqPC] at dest
    rcases dest with eqT | ⟨hc, eqF⟩
    · rcases chk.1 with inReg | inStop
      · exact ⟨selU, eqT ▸ mem_of_nat_contains inReg, stackChange_of_keepPC keeps⟩
      · exact (stopAbsurd (eqT ▸ stopMem _ inStop)).elim
    · have hf := chk.2
      simp only [hc, Bool.not_true, Bool.false_eq_true, false_or, Bool.or_eq_true] at hf
      rcases hf with inReg | inStop
      · exact ⟨selU, eqF ▸ mem_of_nat_contains inReg, stackChange_of_keepPC keeps⟩
      · exact (stopAbsurd (eqF ▸ stopMem _ inStop)).elim

set_option maxRecDepth 32768 in
private theorem phaseDone_keeps_all :
    (phaseDonePCs.filter (fun p => p != 0x4057f5)).all (fun p => gateKeepsFrames p.toNat) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem recordDone_keeps_all :
    (recordDonePCs.filter (fun p => !([0x40003b, 0x40003e, 0x400046] : List (BitVec 64)).contains p)).all
      (fun p => gateKeepsFrames p.toNat) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem wipe_keeps_all :
    (weightsWipePCs.filter (fun p => !([0x40005a, 0x40006d, 0x400080, 0x400082] : List (BitVec 64)).contains p)).all
      (fun p => gateKeepsFrames p.toNat) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem mainDone_keeps_0 :
    ((mainDonePCs.take 39).map BitVec.toNat).all gateKeepsFrames = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem mainDone_keeps_1 :
    ((mainDonePCs.drop 39).map BitVec.toNat).all gateKeepsFrames = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem phaseDone_table_ok : ExitTableOk phaseDonePCs [0x4057f5] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun pc hp hn => by
    have hf : pc ∈ phaseDonePCs.filter (fun p => p != 0x4057f5) :=
      List.mem_filter.mpr ⟨hp, by simp only [bne_iff_ne, ne_eq]; intro h; exact hn (by simp [h])⟩
    exact List.all_eq_true.mp phaseDone_keeps_all pc hf⟩

set_option maxRecDepth 32768 in
private theorem recordDone_table_ok : ExitTableOk recordDonePCs [0x40003b, 0x40003e, 0x400046] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun pc hp hn => by
    have hf : pc ∈ recordDonePCs.filter (fun p => !([0x40003b, 0x40003e, 0x400046] : List (BitVec 64)).contains p) :=
      List.mem_filter.mpr ⟨hp, by
        cases hc : ([0x40003b, 0x40003e, 0x400046] : List (BitVec 64)).contains pc
        · rfl
        · exact (hn (List.mem_of_elem_eq_true hc)).elim⟩
    exact List.all_eq_true.mp recordDone_keeps_all pc hf⟩

set_option maxRecDepth 32768 in
private theorem wipe_table_ok : ExitTableOk weightsWipePCs [0x40005a, 0x40006d, 0x400080, 0x400082] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun pc hp hn => by
    have hf : pc ∈ weightsWipePCs.filter (fun p => !([0x40005a, 0x40006d, 0x400080, 0x400082] : List (BitVec 64)).contains p) :=
      List.mem_filter.mpr ⟨hp, by
        cases hc : ([0x40005a, 0x40006d, 0x400080, 0x400082] : List (BitVec 64)).contains pc
        · rfl
        · exact (hn (List.mem_of_elem_eq_true hc)).elim⟩
    exact List.all_eq_true.mp wipe_keeps_all pc hf⟩

set_option maxRecDepth 32768 in
private theorem mainDone_table_ok : ExitTableOk mainDonePCs [] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun pc hp _ => by
    have split : mainDonePCs = mainDonePCs.take 39 ++ mainDonePCs.drop 39 :=
      (List.take_append_drop 39 mainDonePCs).symm
    rw [split] at hp
    rcases List.mem_append.mp hp with h0 | h1
    · exact List.all_eq_true.mp mainDone_keeps_0 _ (List.mem_map_of_mem (f := BitVec.toNat) h0)
    · exact List.all_eq_true.mp mainDone_keeps_1 _ (List.mem_map_of_mem (f := BitVec.toNat) h1)⟩

/-! ### Shared WEIGHTS state bundles and 1-line preservation helpers -/

/-- Persistent static parameters of a WEIGHTS invocation (from `WeightsEntry`). -/
private structure WeightsParams where
  kw : ByteArray
  keys : Keys
  j : Nat
  chunk : ByteArray
  fd : Nat
  opened0 : OpenFile
  kwSize : kw.size = 16
  jBound : j < chunkCount
  chunkSizeEq : chunk.size = chunkSize j + 16
  fdBound : fd ≤ 0x7fffffff
  target7 : opened0.target = .file 7
  writable : opened0.Writable
  off0 : opened0.offset = j * chunkSize 0

/-- File 7 kernel invariant at chunk `p.j`, byte offset `fb` (with `fb ≤ chunkSize p.j`). -/
private def WeightsFileState (p : WeightsParams) (fb : Nat) (s : KernelState) : Prop :=
  ∃ md sz ps,
    descriptorFile? s pid1 p.fd = some {p.opened0 with offset := p.j * chunkSize 0 + fb} ∧
    s.external.fileSystem.metadata.get? 7 = some md ∧
    VM.FileWriteInvariant s.external 7 sz ps ∧
    Files.WeightsStorage 222 s.external

private theorem WeightsFileState.of_ext_eq {p fb s u} (ext : u.external = s.external)
    (f : WeightsFileState p fb s) : WeightsFileState p fb u := by
  obtain ⟨md, sz, ps, hfd, hmd, hfw, hst⟩ := f
  exact ⟨md, sz, ps, by rw [descriptorFile?, ext]; exact hfd, by rw [ext]; exact hmd,
    by rw [ext]; exact hfw, by rw [ext]; exact hst⟩

private theorem WeightsFileState.of_setTask {p fb s u task}
    (uExt : u.external = s.external.setTask pid1 task)
    (hfdPres : descriptorFile? u pid1 p.fd = descriptorFile? s pid1 p.fd)
    (f : WeightsFileState p fb s) : WeightsFileState p fb u := by
  obtain ⟨md, sz, ps, hfd, hmd, hfw, hst⟩ := f
  have hfs : u.external.fileSystem = s.external.fileSystem := by rw [uExt]; rfl
  have hsp : u.external.spaces = s.external.spaces := by rw [uExt]; rfl
  have hbk : u.external.backing = s.external.backing := by rw [uExt]; rfl
  exact ⟨md, sz, ps, hfdPres.trans hfd, by rw [hfs]; exact hmd,
    ⟨by rw [hfs]; exact hfw.contents, by rw [hbk]; exact hfw.layout,
     by intro q hq; rw [hbk]; exact hfw.canonical q hq,
     by intro f' hne n ps' hget i p' hpi; rw [hbk]; exact hfw.other f' hne n ps' (hfs ▸ hget) hpi,
     by intro sid sp hsp' a p' hbp; rw [hbk]; exact hfw.mapped sid sp (by simpa [KernelData.space?, hsp] using hsp') a p' hbp,
     by simpa [VM.NoFileMappings, KernelData.space?, hsp] using hfw.unmapped⟩,
    ⟨by rw [hbk]; exact hst.cursor, by intro sz' ps' hget; exact hst.contents sz' ps' (hfs ▸ hget)⟩⟩

private theorem WeightsFileState.of_applyByteStores {p fb s u xs}
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    (f : WeightsFileState p fb s) : WeightsFileState p fb u := by
  obtain ⟨md, sz, ps, hfd, hmd, hfw, hst⟩ := f
  have ⟨fw', stor'⟩ := fileWriteInv_of_applyByteStores ext hfw hst
  exact ⟨md, sz, ps, by simp only [descriptorFile?, KernelData.task?, KernelData.fileTable?, ext]; exact hfd,
    by rw [ext]; exact hmd, fw', stor'⟩

private theorem WeightsFileState.of_tables_applyWrites {p fb s u ws}
    (tables : KernelTables s u) (exactMem : u.external = (applyWrites s ws).external)
    (f : WeightsFileState p fb s) : WeightsFileState p fb u := by
  obtain ⟨md, sz, ps, hfd, hmd, hfw, hst⟩ := f
  have ⟨fw', stor'⟩ := fileWriteInv_of_applyWrites exactMem hfw hst
  exact ⟨md, sz, ps, (descriptorFile?_of_tables tables).trans hfd,
    (metadata_of_tables tables).symm ▸ hmd, fw', stor'⟩

private theorem WeightsFileState.of_solo_nonrun {h s u d es p fb}
    (mi : MachineInv s) (solo : Solo pid1 s) (nonrun : ∀ i, d ≠ .run i)
    (step : Engine.step P s d = .next u es) (f : WeightsFileState p fb s) :
    SameProcessView s u ∧ es = [] ∧ (Edge.mk s d u es).call = none ∧
    (monAt installed (h ++ [⟨s, d, u, es⟩])).session = (monAt installed h).session ∧
    (monAt installed (h ++ [⟨s, d, u, es⟩])).fileBytes = (monAt installed h).fileBytes ∧
    WeightsFileState p fb u := by
  obtain ⟨md, sz, ps, hfd, hmd, hfw, hst⟩ := f
  obtain ⟨v, esNil, noCall, hms, hmf, hfd', hmd', hfw', hst'⟩ :=
    solo_nonrun_preserves_weights mi solo nonrun step hfd p.target7 hmd hfw hst
  exact ⟨v, esNil, noCall, hms, hmf, ⟨md, sz, ps, hfd', hmd', hfw', hst'⟩⟩

private theorem WeightsFileState.of_pending_nonreply {h s u d es task entry p fb}
    (mi : MachineInv s) (curS : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry) (setupS : VM.SyscallSetup s) (procReady : VM.ProcessorReady s)
    (noChild : ProcessDomain s.external none) (nonreply : ∀ ans, d ≠ .reply ans)
    (step : Engine.step P s d = .next u es) (f : WeightsFileState p fb s) :
    u.external.current = some pid1 ∧ u.external.task? pid1 = some task ∧
    VM.SyscallSetup u ∧ VM.ProcessorReady u ∧ ProcessDomain u.external none ∧
    es = [] ∧ (Edge.mk s d u es).call = none ∧
    (∀ a, Control.gateByte u a = Control.gateByte s a) ∧
    u.external.tasks = s.external.tasks ∧ u.external.spaces = s.external.spaces ∧
    u.external.backing = s.external.backing ∧
    (monAt installed (h ++ [⟨s, d, u, es⟩])).session = (monAt installed h).session ∧
    (monAt installed (h ++ [⟨s, d, u, es⟩])).fileBytes = (monAt installed h).fileBytes ∧
    WeightsFileState p fb u := by
  obtain ⟨md, sz, ps, hfd, hmd, hfw, hst⟩ := f
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hfd', hmd', hfw', hst'⟩ :=
    pending_nonreply_preserves_weights mi curS found phaseS setupS procReady noChild nonreply step
      hfd p.target7 hmd hfw hst
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, ⟨md, sz, ps, hfd', hmd', hfw', hst'⟩⟩

/-- Monitor unlock condition before entering the write loop. -/
private def MonUnlock (p : WeightsParams) (h : List Edge) : Prop :=
  ∀ plain : ByteArray, openChunk p.kw p.j p.chunk = some plain →
    (monAt installed h).session.phase = .writing p.kw p.keys p.j ∧
    (monAt installed h).session.actions.back? =
      some (.writeModel p.j plain (p.j + 1 == chunkCount)) ∧
    (monAt installed h).fileBytes = 0

private theorem MonUnlock.of_eq {p h h'}
    (hs : (monAt installed h').session = (monAt installed h).session)
    (hf : (monAt installed h').fileBytes = (monAt installed h).fileBytes)
    (u : MonUnlock p h) : MonUnlock p h' := by
  intro plain hopen
  rw [hs, hf]
  exact u plain hopen

private theorem MonUnlock.snoc_silent {p h s d u es}
    (noCall : (Edge.mk s d u es).call = none) (esNil : es = [])
    (nsmEq : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    (m : MonUnlock p h) : MonUnlock p (h ++ [⟨s, d, u, es⟩]) := by
  have ⟨hs, hf⟩ := monAt_snoc_silent (h := h) (e := ⟨s, d, u, es⟩) noCall (by rw [esNil]; rfl) (nsm_silent_of_eq nsmEq)
  exact m.of_eq hs hf

/-- Active monitor invariant inside the write loop (`fb < chunkSize p.j`). -/
private structure WeightsMonActive (p : WeightsParams) (plain : ByteArray) (fb : Nat) (h : List Edge) : Prop where
  phase : (monAt installed h).session.phase = .writing p.kw p.keys p.j
  actBack : (monAt installed h).session.actions.back? =
    some (.writeModel p.j plain (p.j + 1 == chunkCount))
  fileBytes : (monAt installed h).fileBytes = fb

private theorem WeightsMonActive.of_eq {p plain fb h h'}
    (hs : (monAt installed h').session = (monAt installed h).session)
    (hf : (monAt installed h').fileBytes = (monAt installed h).fileBytes)
    (m : WeightsMonActive p plain fb h) : WeightsMonActive p plain fb h' :=
  ⟨by rw [hs]; exact m.phase, hs.symm ▸ m.actBack, hf.trans m.fileBytes⟩

private theorem WeightsMonActive.snoc_silent {p plain fb h s d u es}
    (noCall : (Edge.mk s d u es).call = none) (esNil : es = [])
    (nsmEq : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    (m : WeightsMonActive p plain fb h) : WeightsMonActive p plain fb (h ++ [⟨s, d, u, es⟩]) := by
  have ⟨hs, hf⟩ := monAt_snoc_silent (h := h) (e := ⟨s, d, u, es⟩) noCall (by rw [esNil]; rfl) (nsm_silent_of_eq nsmEq)
  exact m.of_eq hs hf

/-- A non-run step of a solo PID 1 leaves the monitor session unchanged. -/
private theorem solo_nonrun_session {h : List Edge} {s u : KernelState} {d : Decision} {es : List Event}
    (mi : MachineInv s) (solo : Solo pid1 s) (nonrun : ∀ i, d ≠ .run i)
    (step : Engine.step P s d = .next u es) :
    (monAt installed (h ++ [⟨s, d, u, es⟩])).session = (monAt installed h).session := by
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
      exact (monAt_snoc_silent (h := h) (e := ⟨s, .schedule pid1, s, []⟩) rfl rfl (nsm_silent_of_eq rfl)).1
    · have missing : s.external.task? tid = none := by
        cases htk : s.external.task? tid with
        | none => rfl
        | some v => exact (eq (solo.only tid v htk)).elim
      rw [VM.engine_schedule_absent missing] at step; cases step
  | network sid ev =>
    have view := congrArg EngineSocketView.machine (network_view step)
    change withoutNetworkObjects u = withoutNetworkObjects s at view
    have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
      have kept := congrArg (fun k : KernelState => k.external.drivers.nsmRequests) view
      exact kept
    have hesNil : es = [] := network_no_events mi.sockets step
    exact (monAt_snoc_silent (h := h) (e := ⟨s, .network sid ev, u, es⟩) rfl (by rw [hesNil]; rfl)
      (nsm_silent_of_eq hnsm)).1

/-- Pre-crypto memory invariant: `kw`, `chunk`, `j`, `fd` all live in `[0x4510a0, 0x554728)`. -/
private structure PreCryptoMem (p : WeightsParams) (s : KernelState) : Prop where
  kwAt : bytesAt s 0x4510a0 p.kw
  chunkAt : bytesAt s 0x4510c0 p.chunk
  jAt : bytesAt s 0x5510d8 (littleBytes 4 p.j)
  fdMem : memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 p.fd

private theorem PreCryptoMem.of_sameView {p s u} (v : SameProcessView s u) (m : PreCryptoMem p s) :
    PreCryptoMem p u :=
  ⟨bytesAt_of_sameView v m.kwAt, bytesAt_of_sameView v m.chunkAt, bytesAt_of_sameView v m.jAt,
    (memLoad_of_sameView v 0x5510dc 32).trans m.fdMem⟩

private theorem PreCryptoMem.of_ext_eq {p s u} (ext : u.external = s.external) (m : PreCryptoMem p s) :
    PreCryptoMem p u :=
  ⟨by unfold bytesAt Spec.Gate.memory; rw [ext]; exact m.kwAt,
   by unfold bytesAt Spec.Gate.memory; rw [ext]; exact m.chunkAt,
   by unfold bytesAt Spec.Gate.memory; rw [ext]; exact m.jAt,
   by rw [ext]; exact m.fdMem⟩

private theorem PreCryptoMem.of_stores_outside {h p s u xs}
    (mc : Control.MachineControl h s) (active : Control.selected s)
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    (away : ∀ q ∈ xs, q.1 < 0x4510a0 ∨ 0x554728 ≤ q.1)
    (m : PreCryptoMem p s) : PreCryptoMem p u := by
  have hcLe : 0x4510c0 + p.chunk.size ≤ 0x554728 := by
    have := chunkSize_le p.j; rw [p.chunkSizeEq]; omega
  refine ⟨bytesAt_applyByteStores_outside mc active ext m.kwAt (fun q hq => by
      have := away q hq; rw [p.kwSize]; omega),
    bytesAt_applyByteStores_outside mc active ext m.chunkAt (fun q hq => by
      have := away q hq; omega),
    bytesAt_applyByteStores_outside mc active ext m.jAt (fun q hq => by
      have := away q hq
      have hjSz : (littleBytes 4 p.j).size = 4 := littleBytes_4_size p.j
      rw [hjSz]; omega),
    (memLoad_applyByteStores_outside mc active ext (by decide) (by decide) (by decide) (fun q hq => by
      have := away q hq; change q.1 < 0x5510dc ∨ 0x5510dc + 4 ≤ q.1; omega)).trans m.fdMem⟩

/-- Post-crypto memory invariant: decrypted `plain` at `0x4510c0`, plus `j` and `fd`. -/
private structure PostCryptoMem (p : WeightsParams) (plain : ByteArray) (s : KernelState) : Prop where
  plainAt : bytesAt s 0x4510c0 plain
  jAt : bytesAt s 0x5510d8 (littleBytes 4 p.j)
  fdMem : memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 p.fd

private theorem PostCryptoMem.of_sameView {p plain s u} (v : SameProcessView s u)
    (m : PostCryptoMem p plain s) : PostCryptoMem p plain u :=
  ⟨bytesAt_of_sameView v m.plainAt, bytesAt_of_sameView v m.jAt,
    (memLoad_of_sameView v 0x5510dc 32).trans m.fdMem⟩

private theorem PostCryptoMem.of_ext_eq {p plain s u} (ext : u.external = s.external)
    (m : PostCryptoMem p plain s) : PostCryptoMem p plain u :=
  ⟨by unfold bytesAt Spec.Gate.memory; rw [ext]; exact m.plainAt,
   by unfold bytesAt Spec.Gate.memory; rw [ext]; exact m.jAt,
   by rw [ext]; exact m.fdMem⟩

private theorem PostCryptoMem.of_stores_outside {h p plain s u xs}
    (mc : Control.MachineControl h s) (active : Control.selected s)
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    (plainSize : plain.size = chunkSize p.j)
    (away : ∀ q ∈ xs, q.1 < 0x4510a0 ∨ 0x554728 ≤ q.1)
    (m : PostCryptoMem p plain s) : PostCryptoMem p plain u := by
  have hpLe : 0x4510c0 + plain.size ≤ 0x554728 := by
    have := chunkSize_le p.j; rw [plainSize]; omega
  refine ⟨bytesAt_applyByteStores_outside mc active ext m.plainAt (fun q hq => by
      have := away q hq; omega),
    bytesAt_applyByteStores_outside mc active ext m.jAt (fun q hq => by
      have := away q hq
      have hjSz : (littleBytes 4 p.j).size = 4 := littleBytes_4_size p.j
      rw [hjSz]; omega),
    (memLoad_applyByteStores_outside mc active ext (by decide) (by decide) (by decide) (fun q hq => by
      have := away q hq; change q.1 < 0x5510dc ∨ 0x5510dc + 4 ≤ q.1; omega)).trans m.fdMem⟩

/-! ### Per-region register state predicates -/

private def PrologueState (p : WeightsParams) (base : List CallFrame) (h : List Edge) (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x400da8 => callStack h = base ∧
      s.regValue .rsp = 0x44bfa0 ∧ s.regValue .r14 = BitVec.ofNat 64 p.chunk.size
  | 0x400daf => callStack h = base ∧
      s.regValue .rsp = 0x44bfa0 ∧ s.regValue .r14 = BitVec.ofNat 64 p.chunk.size ∧
      s.regValue .rdi = 0x44e040
  | 0x400db6 => callStack h = base ∧
      s.regValue .rsp = 0x44bfa0 ∧ s.regValue .r14 = BitVec.ofNat 64 p.chunk.size ∧
      s.regValue .rdi = 0x44e040
  | 0x400dbb => callStack h = base ∧
      s.regValue .rsp = 0x44bfa0 ∧ s.regValue .r14 = BitVec.ofNat 64 p.chunk.size ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3
  | 0x400dbe => callStack h = base ∧
      s.regValue .rsp = 0x44bfa0 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x400014 => ∃ f_rec, callStack h = f_rec :: base ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x44bf98 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x400016 => ∃ f_rec, callStack h = f_rec :: base ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x400019 => ∃ f_rec, callStack h = f_rec :: base ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x400020 => ∃ f_rec, callStack h = f_rec :: base ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x448000 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x4011a0 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x447ff8 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x4011a1 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x447ff0 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x4011a3 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x447fe8 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x4011a5 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x447fe0 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x4011a7 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x447fd8 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x4011a9 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x447fd0 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x4011aa => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x447fc8 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x4011b1 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rdi = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x4011b4 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rbx = 0x44e040 ∧ s.regValue .rdx = 3 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x4011b7 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rbx = 0x44e040 ∧ s.regValue .rax = 2 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x4011ba => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rbx = 0x44e040 ∧ s.regValue .rax = 2 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧
      condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x4011c0 => ∃ f_phase f_rec, callStack h = f_phase :: f_rec :: base ∧
      f_phase.continuation = 0x400025 ∧ f_rec.continuation = 0x400dc3 ∧
      s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rbx = 0x44e040 ∧ s.regValue .rax = 2 ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | _ => False

private def prologueAllPCs : List (BitVec 64) :=
  [0x400da8, 0x400daf, 0x400db6, 0x400dbb, 0x400dbe, 0x400014, 0x400016, 0x400019, 0x400020,
   0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa, 0x4011b1, 0x4011b4,
   0x4011b7, 0x4011ba, 0x4011c0]

private def PreCryptoState (p : WeightsParams) (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x40133a => s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x401341 => s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧
      condHolds 3 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x401347 => s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x40134d => s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧ s.regValue .rax = BitVec.ofNat 64 p.j
  | 0x401350 => s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧
      s.regValue .rax = bswapSpec (BitVec.ofNat 64 p.j)
  | 0x40135b => s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧
      s.regValue .rax = bswapSpec (BitVec.ofNat 64 p.j) ∧
      (∀ k < 4, Control.gateByte s (0x447bb0 + k) = some (storedByte (0 : BitVec 32) k))
  | 0x401363 => s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧
      bytesAt s 0x447bb0 (nonce 0 p.j)
  | 0x401367 => s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧
      bytesAt s 0x447bb0 (nonce 0 p.j) ∧ condHolds 2 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x40136d => s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧ bytesAt s 0x447bb0 (nonce 0 p.j)
  | 0x401374 => s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧ bytesAt s 0x447bb0 (nonce 0 p.j) ∧
      s.regValue .r14 = 0x4510c0
  | 0x40137b => s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧ bytesAt s 0x447bb0 (nonce 0 p.j) ∧
      s.regValue .r14 = 0x4510c0 ∧ s.regValue .rdi = 0x4510a0
  | 0x401383 => s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧ bytesAt s 0x447bb0 (nonce 0 p.j) ∧
      s.regValue .r14 = 0x4510c0 ∧ s.regValue .rdi = 0x4510a0 ∧ s.regValue .rsi = 0x447bb0
  | 0x401386 => bytesAt s 0x447bb0 (nonce 0 p.j) ∧
      s.regValue .r14 = 0x4510c0 ∧ s.regValue .rdi = 0x4510a0 ∧ s.regValue .rsi = 0x447bb0 ∧
      s.regValue .r9 = BitVec.ofNat 64 p.chunk.size
  | 0x40138b => bytesAt s 0x447bb0 (nonce 0 p.j) ∧
      s.regValue .r14 = 0x4510c0 ∧ s.regValue .rdi = 0x4510a0 ∧ s.regValue .rsi = 0x447bb0 ∧
      s.regValue .r9 = BitVec.ofNat 64 p.chunk.size ∧ s.regValue .rcx = 8
  | 0x401392 => bytesAt s 0x447bb0 (nonce 0 p.j) ∧
      s.regValue .r14 = 0x4510c0 ∧ s.regValue .rdi = 0x4510a0 ∧ s.regValue .rsi = 0x447bb0 ∧
      s.regValue .r9 = BitVec.ofNat 64 p.chunk.size ∧ s.regValue .rcx = 8 ∧ s.regValue .rdx = 0x4070d0
  | 0x401395 => bytesAt s 0x447bb0 (nonce 0 p.j) ∧
      s.regValue .r14 = 0x4510c0 ∧ s.regValue .rdi = 0x4510a0 ∧ s.regValue .rsi = 0x447bb0 ∧
      s.regValue .r9 = BitVec.ofNat 64 p.chunk.size ∧ s.regValue .rcx = 8 ∧ s.regValue .rdx = 0x4070d0 ∧
      s.regValue .r8 = 0x4510c0
  | 0x401398 => bytesAt s 0x447bb0 (nonce 0 p.j) ∧
      s.regValue .r14 = 0x4510c0 ∧ s.regValue .rdi = 0x4510a0 ∧ s.regValue .rsi = 0x447bb0 ∧
      s.regValue .r9 = BitVec.ofNat 64 p.chunk.size ∧ s.regValue .rcx = 8 ∧ s.regValue .rdx = 0x4070d0 ∧
      s.regValue .r8 = 0x4510c0 ∧ s.regValue .r15 = BitVec.ofNat 64 p.chunk.size
  | _ => False

private def preCryptoPCs : List (BitVec 64) :=
  [0x40133a, 0x401341, 0x401347, 0x40134d, 0x401350, 0x40135b, 0x401363, 0x401367,
   0x40136d, 0x401374, 0x40137b, 0x401383, 0x401386, 0x40138b, 0x401392, 0x401395, 0x401398]

private def PostCryptoOkState (p : WeightsParams) (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x40139d => s.regValue .r15 = BitVec.ofNat 64 p.chunk.size ∧ (s.regValue .rax).setWidth 32 = 0
  | 0x4013a0 => s.regValue .r15 = BitVec.ofNat 64 p.chunk.size ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧
      (s.regValue .rax).setWidth 32 = 0
  | 0x4013a2 => s.regValue .r15 = BitVec.ofNat 64 p.chunk.size ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧
      condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  | 0x403111 => s.regValue .r15 = BitVec.ofNat 64 p.chunk.size ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x403115 => s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j) ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size
  | 0x40311b => s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j) ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧
      s.regValue .rax = BitVec.ofNat 64 p.j
  | 0x40311d => s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j) ∧ s.regValue .rcx = BitVec.ofNat 64 p.chunk.size ∧
      condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = decide (p.j = 0)
  | 0x40311f => p.j ≠ 0 ∧ s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j)
  | 0x403122 => p.j ≠ 0 ∧ s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j) ∧
      condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  | _ => False

private def postCryptoOkPCs : List (BitVec 64) :=
  [0x40139d, 0x4013a0, 0x4013a2, 0x403111, 0x403115, 0x40311b, 0x40311d, 0x40311f, 0x403122]

private def WriteLoopState (p : WeightsParams) (fb : Nat) (base : List CallFrame)
    (f_phase f_rec : CallFrame) (h : List Edge) (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x4031cb => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧ fb = 0
  | 0x4031d2 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .r12 = BitVec.ofNat 64 p.fd
  | 0x4031e0 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .r12 = BitVec.ofNat 64 p.fd
  | 0x4031e3 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .r12 = BitVec.ofNat 64 p.fd ∧ s.regValue .rdi = BitVec.ofNat 64 p.fd
  | 0x4031e6 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .r12 = BitVec.ofNat 64 p.fd ∧ s.regValue .rdi = BitVec.ofNat 64 p.fd ∧
      s.regValue .rsi = 0x4510c0 + BitVec.ofNat 64 fb
  | 0x4031e9 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .r12 = BitVec.ofNat 64 p.fd ∧ s.regValue .rdi = BitVec.ofNat 64 p.fd ∧
      s.regValue .rsi = 0x4510c0 + BitVec.ofNat 64 fb ∧
      s.regValue .rdx = BitVec.ofNat 64 (chunkSize p.j - fb)
  | 0x400160 | 0x400163 | 0x400166 | 0x400169 =>
      (∃ f_wr, callStack h = f_wr :: f_phase :: f_rec :: base) ∧
      s.regValue .rsp = 0x4479c8 ∧ memLoad s.external 0x4479c8 64 = 0x4031ee ∧
      s.regValue .r12 = BitVec.ofNat 64 p.fd ∧ s.regValue .rdi = BitVec.ofNat 64 p.fd ∧
      s.regValue .rsi = 0x4510c0 + BitVec.ofNat 64 fb ∧
      s.regValue .rdx = BitVec.ofNat 64 (chunkSize p.j - fb)
  | 0x40016e =>
      (∃ f_wr, callStack h = f_wr :: f_phase :: f_rec :: base) ∧
      s.regValue .rsp = 0x4479c8 ∧ memLoad s.external 0x4479c8 64 = 0x4031ee ∧
      s.regValue .r12 = BitVec.ofNat 64 p.fd ∧ s.regValue .rdi = BitVec.ofNat 64 p.fd ∧
      s.regValue .rsi = 0x4510c0 + BitVec.ofNat 64 fb ∧
      s.regValue .rdx = BitVec.ofNat 64 (chunkSize p.j - fb) ∧ s.regValue .rax = 1
  | _ => False

private def writeLoopPCs : List (BitVec 64) :=
  [0x4031cb, 0x4031d2, 0x4031e0, 0x4031e3, 0x4031e6, 0x4031e9,
   0x400160, 0x400163, 0x400166, 0x400169, 0x40016e]

private def WritePostErrState (base : List CallFrame) (f_phase f_rec : CallFrame)
    (h : List Edge) (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x400170 => (∃ f_wr, callStack h = f_wr :: f_phase :: f_rec :: base) ∧
      s.regValue .rsp = 0x4479c8 ∧ memLoad s.external 0x4479c8 64 = 0x4031ee ∧
      (s.regValue .rax).toInt < 0 ∧ s.regValue .rax ≠ -4
  | 0x4031ee => callStack h = f_phase :: f_rec :: base ∧
      (s.regValue .rax).toInt < 0 ∧ s.regValue .rax ≠ -4
  | 0x4031f2 => callStack h = f_phase :: f_rec :: base ∧
      (s.regValue .rax).toInt < 0 ∧ condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x4031f4 => callStack h = f_phase :: f_rec :: base ∧ (s.regValue .rax).toInt < 0
  | 0x4031f7 => callStack h = f_phase :: f_rec :: base ∧
      condHolds 14 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  | _ => False

private def writePostErrPCs : List (BitVec 64) :=
  [0x400170, 0x4031ee, 0x4031f2, 0x4031f4, 0x4031f7]

private def WritePostOkState (p : WeightsParams) (fb n : Nat) (base : List CallFrame)
    (f_phase f_rec : CallFrame) (h : List Edge) (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x400170 => (∃ f_wr, callStack h = f_wr :: f_phase :: f_rec :: base) ∧
      s.regValue .rsp = 0x4479c8 ∧ memLoad s.external 0x4479c8 64 = 0x4031ee ∧
      s.regValue .rax = BitVec.ofNat 64 n ∧
      s.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 fb ∧
      s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - fb)
  | 0x4031ee => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rax = BitVec.ofNat 64 n ∧
      s.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 fb ∧
      s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - fb)
  | 0x4031f2 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rax = BitVec.ofNat 64 n ∧
      s.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 fb ∧
      s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - fb) ∧
      condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x4031f4 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rax = BitVec.ofNat 64 n ∧
      s.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 fb ∧
      s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - fb)
  | 0x4031f7 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rax = BitVec.ofNat 64 n ∧
      s.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 fb ∧
      s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - fb) ∧
      condHolds 14 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x4031fd => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rax = BitVec.ofNat 64 n ∧
      s.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 fb ∧
      s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - fb)
  | 0x403200 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rax = BitVec.ofNat 64 n ∧
      s.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 fb ∧
      s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - fb) ∧
      condHolds 2 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x403206 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rax = BitVec.ofNat 64 n ∧
      s.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 fb ∧
      s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - fb)
  | 0x403209 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rax = BitVec.ofNat 64 n ∧
      s.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 (fb + n) ∧
      s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - fb)
  | 0x40320c => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 (fb + n) ∧
      s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - (fb + n)) ∧
      condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = decide (fb + n < chunkSize p.j)
  | _ => False

private def writePostOkPCs : List (BitVec 64) :=
  [0x400170, 0x4031ee, 0x4031f2, 0x4031f4, 0x4031f7, 0x4031fd, 0x403200, 0x403206, 0x403209, 0x40320c]

private def AfterWriteNotLastState (j : Nat) (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x40320e => bytesAt s 0x5510d8 (littleBytes 4 j)
  | 0x403214 => s.regValue .rax = BitVec.ofNat 64 j
  | 0x403216 => s.regValue .rax = BitVec.ofNat 64 (j + 1)
  | 0x40321c => s.regValue .rax = BitVec.ofNat 64 (j + 1) ∧ bytesAt s 0x5510d8 (littleBytes 4 (j + 1))
  | 0x403221 => condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true ∧
      bytesAt s 0x5510d8 (littleBytes 4 (j + 1))
  | _ => False

private def afterWriteNotLastPCs : List (BitVec 64) :=
  [0x40320e, 0x403214, 0x403216, 0x40321c, 0x403221]

private def AfterWriteLastState (p : WeightsParams) (base : List CallFrame)
    (f_phase f_rec : CallFrame) (h : List Edge) (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x40320e => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      bytesAt s 0x5510d8 (littleBytes 4 p.j) ∧ memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 p.fd
  | 0x403214 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rax = BitVec.ofNat 64 p.j ∧ memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 p.fd
  | 0x403216 | 0x40321c => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rax = BitVec.ofNat 64 (p.j + 1) ∧ memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 p.fd
  | 0x403221 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false ∧ memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 p.fd
  | 0x403227 | 0x40322e | 0x403235 | 0x40323c | 0x403243 | 0x40324a | 0x403251 | 0x403258
  | 0x40325f | 0x403266 | 0x40326d | 0x403274 | 0x40327b | 0x403282 | 0x403289 | 0x403290
  | 0x403297 => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 p.fd
  | 0x40329e | 0x4032a8 | 0x4032ad => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rdi = BitVec.ofNat 64 p.fd
  | 0x4032ab => callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
      s.regValue .rdi = BitVec.ofNat 64 p.fd ∧ condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x400220 | 0x400222 | 0x400224 | 0x400227 | 0x40022a | 0x40022d =>
      (∃ f_cl, callStack h = f_cl :: f_phase :: f_rec :: base) ∧
      s.regValue .rsp = 0x4479c8 ∧ memLoad s.external 0x4479c8 64 = 0x4032b2 ∧
      s.regValue .rdi = BitVec.ofNat 64 p.fd
  | 0x400232 =>
      (∃ f_cl, callStack h = f_cl :: f_phase :: f_rec :: base) ∧
      s.regValue .rsp = 0x4479c8 ∧ memLoad s.external 0x4479c8 64 = 0x4032b2 ∧
      s.regValue .rdi = BitVec.ofNat 64 p.fd ∧ s.regValue .rax = 3
  | _ => False

private def afterWriteLastPCs : List (BitVec 64) :=
  [0x40320e, 0x403214, 0x403216, 0x40321c, 0x403221,
   0x403227, 0x40322e, 0x403235, 0x40323c, 0x403243, 0x40324a, 0x403251, 0x403258,
   0x40325f, 0x403266, 0x40326d, 0x403274, 0x40327b, 0x403282, 0x403289, 0x403290,
   0x403297, 0x40329e, 0x4032a8, 0x4032ab, 0x4032ad,
   0x400220, 0x400222, 0x400224, 0x400227, 0x40022a, 0x40022d, 0x400232]

/-! ### Forward invariant `SoloWeightsInv` -/

section WeightsRegion
private local instance instWeightsControlBindings : X86.Machine.Bindings := Platform.Profile.bindings 0

private inductive SoloWeightsInv (p : WeightsParams) (base : List CallFrame) (h : List Edge) (s : KernelState) : Prop where
  | prologue (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (mem : PreCryptoMem p s) (file : WeightsFileState p 0 s) (mon : MonUnlock p h)
      (pc : s.RIP ∈ prologueAllPCs) (st : PrologueState p base h s)
  | preCrypto (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0)
      (mem : PreCryptoMem p s) (file : WeightsFileState p 0 s) (mon : MonUnlock p h)
      (pc : s.RIP ∈ preCryptoPCs) (st : PreCryptoState p s)
  | crypto (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_crypto f_phase f_rec : CallFrame) (stk : callStack h = f_crypto :: f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (preHist postHist : List Edge) (callE : Edge)
      (histEq : h = preHist ++ callE :: postHist)
      (callInfo : CryptoCall .aesGcm callE 0x40139d)
      (callPC : callE.before.RIP = 0x401398)
      (callAfterRIP : callE.after.RIP = 0x30001240)
      (callAfterSel : callE.after.external.current = some pid1)
      (callRbx : callE.after.regValue .rbx = 0x44e040)
      (callR14 : callE.after.regValue .r14 = 0x4510c0)
      (callR15 : callE.after.regValue .r15 = BitVec.ofNat 64 p.chunk.size)
      (callR8 : callE.after.regValue .r8 = 0x4510c0)
      (callR9 : callE.after.regValue .r9 = BitVec.ofNat 64 p.chunk.size)
      (callRspBefore : callE.before.regValue .rsp = 0x4479d0)
      (callRspAfter : callE.after.regValue .rsp = 0x4479c8)
      (callArgs : WeightsCaller callE.before p.kw p.j p.chunk)
      (inside : ∀ edge ∈ postHist, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = 0x40139d ∧
        reg edge.before .rsp = reg callE.before .rsp))
      (c : CertifiedInvocation .aesGcm callE 0x40139d)
      (r : RamState) (n : Nat)
      (path : LinuxUserProofs.Bridge.Path c.boundary n r c.final)
      (live : c.live r s)
      (jAt : bytesAt s 0x5510d8 (littleBytes 4 p.j))
      (fdMem : memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 p.fd)
      (file : WeightsFileState p 0 s) (mon : MonUnlock p h)
  | postCryptoFail (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (pc : s.RIP = 0x40139d ∨ s.RIP = 0x4013a0 ∨ s.RIP = 0x4013a2)
      (raxNz : s.RIP = 0x40139d ∨ s.RIP = 0x4013a0 → (s.regValue .rax).setWidth 32 ≠ 0)
      (zfFalse : s.RIP = 0x4013a2 → condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false)
  | postCryptoOk (plain : ByteArray) (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (gcmOk : Hpke.gcmOpen p.kw (nonce 0 p.j) "zdr-w/v1".toUTF8 p.chunk = some plain)
      (plainSize : plain.size = chunkSize p.j)
      (rbx : s.regValue .rbx = 0x44e040) (r14 : s.regValue .r14 = 0x4510c0) (rsp : s.regValue .rsp = 0x4479d0)
      (mem : PostCryptoMem p plain s) (file : WeightsFileState p 0 s) (mon : MonUnlock p h)
      (pc : s.RIP ∈ postCryptoOkPCs) (st : PostCryptoOkState p s)
  | header (plain : ByteArray) (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (jZero : p.j = 0)
      (gcmOk : Hpke.gcmOpen p.kw (nonce 0 p.j) "zdr-w/v1".toUTF8 p.chunk = some plain)
      (plainSize : plain.size = chunkSize p.j)
      (mem : PostCryptoMem p plain s) (file : WeightsFileState p 0 s) (mon : MonUnlock p h)
      (hs : HeaderState base f_phase f_rec h s)
  | writeLoop (plain : ByteArray) (fb : Nat) (solo : Solo pid1 s)
      (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (plainSize : plain.size = chunkSize p.j) (fbLt : fb < chunkSize p.j)
      (rbx : s.regValue .rbx = 0x44e040)
      (r14 : s.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 fb)
      (r15 : s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - fb))
      (mem : PostCryptoMem p plain s) (file : WeightsFileState p fb s) (mon : WeightsMonActive p plain fb h)
      (pc : s.RIP ∈ writeLoopPCs) (st : WriteLoopState p fb base f_phase f_rec h s)
  | writePending (plain : ByteArray) (fb : Nat) (noChild : outstandingChild h = none)
      (f_wr f_phase f_rec : CallFrame) (stk : callStack h = f_wr :: f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (plainSize : plain.size = chunkSize p.j) (fbLt : fb < chunkSize p.j)
      (task : Task) (entry : SyscallEntry)
      (curS : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
      (phaseS : task.phase = .syscall entry)
      (setupS : VM.SyscallSetup s) (procReady : VM.ProcessorReady s)
      (domNone : ProcessDomain s.external none)
      (fromIssue : ∃ (issueBefore : KernelState) (jIn : StepInputs),
        ReadyToStepAt 0 true issueBefore ∧ issueBefore.RIP = 0x40016e ∧
        entry = Syscall.entryOf (attemptState issueBefore jIn.bits))
      (nr1 : Engine.syscallNumber entry.context = 1)
      (arg1 : (Engine.syscallArguments entry.context).arg1 = BitVec.ofNat 64 p.fd)
      (arg2 : (Engine.syscallArguments entry.context).arg2 = 0x4510c0 + BitVec.ofNat 64 fb)
      (arg3 : (Engine.syscallArguments entry.context).arg3 = BitVec.ofNat 64 (chunkSize p.j - fb))
      (ctxRbx : entry.context.get .rbx = 0x44e040)
      (ctxR12 : entry.context.get .r12 = BitVec.ofNat 64 p.fd)
      (ctxR14 : entry.context.get .r14 = 0x4510c0 + BitVec.ofNat 64 fb)
      (ctxR15 : entry.context.get .r15 = BitVec.ofNat 64 (chunkSize p.j - fb))
      (ctxRsp : entry.context.get .rsp = 0x4479c8)
      (slotBytes : ∀ k < 8, Control.gateByte s (0x4479c8 + k) = some (storedByte (0x4031ee : BitVec 64) k))
      (fdBytes : ∀ k < 4, Control.gateByte s (0x5510dc + k) = some (storedByte (BitVec.ofNat 32 p.fd) k))
      (plainAt : bytesAt s 0x4510c0 plain)
      (jAt : bytesAt s 0x5510d8 (littleBytes 4 p.j))
      (file : WeightsFileState p fb s) (mon : WeightsMonActive p plain fb h)
  | writePostErr (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (pc : s.RIP ∈ writePostErrPCs) (st : WritePostErrState base f_phase f_rec h s)
  | writePostOk (plain : ByteArray) (fb n : Nat) (solo : Solo pid1 s)
      (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (plainSize : plain.size = chunkSize p.j) (fbLt : fb < chunkSize p.j)
      (nPos : 0 < n) (nLe : n ≤ chunkSize p.j - fb)
      (rbx : s.regValue .rbx = 0x44e040) (r12 : s.regValue .r12 = BitVec.ofNat 64 p.fd)
      (mem : PostCryptoMem p plain s) (file : WeightsFileState p (fb + n) s)
      (monPost : if fb + n = chunkSize p.j ∧ p.j + 1 < chunkCount
        then (monAt installed h).session.phase = .weights p.kw p.keys (p.j + 1)
        else WeightsMonActive p plain (fb + n) h)
      (pc : s.RIP ∈ writePostOkPCs) (st : WritePostOkState p fb n base f_phase f_rec h s)
  | afterWriteNotLast (j : Nat) (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (jLt : j + 1 < chunkCount) (rbx : s.regValue .rbx = 0x44e040)
      (pc : s.RIP ∈ afterWriteNotLastPCs) (st : AfterWriteNotLastState j s)
      (jEq : j = p.j) (mon : (monAt installed h).session.phase = .weights p.kw p.keys (j + 1))
  | afterWriteLast (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (lastChunk : p.j + 1 = chunkCount) (rbx : s.regValue .rbx = 0x44e040)
      (file : WeightsFileState p (chunkSize p.j) s)
      (monPhase : (monAt installed h).session.phase = .writing p.kw p.keys p.j)
      (monFull : (monAt installed h).fileBytes = chunkSize p.j)
      (pc : s.RIP ∈ afterWriteLastPCs) (st : AfterWriteLastState p base f_phase f_rec h s)
  | closePending (noChild : outstandingChild h = none)
      (f_cl f_phase f_rec : CallFrame) (stk : callStack h = f_cl :: f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (lastChunk : p.j + 1 = chunkCount)
      (task : Task) (entry : SyscallEntry)
      (curS : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
      (phaseS : task.phase = .syscall entry)
      (setupS : VM.SyscallSetup s) (procReady : VM.ProcessorReady s)
      (domNone : ProcessDomain s.external none)
      (fromIssue : ∃ (issueBefore : KernelState) (jIn : StepInputs),
        ReadyToStepAt 0 true issueBefore ∧ issueBefore.RIP = 0x400232 ∧
        entry = Syscall.entryOf (attemptState issueBefore jIn.bits))
      (nr3 : Engine.syscallNumber entry.context = 3)
      (arg1 : (Engine.syscallArguments entry.context).arg1 = BitVec.ofNat 64 p.fd)
      (ctxRsp : entry.context.get .rsp = 0x4479c8)
      (slotBytes : ∀ k < 8, Control.gateByte s (0x4479c8 + k) = some (storedByte (0x4032b2 : BitVec 64) k))
      (file : WeightsFileState p (chunkSize p.j) s)
      (monPhase : (monAt installed h).session.phase = .writing p.kw p.keys p.j)
      (monFull : (monAt installed h).fileBytes = chunkSize p.j)
  | closePost (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_cl f_phase f_rec : CallFrame) (stk : callStack h = f_cl :: f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (pc : s.RIP = 0x400234) (rsp : s.regValue .rsp = 0x4479c8)
      (slot : memLoad s.external 0x4479c8 64 = 0x4032b2)
  | phaseDone (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_phase f_rec : CallFrame) (stk : callStack h = f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
      (pc : s.RIP ∈ phaseDonePCs)
  | recordDone (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_rec : CallFrame) (stk : callStack h = f_rec :: base)
      (recCont : f_rec.continuation = 0x400dc3) (pc : s.RIP ∈ recordDonePCs)
  | wipe (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (f_wipe f_rec : CallFrame) (stk : callStack h = f_wipe :: f_rec :: base)
      (wipeCont : f_wipe.continuation = 0x400043) (recCont : f_rec.continuation = 0x400dc3)
      (pc : s.RIP ∈ weightsWipePCs)
  | mainDone (solo : Solo pid1 s) (noChild : outstandingChild h = none)
      (stk : callStack h = base) (pc : s.RIP ∈ mainDonePCs)

/-! ### Step 1: `prologue` (`0x400da8..0x4011c0`) -/

private theorem prologue_of_sameView {p base h h' s u} (v : SameProcessView s u)
    (stkEq : callStack h' = callStack h) (pc : s.RIP ∈ prologueAllPCs)
    (st : PrologueState p base h s) : PrologueState p base h' u := by
  have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
  have hflg : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
    (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
  simp only [prologueAllPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    (unfold PrologueState at st ⊢; rw [hrip, h1]; rw [h1] at st; simpa only [stkEq, hreg, hflg] using st)

set_option maxHeartbeats 800000 in
private theorem step_prologue {base h s w i u es w' p}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (mem : PreCryptoMem p s) (file : WeightsFileState p 0 s) (mon : MonUnlock p h)
    (pc : s.RIP ∈ prologueAllPCs) (st : PrologueState p base h s) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have pushLowStep {row : GateEffectSite} {v : KernelState → BitVec 64}
      (atPC : s.RIP = row.pc)
      (eff : ∀ st', (row.effect st').writes = [⟨(Operand.reg 4 : Operand 64), st'.regValue .rsp - 8⟩, ⟨(Operand.mem (st'.regValue .rsp - 8) : Operand 64), v st'⟩])
      (hr : ∀ st', (row.effect st').rip = row.pc + BitVec.ofNat 64 row.bytes.length)
      (spLo : 0x447fc8 ≤ (s.regValue .rsp - 8).toNat) (spHi : (s.regValue .rsp - 8).toNat + 8 ≤ 0x448000) :
      es = [] ∧ Control.selected u ∧ u.RIP = row.pc + BitVec.ofNat 64 row.bytes.length ∧
      u.regValue .rsp = s.regValue .rsp - 8 ∧ (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
      PreCryptoMem p u ∧ WeightsFileState p 0 u ∧ MonUnlock p (h ++ [⟨s, .run i, u, es⟩]) := by
    obtain ⟨esNil, selU, holds, ext, hst⟩ := mem_row_step row m sel atPC step
    have hw := eff (attemptState s i.bits)
    have hspU : u.regValue .rsp = s.regValue .rsp - 8 := by
      have hw1 := holds.writes; rw [hw] at hw1; exact hw1.1
    have kp := kp_reg_mem holds 4 hw
    have away : ∀ q ∈ pid1Stores s i, q.1 < 0x4510a0 ∨ 0x554728 ≤ q.1 := by
      intro q hq
      rw [hst, hw] at hq
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      rcases List.mem_append.mp hq with bad | good
      · cases bad
      · have hspEq : (attemptState s i.bits).regValue .rsp = s.regValue .rsp := rfl
        rw [hspEq] at good
        have hrng := writeBytes_mem_range (by omega) q good; omega
    exact ⟨esNil, selU, holds.rip.trans (hr _), hspU, kp,
      mem.of_stores_outside m sel ext away, file.of_applyByteStores ext,
      mon.snoc_silent rfl esNil (by rw [ext])⟩
  simp only [prologueAllPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x400da8: mov $0x44e040, %rdi
    rw [PrologueState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsA.row400da8 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 7 rfl
    exact .prologue (solo_of_selected invU selU noChildU) noChildU (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        by change u.regValue .rsp = 0x44bfa0; rw [show u.regValue .rsp = s.regValue .rsp from kp 4 (by decide)]; exact st.2.1,
        (kp 14 (by decide)).trans st.2.2, holds.writes⟩)
  · -- 0x400daf: mov $0x44e008, %rsi
    rw [PrologueState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsA.row400daf (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 6 rfl
    exact .prologue (solo_of_selected invU selU noChildU) noChildU (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        by rw [show u.regValue .rsp = s.regValue .rsp from kp 4 (by decide)]; exact st.2.1,
        (kp 14 (by decide)).trans st.2.2.1, (kp 7 (by decide)).trans st.2.2.2⟩)
  · -- 0x400db6: mov $3, %edx
    rw [PrologueState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsA.row400db6 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 2 rfl
    exact .prologue (solo_of_selected invU selU noChildU) noChildU (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        by rw [show u.regValue .rsp = s.regValue .rsp from kp 4 (by decide)]; exact st.2.1,
        (kp 14 (by decide)).trans st.2.2.1, (kp 7 (by decide)).trans st.2.2.2, holds.writes⟩)
  · -- 0x400dbb: mov %r14, %rcx
    rw [PrologueState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsA.row400dbb (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 1 rfl
    exact .prologue (solo_of_selected invU selU noChildU) noChildU (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        by rw [show u.regValue .rsp = s.regValue .rsp from kp 4 (by decide)]; exact st.2.1,
        (kp 7 (by decide)).trans st.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2,
        holds.writes.trans st.2.2.1⟩)
  · -- 0x400dbe: call 0x400014
    rw [PrologueState, hpc] at st
    obtain ⟨esNil, selU, ripU, spU, _, kp, ext, stkU⟩ :=
      direct_call_with_slot (dest := 0x400014) m sel (by rw [hpc]; decide +kernel) (by rw [hpc]; decide +kernel) step
    have away : ∀ q ∈ writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add s.RIP 5⟩,
        q.1 < 0x4510a0 ∨ 0x554728 ≤ q.1 := fun q hq => by
      rw [st.2.1] at hq
      have hrng := writeBytes_mem_range (by decide) q hq
      exact .inl (Nat.lt_of_lt_of_le hrng.2 (by decide))
    exact .prologue (solo_of_selected invU selU noChildU) noChildU
      (mem.of_stores_outside m sel ext away) (file.of_applyByteStores ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨_, st.1 ▸ stkU, by simp [CallFrame.continuation, hpc],
        by rw [spU, st.2.1]; decide,
        (kp 7 (by decide)).trans st.2.2.1, (kp 2 (by decide)).trans st.2.2.2.1,
        (kp 1 (by decide)).trans st.2.2.2.2⟩)
  · -- 0x400014: push %r12
    rw [PrologueState, hpc] at st
    obtain ⟨f_rec, stk, recCont, hsp, hdi, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, holds, ext, hst⟩ := mem_row_step ReqEndRows.row400014 m sel hpc step
    have kp := kp_reg_mem holds 4 rfl
    have away : ∀ q ∈ pid1Stores s i, q.1 < 0x4510a0 ∨ 0x554728 ≤ q.1 := by
      intro q hq; rw [hst] at hq
      simp only [ReqEndRows.row400014, GateEffectSite.effect, GateEffectSite.ofModels, pushR64Effect,
        List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil] at hq
      rcases List.mem_append.mp hq with bad | good
      · cases bad
      · have hpa : pushAddr (attemptState s i.bits) = s.regValue .rsp - 8 := rfl
        rw [hpa, hsp] at good
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at good
        have hrng := writeBytes_mem_range (by decide) q good
        exact .inl (Nat.lt_of_lt_of_le hrng.2 (by decide))
    have ripU : u.RIP = 0x400016 := holds.rip
    exact .prologue (solo_of_selected invU selU noChildU) noChildU
      (mem.of_stores_outside m sel ext away) (file.of_applyByteStores ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk, recCont,
        (kp 7 (by decide)).trans hdi, (kp 2 (by decide)).trans hdx, (kp 1 (by decide)).trans hcx⟩)
  · -- 0x400016: mov %rsp, %r12
    rw [PrologueState, hpc] at st
    obtain ⟨f_rec, stk, recCont, hdi, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row400016 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 12 rfl
    exact .prologue (solo_of_selected invU selU noChildU) noChildU (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk, recCont,
        (kp 7 (by decide)).trans hdi, (kp 2 (by decide)).trans hdx, (kp 1 (by decide)).trans hcx⟩)
  · -- 0x400019: lea 0x47fe0(%rip), %rsp
    rw [PrologueState, hpc] at st
    obtain ⟨f_rec, stk, recCont, hdi, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row400019 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 4 rfl
    have spU : u.regValue .rsp = 0x448000 := by
      have hw : u.regValue .rsp =
          (0x400019 + 7) + (Img.place_f_400014.rel32 Img.Fn.f_400014.code 0).signExtend 64 := holds.writes
      exact hw.trans (by decide +kernel)
    exact .prologue (solo_of_selected invU selU noChildU) noChildU (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk, recCont,
        spU, (kp 7 (by decide)).trans hdi, (kp 2 (by decide)).trans hdx, (kp 1 (by decide)).trans hcx⟩)
  · -- 0x400020: call 0x4011a0
    rw [PrologueState, hpc] at st
    obtain ⟨f_rec, stk, recCont, hsp, hdi, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, ripU, spU, _, kp, ext, stkU⟩ :=
      direct_call_with_slot (dest := 0x4011a0) m sel (by rw [hpc]; decide +kernel) (by rw [hpc]; decide +kernel) step
    have away : ∀ q ∈ writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add s.RIP 5⟩,
        q.1 < 0x4510a0 ∨ 0x554728 ≤ q.1 := fun q hq => by
      rw [hsp] at hq
      have hrng := writeBytes_mem_range (by decide) q hq; left; exact Nat.lt_of_lt_of_le hrng.2 (by decide)
    exact .prologue (solo_of_selected invU selU noChildU) noChildU
      (mem.of_stores_outside m sel ext away) (file.of_applyByteStores ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨_, f_rec, stk ▸ stkU, by simp [CallFrame.continuation, hpc], recCont,
        by rw [spU, hsp]; decide, (kp 7 (by decide)).trans hdi, (kp 2 (by decide)).trans hdx,
        (kp 1 (by decide)).trans hcx⟩)
  · -- 0x4011a0: push rbp
    rw [PrologueState, hpc] at st
    obtain ⟨f_phase, f_rec, stk, phCont, recCont, hsp, hdi, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, ripU, spU, kp, memU, fileU, monU⟩ :=
      pushLowStep (row := ReqEndRows.row4011a0) (v := fun st' => st'.regValue .rbp) hpc (fun _ => rfl) (fun _ => rfl)
        (by rw [hsp]; decide) (by rw [hsp]; decide)
    exact .prologue (solo_of_selected invU selU noChildU) noChildU memU fileU monU (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_phase, f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phCont, recCont, by rw [spU, hsp]; decide, (kp 7 (by decide)).trans hdi,
        (kp 2 (by decide)).trans hdx, (kp 1 (by decide)).trans hcx⟩)
  · -- 0x4011a1: push r15
    rw [PrologueState, hpc] at st
    obtain ⟨f_phase, f_rec, stk, phCont, recCont, hsp, hdi, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, ripU, spU, kp, memU, fileU, monU⟩ :=
      pushLowStep (row := ReqEndRows.row4011a1) (v := fun st' => st'.regValue .r15) hpc (fun _ => rfl) (fun _ => rfl)
        (by rw [hsp]; decide) (by rw [hsp]; decide)
    exact .prologue (solo_of_selected invU selU noChildU) noChildU memU fileU monU (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_phase, f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phCont, recCont, by rw [spU, hsp]; decide, (kp 7 (by decide)).trans hdi,
        (kp 2 (by decide)).trans hdx, (kp 1 (by decide)).trans hcx⟩)
  · -- 0x4011a3: push r14
    rw [PrologueState, hpc] at st
    obtain ⟨f_phase, f_rec, stk, phCont, recCont, hsp, hdi, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, ripU, spU, kp, memU, fileU, monU⟩ :=
      pushLowStep (row := ReqEndRows.row4011a3) (v := fun st' => st'.regValue .r14) hpc (fun _ => rfl) (fun _ => rfl)
        (by rw [hsp]; decide) (by rw [hsp]; decide)
    exact .prologue (solo_of_selected invU selU noChildU) noChildU memU fileU monU (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_phase, f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phCont, recCont, by rw [spU, hsp]; decide, (kp 7 (by decide)).trans hdi,
        (kp 2 (by decide)).trans hdx, (kp 1 (by decide)).trans hcx⟩)
  · -- 0x4011a5: push r13
    rw [PrologueState, hpc] at st
    obtain ⟨f_phase, f_rec, stk, phCont, recCont, hsp, hdi, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, ripU, spU, kp, memU, fileU, monU⟩ :=
      pushLowStep (row := ReqEndRows.row4011a5) (v := fun st' => st'.regValue .r13) hpc (fun _ => rfl) (fun _ => rfl)
        (by rw [hsp]; decide) (by rw [hsp]; decide)
    exact .prologue (solo_of_selected invU selU noChildU) noChildU memU fileU monU (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_phase, f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phCont, recCont, by rw [spU, hsp]; decide, (kp 7 (by decide)).trans hdi,
        (kp 2 (by decide)).trans hdx, (kp 1 (by decide)).trans hcx⟩)
  · -- 0x4011a7: push r12
    rw [PrologueState, hpc] at st
    obtain ⟨f_phase, f_rec, stk, phCont, recCont, hsp, hdi, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, ripU, spU, kp, memU, fileU, monU⟩ :=
      pushLowStep (row := ReqEndRows.row4011a7) (v := fun st' => st'.regValue .r12) hpc (fun _ => rfl) (fun _ => rfl)
        (by rw [hsp]; decide) (by rw [hsp]; decide)
    exact .prologue (solo_of_selected invU selU noChildU) noChildU memU fileU monU (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_phase, f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phCont, recCont, by rw [spU, hsp]; decide, (kp 7 (by decide)).trans hdi,
        (kp 2 (by decide)).trans hdx, (kp 1 (by decide)).trans hcx⟩)
  · -- 0x4011a9: push rbx
    rw [PrologueState, hpc] at st
    obtain ⟨f_phase, f_rec, stk, phCont, recCont, hsp, hdi, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, ripU, spU, kp, memU, fileU, monU⟩ :=
      pushLowStep (row := ReqEndRows.row4011a9) (v := fun st' => st'.regValue .rbx) hpc (fun _ => rfl) (fun _ => rfl)
        (by rw [hsp]; decide) (by rw [hsp]; decide)
    exact .prologue (solo_of_selected invU selU noChildU) noChildU memU fileU monU (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_phase, f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phCont, recCont, by rw [spU, hsp]; decide, (kp 7 (by decide)).trans hdi,
        (kp 2 (by decide)).trans hdx, (kp 1 (by decide)).trans hcx⟩)
  · -- 0x4011aa: sub $0x5f8, %rsp
    rw [PrologueState, hpc] at st
    obtain ⟨f_phase, f_rec, stk, phCont, recCont, hsp, hdi, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row4011aa (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 4 rfl
    have spU : u.regValue .rsp = 0x4479d0 := by
      have hw : u.regValue .rsp = s.regValue .rsp - (0x5f8 : BitVec 32).signExtend 64 := holds.writes
      rw [hw, hsp]; decide
    exact .prologue (solo_of_selected invU selU noChildU) noChildU (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_phase, f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phCont, recCont, spU, (kp 7 (by decide)).trans hdi, (kp 2 (by decide)).trans hdx, (kp 1 (by decide)).trans hcx⟩)
  · -- 0x4011b1: mov %rdi, %rbx
    rw [PrologueState, hpc] at st
    obtain ⟨f_phase, f_rec, stk, phCont, recCont, hsp, hdi, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row4011b1 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 3 rfl
    exact .prologue (solo_of_selected invU selU noChildU) noChildU (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_phase, f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phCont, recCont, (kp 4 (by decide)).trans hsp, holds.writes.trans hdi,
        (kp 2 (by decide)).trans hdx, (kp 1 (by decide)).trans hcx⟩)
  · -- 0x4011b4: lea -1(%rdx), %eax
    rw [PrologueState, hpc] at st
    obtain ⟨f_phase, f_rec, stk, phCont, recCont, hsp, hbx, hdx, hcx⟩ := st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row4011b4 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 0 rfl
    have axU : u.regValue .rax = 2 := by
      have hw : u.regValue .rax = ((s.regValue .rdx + (0xff : BitVec 8).signExtend 64).setWidth 32).setWidth 64 := holds.writes
      rw [hw, hdx]; decide
    exact .prologue (solo_of_selected invU selU noChildU) noChildU (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_phase, f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phCont, recCont, (kp 4 (by decide)).trans hsp, (kp 3 (by decide)).trans hbx, axU, (kp 1 (by decide)).trans hcx⟩)
  · -- 0x4011b7: cmp $5, %eax
    rw [PrologueState, hpc] at st
    obtain ⟨f_phase, f_rec, stk, phCont, recCont, hsp, hbx, hax, hcx⟩ := st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step ReqEndRows.row4011b7 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have flg : condHolds 7 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (!((StatusFlags.ofRFLAGS u.RFLAGS).CF || (StatusFlags.ofRFLAGS u.RFLAGS).ZF)) = false
      have hcf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
          decide (((s.regValue .rax).setWidth 32).toNat < ((5 : BitVec 8).signExtend 32).toNat) := holds.flags.1
      rw [hcf, hax]; simp
    exact .prologue (solo_of_selected invU selU noChildU) noChildU (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PrologueState, ripU]; exact ⟨f_phase, f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phCont, recCont, (kp 4).trans hsp, (kp 3).trans hbx, (kp 0).trans hax, (kp 1).trans hcx, flg⟩)
  · -- 0x4011ba: ja 0x4012ad (not taken!)
    rw [PrologueState, hpc] at st
    obtain ⟨f_phase, f_rec, stk, phCont, recCont, hsp, hbx, hax, hcx, hflg⟩ := st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x4011ba) (f := .jcc32 7 0x000000ed)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [hflg] at dest; simp only [Bool.false_eq_true, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact .prologue (solo_of_selected invU selU noChildU) noChildU (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [dest]; decide)
      (by rw [PrologueState, dest]; exact ⟨f_phase, f_rec, (keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        phCont, recCont, (kp .rsp).trans hsp, (kp .rbx).trans hbx, (kp .rax).trans hax, (kp .rcx).trans hcx⟩)
  · -- 0x4011c0: jmp *0x407078(,%rax,8) -> 0x40133a!
    rw [PrologueState, hpc] at st
    obtain ⟨f_phase, f_rec, stk, phCont, recCont, hsp, hbx, hax, hcx⟩ := st
    obtain ⟨esNil, selU, ripU, ext, kp⟩ := weights_indirect_step inv sel hpc hax step
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3).trans hbx) ((kp 4).trans hsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact (kp 1).trans hcx)

/-! ### Step 2: `preCrypto` (`0x40133a..0x401398`) and entry into `LiveCrypto` -/

private theorem preCrypto_of_sameView {p s u} (v : SameProcessView s u)
    (pc : s.RIP ∈ preCryptoPCs) (st : PreCryptoState p s) : PreCryptoState p u := by
  have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
  have hflg : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
    (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
  have hgb : ∀ a, Control.gateByte u a = Control.gateByte s a := gateByte_of_sameView v
  have hba : ∀ a bs, bytesAt u a bs ↔ bytesAt s a bs := bytesAt_of_sameView_iff v
  simp only [preCryptoPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    (unfold PreCryptoState at st ⊢; rw [hrip, h1]; rw [h1] at st; simpa only [hreg, hflg, hgb, hba] using st)

private theorem crypto_call_401398_enters {h s w i u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (active : Control.selected s) (atPC : s.RIP = 0x401398)
    (step : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.RIP = 0x30001240 ∧
    u.regValue .rsp = s.regValue .rsp - 8 ∧
    (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
    u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add s.RIP 5⟩)} ∧
    callStack (h ++ [⟨s, .run i, u, es⟩]) = ⟨⟨s, .run i, u, []⟩, 5⟩ :: callStack h ∧
    CryptoCall .aesGcm ⟨s, .run i, u, []⟩ 0x40139d ∧
    ∃ (c : CertifiedInvocation .aesGcm ⟨s, .run i, u, []⟩ 0x40139d) (r : RamState) (n : Nat),
      LinuxUserProofs.Bridge.Path c.boundary n r c.final ∧ c.live r u := by
  obtain ⟨esNil, selU, ripU, spU, _, kp, ext, stkEq⟩ :=
    direct_call_with_slot (dest := 0x30001240) inv.endpoint.refined.machine active
      (by rw [atPC]; decide +kernel) (by rw [atPC]; decide +kernel) step
  subst esNil
  have notGate : ¬ Control.GateInstruction u := by
    intro gate
    obtain ⟨loc, located, _⟩ := gate.location
    rw [ripU] at located
    have no : ReleasePC.reached 0x30001240 = false := by decide +kernel
    simp [Control.locate, no, guard, bind, Option.bind, failure, Alternative.failure] at located
  have liveU : Control.LiveCrypto (h ++ [⟨s, .run i, u, []⟩]) u :=
    (invU.endpoint.refined.machine.control selU).resolve_left notGate
  obtain ⟨preC, callC, suffixC, imC, retC, histC, issuedC, cCert, edgesC, noRetC, rC, nC, pathC, liveC⟩ := liveU
  have sufEmpty : suffixC = [] := Classical.byContradiction fun nonEmpty => by
    have lastEdge : ⟨s, .run i, u, []⟩ ∈ suffixC := by
      cases hs : suffixC.reverse with
      | nil => exact (nonEmpty (List.reverse_eq_nil_iff.mp hs)).elim
      | cons last rest =>
        have eqSuf : suffixC = rest.reverse ++ [last] := by simpa using congrArg List.reverse hs
        rw [eqSuf] at histC
        have eqLast : last = ⟨s, .run i, u, []⟩ := by
          have h1 : h ++ [⟨s, .run i, u, []⟩] = (preC ++ callC :: rest.reverse) ++ [last] := by
            simpa [List.append_assoc] using histC
          exact (List.append_singleton_inj.mp h1).2.symm
        rw [eqSuf, eqLast]; simp
    have res := CryptoBridge.interval cCert.cert
      (I := fun k => (∃ r', cCert.live r' k) ∨ (k.external.current = some pid1 ∧ k.RIP = cCert.boundary.rip ∧ k.regValue .rsp = cCert.boundary.rsp))
      (fun l => .inl ⟨_, l⟩) (fun d => .inr ⟨let ⟨ref, _⟩ := d.user; ref.selected, d.pc, d.sp⟩)
      cCert.path cCert.entry edgesC
    rcases res with ⟨allAt, _⟩ | ⟨preI, postI, wI, eqI, trI, doneI, _⟩
    · have atE := allAt ⟨s, .run i, u, []⟩ lastEdge
      rcases atE.1 with ⟨rBefore, liveBefore⟩ | ⟨_, ripB, _⟩
      · obtain ⟨bytes, site, _⟩ := cCert.formBytes (cCert.cert.covered liveBefore active.1)
        have ipEq : rBefore.RIP = s.RIP := (cCert.active liveBefore active.1).1.rip
        rw [ipEq, atPC] at site
        obtain ⟨idx, bnd, eqn, _, _⟩ := site
        have hpc : (0x401398 : BitVec 64).toNat = 0x401398 := rfl
        cases imC with
        | p256 =>
          change (0x401398 : BitVec 64).toNat = 0x100000 + idx at eqn
          rw [hpc] at eqn
          have : CryptoBridge.p256Text.lengths.size < 0x300000 := by decide +kernel
          change idx < CryptoBridge.p256Text.lengths.size at bnd; omega
        | aesGcm =>
          change (0x401398 : BitVec 64).toNat = 0x30000000 + idx at eqn; rw [hpc] at eqn; omega
        | hkdf =>
          change (0x401398 : BitVec 64).toNat = 0x20000000 + idx at eqn; rw [hpc] at eqn; omega
      · have prevOrStart : s = callC.after ∨ ∃ prev ∈ suffixC, prev.after = s := by
          have go {a xs b} (tr : CryptoBridge.Edges pid1 (fun _ _ _ => True) a xs b)
              {x} (mem : x ∈ xs) : x.before = a ∨ ∃ prev ∈ xs, prev.after = x.before := by
            induction tr with
            | nil => cases mem
            | @cons k d v e' tail b' st al rest ih =>
              rcases List.mem_cons.mp mem with rfl | later
              · exact .inl rfl
              · rcases ih later with eqV | ⟨pr, hp, eqP⟩
                · exact .inr ⟨⟨k, d, v, e'⟩, List.mem_cons_self, eqV.symm⟩
                · exact .inr ⟨pr, List.mem_cons_of_mem _ hp, eqP⟩
          exact go edgesC lastEdge
        rcases prevOrStart with eqStart | ⟨prev, memPrev, eqPrev⟩
        · exact cCert.inside cCert.entry (eqStart ▸ active.1) ⟨eqStart ▸ ripB, eqStart ▸ ‹_›⟩
        · exact noRetC prev memPrev (eqPrev ▸ active.1) ⟨eqPrev ▸ ripB, eqPrev ▸ ‹_›⟩
    · have doneSel : wI.external.current = some pid1 := let ⟨ref, _⟩ := doneI.user; ref.selected
      have preNonEmpty : preI ≠ [] := by
        intro empty; subst empty; cases trI
        exact cCert.inside cCert.entry doneSel ⟨doneI.pc, doneI.sp⟩
      cases hr : preI.reverse with
      | nil => exact (preNonEmpty (List.reverse_eq_nil_iff.mp hr)).elim
      | cons lastP initP =>
        have eqPre : preI = initP.reverse ++ [lastP] := by simpa using congrArg List.reverse hr
        have memLast : lastP ∈ suffixC := by rw [eqI, eqPre]; simp
        have eqAfter : lastP.after = wI := by
          have go {a xs b} (tr : CryptoBridge.Edges pid1 (fun _ _ _ => True) a xs b)
              {init : List Edge} {last : Edge} (eq : xs = init ++ [last]) : last.after = b := by
            induction tr generalizing init with
            | nil => simp at eq
            | @cons k d v e' tail b' st al rest ih =>
              cases init with
              | nil => simp at eq; rcases eq with ⟨rfl, rfl⟩; cases rest; rfl
              | cons _ init' => simp at eq; exact ih eq.2
          exact go trI eqPre
        exact noRetC lastP memLast (eqAfter ▸ doneSel) ⟨eqAfter ▸ doneI.pc, eqAfter ▸ doneI.sp⟩
  subst sufEmpty
  have eqCall : callC = ⟨s, .run i, u, []⟩ := (List.append_singleton_inj.mp histC).2.symm
  subst eqCall
  have eqRet : retC = 0x40139d := by
    have hmem := issuedC.call
    dsimp only at hmem
    rw [atPC, ripU] at hmem
    have hrow : ∀ r ∈ ReleasePC.cryptoCalls, r.1 = 0x401398 → r.2.2 = 0x40139d := by decide +kernel
    exact hrow _ hmem rfl
  subst eqRet
  have eqIm : imC = .aesGcm := by
    obtain ⟨w', hwText, hwEntry⟩ := issuedC.image
    dsimp only at hwEntry; rw [ripU] at hwEntry
    have hw : w' = .openGcm := by
      cases w' <;> first | rfl | (exfalso; revert hwEntry; decide +kernel)
    subst hw
    have hbase := congrArg (·.base) hwText
    cases imC <;> first | rfl | (exfalso; revert hbase; decide +kernel)
  subst eqIm
  exact ⟨rfl, selU, ripU, spU, kp, ext, stkEq, issuedC, cCert, rC, nC, pathC, liveC⟩

set_option maxHeartbeats 800000 in
private theorem step_preCrypto {base h s w i u es w' p f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
    (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0)
    (mem : PreCryptoMem p s) (file : WeightsFileState p 0 s) (mon : MonUnlock p h)
    (pc : s.RIP ∈ preCryptoPCs) (st : PreCryptoState p s) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have cSzLe : p.chunk.size ≤ 0x100010 := by have := chunkSize_le p.j; rw [p.chunkSizeEq]; omega
  have cSzGe : 0x10 ≤ p.chunk.size := by rw [p.chunkSizeEq]; omega
  simp only [preCryptoPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x40133a: cmp $0x100011, %rcx
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40133a (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have flg : condHolds 3 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).CF) = false
      have hcf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
          decide ((s.regValue .rcx).toNat < ((0x100011 : BitVec 32).signExtend 64).toNat) := holds.flags.1
      rw [hcf, st, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlt : p.chunk.size < 1048593 := by omega
      simp [hlt]
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3).trans rbx) ((kp 4).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨(kp 1).trans st, flg⟩)
  · -- 0x401341: jae 0x405725 (not taken!)
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x401341) (f := .jcc32 3 0x000043de)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2] at dest; simp only [Bool.false_eq_true, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp .rbx).trans rbx) ((kp .rsp).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [dest]; decide)
      (by rw [PreCryptoState, dest]; exact (kp .rcx).trans st.1)
  · -- 0x401347: mov 0x103098(%rbx), %eax
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row401347 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 0 rfl
    have hjLoad := weights_index_memLoad m sel p.jBound mem.jAt
    have hjSmall : p.j < 2 ^ 32 := by have := p.jBound; unfold chunkCount at this; omega
    have axU : u.regValue .rax = BitVec.ofNat 64 p.j := by
      have hw : u.regValue .rax = (memLoad s.external (s.regValue .rbx + (0x103098 : BitVec 32).signExtend 64) 32).setWidth 64 := holds.writes
      have haddr : s.regValue .rbx + (0x103098 : BitVec 32).signExtend 64 = 0x5510d8 := by rw [rbx]; decide
      rw [hw, haddr, hjLoad]
      apply BitVec.toNat_inj.mp
      simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjSmall, Nat.mod_eq_of_lt (by omega)]
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨(kp 1 (by decide)).trans st, axU⟩)
  · -- 0x40134d: bswap %rax
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40134d (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 0 rfl
    have axU : u.regValue .rax = bswapSpec (BitVec.ofNat 64 p.j) := by
      have hw : u.regValue .rax = bswapSpec (s.regValue .rax) := holds.writes
      rw [hw, st.2]
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨(kp 1 (by decide)).trans st.1, axU⟩)
  · -- 0x401350: movl $0, 0x1e0(%rsp)
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, holds, ext, hst⟩ := mem_row_step WeightsRowsB.row401350 m sel hpc step
    have kp := kp_mem holds rfl
    have haddr : s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64 = 0x447bb0 := by rw [rsp]; decide
    have hwr : memLoad u.external 0x447bb0 32 = 0 := by
      have hw : memLoad u.external (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64) 32 = 0 := holds.writes
      rwa [haddr] at hw
    have away : ∀ q ∈ pid1Stores s i, q.1 < 0x4510a0 ∨ 0x554728 ≤ q.1 := by
      intro q hq; rw [hst] at hq
      simp only [WeightsRowsB.row401350, GateEffectSite.effect, GateEffectSite.ofModels, movM32Imm32Effect,
        storeEffect, AddrMode.addr, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      rw [show AddrMode.reg64 4 (attemptState s i.bits) + (Disp.d32 0x1e0).value = 0x447bb0 from haddr] at hq
      have hrng := writeBytes_mem_range (by decide) q hq; left; exact Nat.lt_of_lt_of_le hrng.2 (by decide)
    have hlo4 : ∀ k < 4, Control.gateByte u (0x447bb0 + k) = some (storedByte (0 : BitVec 32) k) :=
      fun k hk => bss_word_byte_after_stores m sel ext 0x447bb0 (0 : BitVec 32) hwr k hk
        (by change 0x408000 ≤ 0x447bb0 + k; omega) (by change 0x447bb0 + k < 0x554728; omega)
    have ripU : u.RIP = 0x40135b := holds.rip
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3).trans rbx) ((kp 4).trans rsp) (mem.of_stores_outside m sel ext away)
      (file.of_applyByteStores ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨(kp 1).trans st.1, (kp 0).trans st.2, hlo4⟩)
  · -- 0x40135b: mov %rax, 0x1e4(%rsp) -> builds `bytesAt u 0x447bb0 (nonce 0 p.j)`!
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, holds, ext, hst⟩ := mem_row_step WeightsRowsB.row40135b m sel hpc step
    have kp := kp_mem holds rfl
    have haddr : s.regValue .rsp + (0x1e4 : BitVec 32).signExtend 64 = 0x447bb4 := by rw [rsp]; decide
    have hwr : memLoad u.external 0x447bb4 64 = bswapSpec (BitVec.ofNat 64 p.j) := by
      have hw : memLoad u.external (s.regValue .rsp + (0x1e4 : BitVec 32).signExtend 64) 64 = s.regValue .rax := holds.writes
      rw [haddr, st.2.1] at hw; exact hw
    have hrange : ∀ q ∈ pid1Stores s i, 0x447bb4 ≤ q.1 ∧ q.1 < 0x447bbc := by
      intro q hq; rw [hst] at hq
      simp only [WeightsRowsB.row40135b, GateEffectSite.effect, GateEffectSite.ofModels, movM64R64Effect,
        storeEffect, storeAddrAt, AddrMode.addr, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      rw [show AddrMode.reg64 4 (attemptState s i.bits) + (Disp.d32 0x1e4).value = 0x447bb4 from haddr] at hq
      exact writeBytes_mem_range (by decide) q hq
    have away : ∀ q ∈ pid1Stores s i, q.1 < 0x4510a0 ∨ 0x554728 ≤ q.1 := fun q hq =>
      .inl (Nat.lt_of_lt_of_le (hrange q hq).2 (by decide))
    have hlo4 : ∀ k < 4, Control.gateByte u (0x447bb0 + k) = some (storedByte (0 : BitVec 32) k) := fun k hk =>
      (gateByte_applyByteStores_outside m sel ext (fun q hq => by have := hrange q hq; omega)).trans (st.2.2 k hk)
    have hhi8 : ∀ k < 8, Control.gateByte u (0x447bb4 + k) = some (storedByte (bswapSpec (BitVec.ofNat 64 p.j)) k) :=
      fun k hk => bss_word_byte_after_stores m sel ext 0x447bb4 _ hwr k hk
        (by change 0x408000 ≤ 0x447bb4 + k; omega) (by change 0x447bb4 + k < 0x554728; omega)
    have hnonce : bytesAt u 0x447bb0 (nonce 0 p.j) :=
      weights_nonce_from_words invU.endpoint.refined.machine selU p.jBound hlo4 hhi8
    have ripU : u.RIP = 0x401363 := holds.rip
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3).trans rbx) ((kp 4).trans rsp) (mem.of_stores_outside m sel ext away)
      (file.of_applyByteStores ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨(kp 1).trans st.1, hnonce⟩)
  · -- 0x401363: cmp $0x10, %rcx
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row401363 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have flg : condHolds 2 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).CF = false
      have hcf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
          decide ((s.regValue .rcx).toNat < ((0x10 : BitVec 8).signExtend 64).toNat) := holds.flags.1
      rw [hcf, st.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by change ¬ (p.chunk.size < 0x10); omega)
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3).trans rbx) ((kp 4).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨(kp 1).trans st.1, by unfold bytesAt Spec.Gate.memory; rw [ext]; exact st.2, flg⟩)
  · -- 0x401367: jb 0x4057dd (not taken!)
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x401367) (f := .jcc32 2 0x00004470)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2.2] at dest; simp only [Bool.false_eq_true, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp .rbx).trans rbx) ((kp .rsp).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [dest]; decide)
      (by rw [PreCryptoState, dest]; exact ⟨(kp .rcx).trans st.1, by unfold bytesAt Spec.Gate.memory; rw [ext]; exact st.2.1⟩)
  · -- 0x40136d: lea 0x3080(%rbx), %r14
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40136d (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 14 rfl
    have r14U : u.regValue .r14 = 0x4510c0 := by
      have hw : u.regValue .r14 = s.regValue .rbx + (0x3080 : BitVec 32).signExtend 64 := holds.writes
      rw [hw, rbx]; decide
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨(kp 1 (by decide)).trans st.1,
        by unfold bytesAt Spec.Gate.memory; rw [ext]; exact st.2, r14U⟩)
  · -- 0x401374: lea 0x3060(%rbx), %rdi
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row401374 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 7 rfl
    have diU : u.regValue .rdi = 0x4510a0 := by
      have hw : u.regValue .rdi = s.regValue .rbx + (0x3060 : BitVec 32).signExtend 64 := holds.writes
      rw [hw, rbx]; decide
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨(kp 1 (by decide)).trans st.1,
        by unfold bytesAt Spec.Gate.memory; rw [ext]; exact st.2.1, (kp 14 (by decide)).trans st.2.2, diU⟩)
  · -- 0x40137b: lea 0x1e0(%rsp), %rsi
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40137b (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 6 rfl
    have siU : u.regValue .rsi = 0x447bb0 := by
      have hw : u.regValue .rsi = s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64 := holds.writes
      rw [hw, rsp]; decide
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨(kp 1 (by decide)).trans st.1,
        by unfold bytesAt Spec.Gate.memory; rw [ext]; exact st.2.1,
        (kp 14 (by decide)).trans st.2.2.1, (kp 7 (by decide)).trans st.2.2.2, siU⟩)
  · -- 0x401383: mov %rcx, %r9
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row401383 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 9 rfl
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨by unfold bytesAt Spec.Gate.memory; rw [ext]; exact st.2.1,
        (kp 14 (by decide)).trans st.2.2.1, (kp 7 (by decide)).trans st.2.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.2, holds.writes.trans st.1⟩)
  · -- 0x401386: mov $8, %ecx
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row401386 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 1 rfl
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨by unfold bytesAt Spec.Gate.memory; rw [ext]; exact st.1,
        (kp 14 (by decide)).trans st.2.1, (kp 7 (by decide)).trans st.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.1, (kp 9 (by decide)).trans st.2.2.2.2, holds.writes⟩)
  · -- 0x40138b: mov $0x4070d0, %rdx
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40138b (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 2 rfl
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨by unfold bytesAt Spec.Gate.memory; rw [ext]; exact st.1,
        (kp 14 (by decide)).trans st.2.1, (kp 7 (by decide)).trans st.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.1, (kp 9 (by decide)).trans st.2.2.2.2.1,
        (kp 1 (by decide)).trans st.2.2.2.2.2, holds.writes⟩)
  · -- 0x401392: mov %r14, %r8
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row401392 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 8 rfl
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨by unfold bytesAt Spec.Gate.memory; rw [ext]; exact st.1,
        (kp 14 (by decide)).trans st.2.1, (kp 7 (by decide)).trans st.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.1, (kp 9 (by decide)).trans st.2.2.2.2.1,
        (kp 1 (by decide)).trans st.2.2.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.2.2,
        holds.writes.trans st.2.1⟩)
  · -- 0x401395: mov %r9, %r15
    rw [PreCryptoState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row401395 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 15 rfl
    exact .preCrypto (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont
      ((kp 3 (by decide)).trans rbx) ((kp 4 (by decide)).trans rsp) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PreCryptoState, ripU]; exact ⟨by unfold bytesAt Spec.Gate.memory; rw [ext]; exact st.1,
        (kp 14 (by decide)).trans st.2.1, (kp 7 (by decide)).trans st.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.1, (kp 9 (by decide)).trans st.2.2.2.2.1,
        (kp 1 (by decide)).trans st.2.2.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.2.2.1,
        (kp 8 (by decide)).trans st.2.2.2.2.2.2.2, holds.writes.trans st.2.2.2.2.1⟩)
  · -- 0x401398: call 0x30001240 -> enters `crypto`!
    rw [PreCryptoState, hpc] at st
    obtain ⟨hnonce, hr14, hrdi, hrsi, hr9, hrcx, hrdx, hr8, hr15⟩ := st
    obtain ⟨esNil, selU, ripU, spU, kp, ext, stkU, callInfo, cCert, rC, nC, pathC, liveC⟩ :=
      crypto_call_401398_enters inv invU sel hpc step
    subst esNil
    have away : ∀ q ∈ writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add s.RIP 5⟩,
        q.1 < 0x4510a0 ∨ 0x554728 ≤ q.1 := fun q hq => by
      rw [rsp] at hq
      have hrng := writeBytes_mem_range (by decide) q hq; left; exact Nat.lt_of_lt_of_le hrng.2 (by decide)
    have memU := mem.of_stores_outside m sel ext away
    have callArgs : WeightsCaller s p.kw p.j p.chunk :=
      ⟨p.kwSize, mem.kwAt, hnonce, mem.chunkAt, p.chunkSizeEq,
       by change (s.regValue .rdi).toNat = 0x4510a0; rw [hrdi]; rfl,
       by change (s.regValue .rsi).toNat = Control.phaseSP + 0x1e0; rw [hrsi]; decide,
       by change (s.regValue .rdx).toNat = 0x4070d0; rw [hrdx]; rfl,
       by change (s.regValue .rcx).toNat = 8; rw [hrcx]; rfl,
       by change (s.regValue .r8).toNat = 0x4510c0; rw [hr8]; rfl,
       by change (s.regValue .r9).toNat = p.chunk.size; rw [hr9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
    exact .crypto (solo_of_selected invU selU noChildU) noChildU _ f_phase f_rec (stk ▸ stkU)
      phCont recCont h [] ⟨s, .run i, u, []⟩ rfl callInfo hpc ripU selU.1
      ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans hr14) ((kp 15 (by decide)).trans hr15)
      ((kp 8 (by decide)).trans hr8) ((kp 9 (by decide)).trans hr9)
      rsp (by rw [spU, rsp]; decide) callArgs (by simp)
      cCert rC nC pathC liveC memU.jAt memU.fdMem (file.of_applyByteStores ext)
      (mon.snoc_silent rfl rfl (by rw [ext]))

/-! ### Step 3: `crypto` (`LiveCrypto` advance and return via `certified_open_return`) -/

private theorem openGcm_outside_j_fd {p : WeightsParams} {callE : Edge}
    (callAfterRIP : callE.after.RIP = 0x30001240)
    (callR8 : callE.after.regValue .r8 = 0x4510c0)
    (callR9 : callE.after.regValue .r9 = BitVec.ofNat 64 p.chunk.size)
    (callRspBefore : callE.before.regValue .rsp = 0x4479d0)
    (callRspAfter : callE.after.regValue .rsp = 0x4479c8)
    {a : Nat} (lo : 0x5510d8 ≤ a) (hi : a < 0x5510e0) :
    ¬ Wrapper.openGcm.writeFootprint (CryptoImage.aesGcm.output callE.after)
        (callE.after.regValue .rsp).toNat (callE.before.regValue .rsp).toNat a := by
  have cSzLe : p.chunk.size ≤ 0x100010 := by have := chunkSize_le p.j; rw [p.chunkSizeEq]; omega
  have hcLt : p.chunk.size < 2 ^ 64 := by omega
  have hout : CryptoImage.aesGcm.output callE.after = (0x4510c0, p.chunk.size) := by
    simp only [CryptoImage.output, callR8, callR9, callAfterRIP]
    have hne : (0x30001240 : BitVec 64).toNat ≠ 0x30001380 := by decide
    simp [hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt]
  rw [hout, callRspAfter, callRspBefore]
  have hsp1 : (0x4479c8 : BitVec 64).toNat = 0x4479c8 := rfl
  have hsp2 : (0x4479d0 : BitVec 64).toNat = 0x4479d0 := rfl
  rw [hsp1, hsp2]
  simp only [Wrapper.writeFootprint, Wrapper.mayWrite, inRange, Wrapper.arena, Wrapper.stackBudget]
  rintro (⟨_, h1⟩ | ⟨_, h2⟩ | ⟨h3, _⟩) <;> omega

private theorem crypto_footprint_preserves {p : WeightsParams} {callE : Edge} {c : CertifiedInvocation .aesGcm callE 0x40139d}
    {r s i u}
    (callAfterRIP : callE.after.RIP = 0x30001240)
    (callR8 : callE.after.regValue .r8 = 0x4510c0)
    (callR9 : callE.after.regValue .r9 = BitVec.ofNat 64 p.chunk.size)
    (callRspBefore : callE.before.regValue .rsp = 0x4479d0)
    (callRspAfter : callE.after.regValue .rsp = 0x4479c8)
    (live : c.live r s) (ord : Ordinary pid1 s i u) (solo : Solo pid1 s)
    (jAt : bytesAt s 0x5510d8 (littleBytes 4 p.j))
    (fdMem : memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 p.fd)
    (file : WeightsFileState p 0 s) :
    bytesAt u 0x5510d8 (littleBytes 4 p.j) ∧
    memLoad u.external 0x5510dc 32 = BitVec.ofNat 32 p.fd ∧
    WeightsFileState p 0 u ∧
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  have frame := c.ownFrame live ord
  have hw : c.wrapper = .openGcm := c.measured .openGcm (by rw [callAfterRIP]; decide)
  rw [hw] at frame
  obtain ⟨ref, _⟩ := (c.active live solo.current).2
  have hjSz : (littleBytes 4 p.j).size = 4 := littleBytes_4_size p.j
  have jU : bytesAt u 0x5510d8 (littleBytes 4 p.j) := by
    have hmem := frame.memory ref 0x5510d8 4 (by decide) (fun k hk =>
      openGcm_outside_j_fd callAfterRIP callR8 callR9 callRspBefore callRspAfter (by omega) (by omega))
    unfold bytesAt at jAt ⊢; rw [hjSz] at jAt ⊢; exact hmem.trans jAt
  have fdU : memLoad u.external 0x5510dc 32 = BitVec.ofNat 32 p.fd := by
    have hsame : memLoad u.external 0x5510dc 32 = memLoad s.external 0x5510dc 32 := by
      apply memLoad_eq_of_memByte (by decide)
      intro k hk
      change k < 4 at hk
      have ha : ((0x5510dc : BitVec 64) + BitVec.ofNat 64 k).toNat = 0x5510dc + k := by
        have hb : (0x5510dc : BitVec 64).toNat = 0x5510dc := rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hbt := frame.bytes (0x5510dc + BitVec.ofNat 64 k) (by
        rw [ha]; exact openGcm_outside_j_fd callAfterRIP callR8 callR9 callRspBefore callRspAfter (by omega) (by omega))
      have hmb : memByte u.external (0x5510dc + BitVec.ofNat 64 k) = memByte s.external (0x5510dc + BitVec.ofNat 64 k) := by
        rw [memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega),
            memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega)]
        exact hbt
      rw [hmb, storedByte_memLoad s.external 0x5510dc k hk]
    exact hsame.trans fdMem
  exact ⟨jU, fdU, file.of_tables_applyWrites frame.tables frame.exactMem, nsm_of_tables frame.tables⟩

private theorem crypto_site_not_reached {im : CryptoImage} {pc : Nat} {bytes : List UInt8}
    (site : im.text.Site pc bytes) : ReleasePC.reached pc = false := by
  cases h : ReleasePC.reached pc with
  | false => rfl
  | true =>
    exfalso
    have bnds := reached_bounds h
    obtain ⟨i, bound, eqn, _, _⟩ := site
    cases im with
    | p256 =>
      change pc = 0x100000 + i at eqn
      change i < CryptoBridge.p256Text.lengths.size at bound
      have : CryptoBridge.p256Text.lengths.size < 0x300000 := by decide +kernel
      omega
    | aesGcm =>
      change pc = 0x30000000 + i at eqn
      omega
    | hkdf =>
      change pc = 0x20000000 + i at eqn
      omega

expose_eqn ProvableZdr.Gate.Contracts.CallSetup.CallStack ProvableZdr.Gate.Proof.CallSetup.returnsToCaller as weights_returnsToCaller_eq

/-- Invoke the wrapper contract using only its setup at this archived CALL. -/
private theorem weights_result_of_history (wrapper : CryptoBridge.Wrapper) {h pre : List Edge}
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

/-- `certified_open_return` from the decrypt setup on the CALL's own prefixes. -/
private theorem open_return_on {h pre between post : List Edge} {e : Edge} {t w ret}
    (auth : Crypto.AtCallOn h Crypto.openOp) (cut : h = pre ++ e :: between)
    (inv : Invariant installed (pre ++ e :: post) t w) (call : CryptoCall .aesGcm e ret)
    (site : e.before.RIP.toNat ∈ Crypto.openOp.sites)
    (inside : ∀ edge ∈ post, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = ret ∧
      reg edge.before .rsp = reg e.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = ret ∧ reg t .rsp = reg e.before .rsp) :
    ∃ a : Crypto.GcmInput, Crypto.openOp.observed e.after a ∧
      OpenReturn t (reg e.after .r8) ⟨a.key.toArray⟩ ⟨a.nonce.toArray⟩ a.aad a.data := by
  obtain ⟨old,archived⟩ := inv.prefix pre.length e (by simp)
  have before : Invariant installed pre e.before old := by simpa using archived
  have rows : ∀ r ∈ ReleasePC.cryptoCalls, r.1 ∈ Crypto.openOp.sites → r.2.1 = 0x30001240 := by decide +kernel
  have entry := rows _ call.call site
  obtain ⟨a,seen⟩ := (auth.1 cut before.reached before site call entry).2.1
  exact ⟨a,seen,openReturn (weights_result_of_history .openGcm auth cut inv site call entry
    inside returned Crypto.aesGcmCertificate a seen)⟩

set_option maxHeartbeats 600000 in
private theorem step_crypto {h : List Edge} (auth : Crypto.AtCallOn h Crypto.openOp)
    {base s i u es w' p f_crypto f_phase f_rec preHist postHist callE}
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (solo : Solo pid1 s) (sel : Control.selected s)
    (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_crypto :: f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
    (histEq : h = preHist ++ callE :: postHist)
    (callInfo : CryptoCall .aesGcm callE 0x40139d)
    (callPC : callE.before.RIP = 0x401398) (callAfterRIP : callE.after.RIP = 0x30001240)
    (callAfterSel : callE.after.external.current = some pid1)
    (callRbx : callE.after.regValue .rbx = 0x44e040) (callR14 : callE.after.regValue .r14 = 0x4510c0)
    (callR15 : callE.after.regValue .r15 = BitVec.ofNat 64 p.chunk.size)
    (callR8 : callE.after.regValue .r8 = 0x4510c0)
    (callR9 : callE.after.regValue .r9 = BitVec.ofNat 64 p.chunk.size)
    (callRspBefore : callE.before.regValue .rsp = 0x4479d0) (callRspAfter : callE.after.regValue .rsp = 0x4479c8)
    (callArgs : WeightsCaller callE.before p.kw p.j p.chunk)
    (inside : ∀ edge ∈ postHist, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = 0x40139d ∧
      reg edge.before .rsp = reg callE.before .rsp))
    (cCert : CertifiedInvocation .aesGcm callE 0x40139d)
    (rC : RamState) (nC : Nat)
    (pathC : LinuxUserProofs.Bridge.Path cCert.boundary nC rC cCert.final)
    (liveC : cCert.live rC s)
    (jAt : bytesAt s 0x5510d8 (littleBytes 4 p.j))
    (fdMem : memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 p.fd)
    (file : WeightsFileState p 0 s) (mon : MonUnlock p h) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  let e : Edge := ⟨s, .run i, u, es⟩
  have form := cCert.cert.covered liveC solo.current
  have sNotReached : ReleasePC.reached s.RIP.toNat = false := by
    obtain ⟨_, site, _⟩ := cCert.formBytes form
    exact crypto_site_not_reached ((cCert.active liveC solo.current).1.rip ▸ site)
  have sNotStop : (s.RIP.toNat == 0x400083) = false := by
    cases hst : (s.RIP.toNat == 0x400083)
    · rfl
    · have eq : s.RIP.toNat = 0x400083 := beq_iff_eq.mp hst
      rw [eq] at sNotReached
      exact nomatch ((by decide +kernel : ReleasePC.reached 0x400083 = true).symm.trans sNotReached)
  have sNotCall : gateCallLength s.RIP.toNat = none := by
    simp [gateCallLength, sNotReached, guard, failure, Alternative.failure]
  have notAtRetS : ¬ (ParentUser s ∧ s.RIP.toNat = 0x40139d ∧ reg s .rsp = reg callE.before .rsp) := by
    rintro ⟨_, hrip, hrsp⟩
    apply cCert.inside liveC solo.current
    exact ⟨BitVec.toNat_inj.mp (hrip.trans cCert.returnPC.symm),
      (BitVec.toNat_inj.mp hrsp).trans cCert.returnSP.symm⟩
  have insideU : ∀ edge ∈ postHist ++ [e], ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = 0x40139d ∧
      reg edge.before .rsp = reg callE.before .rsp) := by
    intro edge hm
    rcases List.mem_append.mp hm with old | last
    · exact inside edge old
    · exact List.mem_singleton.mp last ▸ notAtRetS
  have histU : h ++ [e] = preHist ++ callE :: (postHist ++ [e]) := by simp [histEq, List.append_assoc]
  cases pathC with
  | next first rest =>
    obtain ⟨v, ord, nextLive⟩ := cCert.cert.advance liveC solo.current form first i
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
    have ⟨jU, fdU, fileU, nsmU⟩ :=
      crypto_footprint_preserves callAfterRIP callR8 callR9 callRspBefore callRspAfter liveC ord solo jAt fdMem file
    have soloU := solo.of_tables (cCert.ownFrame liveC ord).tables
    have uNotReached : ReleasePC.reached u.RIP.toNat = false := by
      obtain ⟨_, site, _⟩ := cCert.formBytes (cCert.cert.covered nextLive soloU.current)
      exact crypto_site_not_reached ((cCert.active nextLive soloU.current).1.rip ▸ site)
    have keep : stackChange e = .keep := by
      classical
      unfold stackChange; dsimp only [e]
      rw [if_pos ⟨sel, ord⟩, sNotStop, if_neg Bool.false_ne_true, sNotCall]; dsimp only
      rw [weights_returnsToCaller_eq, sNotReached, if_neg Bool.false_ne_true, uNotReached]; rfl
    exact .crypto soloU noChildU f_crypto f_phase f_rec (by rw [callStack_snoc, keep]; exact stk)
      phCont recCont preHist (postHist ++ [e]) callE histU callInfo callPC callAfterRIP callAfterSel
      callRbx callR14 callR15 callR8 callR9 callRspBefore callRspAfter callArgs insideU
      cCert _ _ rest nextLive jU fdU fileU (mon.snoc_silent rfl rfl nsmU)
  | last lastStep =>
    obtain ⟨v, ord, done⟩ := cCert.cert.finish liveC solo.current form lastStep i
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
    have ⟨jU, fdU, fileU, nsmU⟩ :=
      crypto_footprint_preserves callAfterRIP callR8 callR9 callRspBefore callRspAfter liveC ord solo jAt fdMem file
    have soloU := solo.of_tables (cCert.ownFrame liveC ord).tables
    have selU := selected_of_solo soloU
    have ripU : u.RIP = 0x40139d :=
      BitVec.toNat_inj.mp ((congrArg BitVec.toNat done.pc).trans cCert.returnPC)
    have rspU : u.regValue .rsp = 0x4479d0 := (done.sp.trans cCert.returnSP).trans callRspBefore
    have uReached : ReleasePC.reached u.RIP.toNat = true := by rw [ripU]; decide +kernel
    have pop : stackChange e = .pop := by
      classical
      unfold stackChange; dsimp only [e]
      rw [if_pos ⟨sel, ord⟩, sNotStop, if_neg Bool.false_ne_true, sNotCall]; dsimp only
      rw [weights_returnsToCaller_eq, sNotReached, if_neg Bool.false_ne_true, uReached]; rfl
    have stkU : callStack (h ++ [e]) = f_phase :: f_rec :: base := by
      rw [callStack_snoc, pop]; simp [adjustStack, stk]
    have regKeep : ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
        u.regValue g = callE.after.regValue g := fun g hg => by
      have h1 : cCert.final.GPR = u.GPR := done.regs
      have h2 : cCert.ram.GPR = callE.after.GPR := (cCert.active cCert.entry callAfterSel).1.regs
      have h3 : cCert.final.regValue g = cCert.ram.regValue g := cCert.calleeSaved g hg
      simp only [X86.State.regValue, h1, h2] at h3; exact h3
    have invSplit : Invariant installed (preHist ++ callE :: (postHist ++ [e])) u w' := histU ▸ invU
    obtain ⟨oldW, archPre⟩ := invSplit.prefix preHist.length callE (by simp)
    have invPre : Invariant installed preHist callE.before oldW := by simpa using archPre
    have returnedU : ParentUser u ∧ u.RIP.toNat = 0x40139d ∧ reg u .rsp = reg callE.before .rsp :=
      ⟨selU, by rw [ripU]; rfl, congrArg BitVec.toNat (done.sp.trans cCert.returnSP)⟩
    obtain ⟨a, seen, openRet⟩ := open_return_on auth histEq invSplit callInfo (by rw [callPC]; decide) insideU returnedU
    obtain ⟨hk, hn, haad, hdata, hr8⟩ := weights_observed invPre.endpoint.refined.machine callInfo callPC callArgs seen
    have openRet' : OpenReturn u 0x4510c0 p.kw (nonce 0 p.j) "zdr-w/v1".toUTF8 p.chunk := by
      simpa only [hr8, hk, hn, haad, hdata] using openRet
    cases hgcm : Hpke.gcmOpen p.kw (nonce 0 p.j) "zdr-w/v1".toUTF8 p.chunk with
    | none =>
      have failU : (u.regValue .rax).setWidth 32 ≠ 0 := by
        unfold OpenReturn at openRet'; rw [hgcm] at openRet'; exact openRet'
      exact .postCryptoFail soloU noChildU f_phase f_rec stkU phCont recCont (.inl ripU)
        (fun _ => failU) (fun h => by rw [ripU] at h; cases h)
    | some plain =>
      obtain ⟨okU, plainAt⟩ : success u ∧ bytesAt u 0x4510c0 plain := by
        unfold OpenReturn at openRet'; rw [hgcm] at openRet'; exact openRet'
      have plainSize : plain.size = chunkSize p.j := by
        have := gcm_open_size hgcm; rw [p.chunkSizeEq] at this; omega
      exact .postCryptoOk plain soloU noChildU f_phase f_rec stkU phCont recCont hgcm plainSize
        ((regKeep .rbx (by decide)).trans callRbx) ((regKeep .r14 (by decide)).trans callR14) rspU
        ⟨plainAt, jU, fdU⟩ fileU (mon.snoc_silent rfl rfl nsmU) (by rw [ripU]; decide)
        (by rw [PostCryptoOkState, ripU]; exact ⟨(regKeep .r15 (by decide)).trans callR15, okU⟩)

/-! ### Step 4: `postCryptoFail`, `postCryptoOk`, and `header` -/

private theorem postCryptoOk_of_sameView {p s u} (v : SameProcessView s u)
    (pc : s.RIP ∈ postCryptoOkPCs) (st : PostCryptoOkState p s) : PostCryptoOkState p u := by
  have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
  have hflg : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
    (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
  simp only [postCryptoOkPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    (unfold PostCryptoOkState at st ⊢; rw [hrip, h1]; rw [h1] at st; simpa only [hreg, hflg] using st)

private theorem step_postCryptoFail {p base h s w i u es w' f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
    (pc : s.RIP = 0x40139d ∨ s.RIP = 0x4013a0 ∨ s.RIP = 0x4013a2)
    (raxNz : s.RIP = 0x40139d ∨ s.RIP = 0x4013a0 → (s.regValue .rax).setWidth 32 ≠ 0)
    (zfFalse : s.RIP = 0x4013a2 → condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  rcases pc with hpc | hpc | hpc
  · -- 0x40139d: mov %r15, %rcx
    obtain ⟨_, selU, _, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40139d (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 1 rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0 (by decide)
    exact .postCryptoFail (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont (.inr (.inl ripU))
      (fun _ => hax.symm ▸ raxNz (.inl hpc)) (fun h => by rw [ripU] at h; cases h)
  · -- 0x4013a0: test %eax, %eax
    obtain ⟨_, selU, _, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4013a0 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have hzf : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          (((s.regValue .rax).setWidth 32 &&& (s.regValue .rax).setWidth 32) == 0) := holds.flags.2.2.2.1
      rw [zf, BitVec.and_self, beq_eq_false_iff_ne]; exact raxNz (.inr hpc)
    exact .postCryptoFail (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont (.inr (.inr ripU))
      (fun h => by rcases h with h | h <;> rw [ripU] at h <;> cases h) (fun _ => hzf)
  · -- 0x4013a2: je 0x403111 -> not taken -> 0x4013a8 (`phaseDone`)!
    obtain ⟨_, selU, _, _, dest⟩ := weights_jcc_exact (pc := 0x4013a2) (f := .jcc32 4 0x00001d69)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [zfFalse hpc] at dest; simp only [Bool.false_eq_true, ↓reduceIte] at dest
    exact .phaseDone (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont (by rw [dest]; decide)

set_option maxHeartbeats 600000 in
private theorem step_postCryptoOk {base h s w i u es w' p plain f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
    (gcmOk : Hpke.gcmOpen p.kw (nonce 0 p.j) "zdr-w/v1".toUTF8 p.chunk = some plain)
    (plainSize : plain.size = chunkSize p.j)
    (rbx : s.regValue .rbx = 0x44e040) (r14 : s.regValue .r14 = 0x4510c0) (rsp : s.regValue .rsp = 0x4479d0)
    (mem : PostCryptoMem p plain s) (file : WeightsFileState p 0 s) (mon : MonUnlock p h)
    (pc : s.RIP ∈ postCryptoOkPCs) (st : PostCryptoOkState p s) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have cSzLe := chunkSize_le p.j
  have cSzPos := chunkSize_pos p.j
  simp only [postCryptoOkPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x40139d: mov %r15, %rcx
    rw [PostCryptoOkState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40139d (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 1 rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0 (by decide)
    exact .postCryptoOk plain (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont gcmOk plainSize
      ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans r14) ((kp 4 (by decide)).trans rsp)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PostCryptoOkState, ripU]; exact ⟨(kp 15 (by decide)).trans st.1, holds.writes.trans st.1, hax.symm ▸ st.2⟩)
  · -- 0x4013a0: test %eax, %eax
    rw [PostCryptoOkState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4013a0 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have hzf : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = true := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          (((s.regValue .rax).setWidth 32 &&& (s.regValue .rax).setWidth 32) == 0) := holds.flags.2.2.2.1
      rw [zf, st.2.2]; decide
    exact .postCryptoOk plain (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont gcmOk plainSize
      ((kp 3).trans rbx) ((kp 14).trans r14) ((kp 4).trans rsp)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PostCryptoOkState, ripU]; exact ⟨(kp 15).trans st.1, (kp 1).trans st.2.1, hzf⟩)
  · -- 0x4013a2: je 0x403111 (taken!)
    rw [PostCryptoOkState, hpc] at st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x4013a2) (f := .jcc32 4 0x00001d69)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2.2] at dest; simp only [↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact .postCryptoOk plain (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont gcmOk plainSize
      ((kp .rbx).trans rbx) ((kp .r14).trans r14) ((kp .rsp).trans rsp)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [dest]; decide)
      (by rw [PostCryptoOkState, dest]; exact ⟨(kp .r15).trans st.1, (kp .rcx).trans st.2.1⟩)
  · -- 0x403111: add $-16, %r15
    rw [PostCryptoOkState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row403111 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 15 rfl
    have r15U : u.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j) := by
      have hw : u.regValue .r15 = s.regValue .r15 + (0xf0 : BitVec 8).signExtend 64 := holds.writes
      rw [hw, st.1, p.chunkSizeEq]
      apply BitVec.toNat_inj.mp
      have hff : ((0xf0 : BitVec 8).signExtend 64).toNat = 2 ^ 64 - 16 := by decide
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hff,
        Nat.mod_eq_of_lt (by omega : chunkSize p.j + 16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : chunkSize p.j < 2 ^ 64)]
      rw [show chunkSize p.j + 16 + (2 ^ 64 - 16) = chunkSize p.j + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact .postCryptoOk plain (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont gcmOk plainSize
      ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans r14) ((kp 4 (by decide)).trans rsp)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PostCryptoOkState, ripU]; exact ⟨r15U, (kp 1 (by decide)).trans st.2⟩)
  · -- 0x403115: mov 0x103098(%rbx), %eax
    rw [PostCryptoOkState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row403115 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 0 rfl
    have hjLoad := weights_index_memLoad m sel p.jBound mem.jAt
    have hjSmall : p.j < 2 ^ 32 := by have := p.jBound; unfold chunkCount at this; omega
    have axU : u.regValue .rax = BitVec.ofNat 64 p.j := by
      have hw : u.regValue .rax = (memLoad s.external (s.regValue .rbx + (0x103098 : BitVec 32).signExtend 64) 32).setWidth 64 := holds.writes
      have haddr : s.regValue .rbx + (0x103098 : BitVec 32).signExtend 64 = 0x5510d8 := by rw [rbx]; decide
      rw [hw, haddr, hjLoad]
      apply BitVec.toNat_inj.mp
      simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjSmall, Nat.mod_eq_of_lt (by omega)]
    exact .postCryptoOk plain (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont gcmOk plainSize
      ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans r14) ((kp 4 (by decide)).trans rsp)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PostCryptoOkState, ripU]; exact ⟨(kp 15 (by decide)).trans st.1, (kp 1 (by decide)).trans st.2, axU⟩)
  · -- 0x40311b: test %eax, %eax
    rw [PostCryptoOkState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40311b (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have hjSmall : p.j < 2 ^ 32 := by have := p.jBound; unfold chunkCount at this; omega
    have hzf : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = decide (p.j = 0) := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = decide (p.j = 0)
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          (((s.regValue .rax).setWidth 32 &&& (s.regValue .rax).setWidth 32) == 0) := holds.flags.2.2.2.1
      rw [zf, st.2.2]
      by_cases hj0 : p.j = 0
      · rw [hj0]; decide
      · simp only [hj0, decide_false, BitVec.and_self, beq_eq_false_iff_ne]
        intro h0
        have := congrArg BitVec.toNat h0
        simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p.j < 2 ^ 64),
          Nat.mod_eq_of_lt hjSmall] at this
        exact hj0 this
    exact .postCryptoOk plain (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont gcmOk plainSize
      ((kp 3).trans rbx) ((kp 14).trans r14) ((kp 4).trans rsp)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PostCryptoOkState, ripU]; exact ⟨(kp 15).trans st.1, (kp 1).trans st.2.1, hzf⟩)
  · -- 0x40311d: je 0x40312d -> `j = 0` enters `header`, `j ≠ 0` continues to `0x40311f`!
    rw [PostCryptoOkState, hpc] at st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x40311d) (f := .jcc8 4 0x0e)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2.2] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_phase :: f_rec :: base :=
      (keep_stk (by rw [hpc]; decide +kernel)).trans stk
    by_cases hj0 : p.j = 0
    · simp only [hj0, decide_true, ↓reduceIte] at dest
      have hr15 : u.regValue .r15 = 0x100000 := by
        rw [kp .r15, st.1, hj0]; decide
      have hrcx : u.regValue .rcx = 0x100010 := by
        rw [kp .rcx, st.2.1, p.chunkSizeEq, hj0]; decide
      exact .header plain (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
        hj0 gcmOk plainSize (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext]))
        (.setup stkU ((kp .rsp).trans rsp) ((kp .rbx).trans rbx) ((kp .r14).trans r14) hr15 hrcx
          (by rw [dest]; decide)
          (fun h => by rw [dest] at h; exact ((by decide : (0x40312d : BitVec 64) ∉ _) h).elim)
          (fun h => by rw [dest] at h; exact ((by decide : (0x40312d : BitVec 64) ∉ _) h).elim)
          (fun h => by rw [dest] at h; exact ((by decide : (0x40312d : BitVec 64) ∉ _) h).elim)
          (fun h => by rw [dest] at h; exact ((by decide : (0x40312d : BitVec 64) ≠ 0x40313f) h).elim))
    · simp only [hj0, decide_false, Bool.false_eq_true, ↓reduceIte] at dest
      exact .postCryptoOk plain (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
        stkU phCont recCont gcmOk plainSize
        ((kp .rbx).trans rbx) ((kp .r14).trans r14) ((kp .rsp).trans rsp)
        (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [dest]; decide)
        (by rw [PostCryptoOkState, dest]; exact ⟨hj0, (kp .r15).trans st.1⟩)
  · -- 0x40311f: test %r15, %r15 (`r15 = chunkSize p.j > 0`)
    rw [PostCryptoOkState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40311f (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have hnz : condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) = true := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = true
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          ((s.regValue .r15 &&& s.regValue .r15) == 0) := holds.flags.2.2.2.1
      rw [zf, st.2, BitVec.and_self]
      have hne : BitVec.ofNat 64 (chunkSize p.j) ≠ 0 := by
        intro h0; have := congrArg BitVec.toNat h0
        have h0n : (0 : BitVec 64).toNat = 0 := rfl
        rw [BitVec.toNat_ofNat, h0n, Nat.mod_eq_of_lt (by omega)] at this; omega
      rw [beq_eq_false_iff_ne.mpr hne]; rfl
    exact .postCryptoOk plain (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont gcmOk plainSize
      ((kp 3).trans rbx) ((kp 14).trans r14) ((kp 4).trans rsp)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [PostCryptoOkState, ripU]; exact ⟨st.1, (kp 15).trans st.2, hnz⟩)
  · -- 0x403122: jne 0x4031cb (taken!) -> unlocks `mon` and enters `writeLoop`!
    rw [PostCryptoOkState, hpc] at st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x403122) (f := .jcc32 5 0x000000a3)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2.2] at dest; simp only [↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    have hopen := openChunk_of_gcmOpen p.jBound p.chunkSizeEq gcmOk (.inl st.1)
    have ⟨hph, hact, hfb⟩ := (mon.snoc_silent (s := s) (d := .run i) (u := u) (es := es) rfl esNil (by rw [ext])) plain hopen
    exact .writeLoop plain 0 (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize cSzPos ((kp .rbx).trans rbx) (by rw [kp .r14, r14]; decide)
      (by rw [kp .r15, st.2.1]; simp) (mem.of_ext_eq ext) (file.of_ext_eq ext) ⟨hph, hact, hfb⟩
      (by rw [dest]; decide)
      (by rw [WriteLoopState, dest]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans stk,
        (kp .rsp).trans rsp, rfl⟩)

private theorem step_header {base h s w i u es w' p plain f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
    (jZero : p.j = 0) (gcmOk : Hpke.gcmOpen p.kw (nonce 0 p.j) "zdr-w/v1".toUTF8 p.chunk = some plain)
    (plainSize : plain.size = chunkSize p.j)
    (mem : PostCryptoMem p plain s) (file : WeightsFileState p 0 s) (mon : MonUnlock p h)
    (hs : HeaderState base f_phase f_rec h s) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  obtain ⟨esNil, selU, ⟨xs, hbound, ext⟩, out⟩ := hs.step m sel step
  have away : ∀ q ∈ xs, q.1 < 0x4510a0 ∨ 0x554728 ≤ q.1 := fun q hq =>
    .inl (Nat.lt_of_lt_of_le (hbound q hq).2 (by decide))
  have memU := mem.of_stores_outside m sel ext plainSize away
  have fileU := file.of_applyByteStores ext
  have monU := mon.snoc_silent (s := s) (d := .run i) (u := u) (es := es) rfl esNil (by rw [ext])
  have soloU := solo_of_selected invU selU noChildU
  cases out with
  | stay hsU =>
    exact .header plain soloU noChildU f_phase f_rec phCont recCont jZero gcmOk plainSize memU fileU monU hsU
  | mismatched stkU ripU =>
    exact .phaseDone soloU noChildU f_phase f_rec stkU phCont recCont (by rw [ripU]; decide)
  | matched stkU ripU rbxU r14U r15U rspU hdrMatch =>
    have hhdr := plain_header_match_of_gateBytes invU.endpoint.refined.machine selU memU.plainAt
      (jZero ▸ plainSize) hdrMatch
    have hopen := openChunk_of_gcmOpen p.jBound p.chunkSizeEq gcmOk (.inr hhdr)
    have ⟨hph, hact, hfb⟩ := monU plain hopen
    have hr15 : u.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - 0) := by
      rw [r15U, jZero]; decide
    exact .writeLoop plain 0 soloU noChildU f_phase f_rec phCont recCont
      plainSize (chunkSize_pos p.j) rbxU (by rw [r14U]; decide) hr15 memU fileU ⟨hph, hact, hfb⟩
      (by rw [ripU]; decide) (by rw [WriteLoopState, ripU]; exact ⟨stkU, rspU, rfl⟩)

/-! ### Step 5: `writeLoop`, `writePending`, `writePostErr`, `writePostOk` -/

private theorem writeLoop_of_sameView {p fb base f_phase f_rec h h' s u} (v : SameProcessView s u)
    (stkEq : callStack h' = callStack h) (pc : s.RIP ∈ writeLoopPCs)
    (st : WriteLoopState p fb base f_phase f_rec h s) : WriteLoopState p fb base f_phase f_rec h' u := by
  have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
    (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
  have hmem := memLoad_of_sameView v 0x4479c8 64
  simp only [writeLoopPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    (unfold WriteLoopState at st ⊢; rw [hrip, h1]; rw [h1] at st; simpa only [stkEq, hreg, hmem] using st)

set_option maxHeartbeats 800000 in
private theorem step_writeLoop {base h s w i u es w' p plain fb f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChild : outstandingChild h = none)
    (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
    (plainSize : plain.size = chunkSize p.j) (fbLt : fb < chunkSize p.j)
    (rbx : s.regValue .rbx = 0x44e040)
    (r14 : s.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 fb)
    (r15 : s.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - fb))
    (mem : PostCryptoMem p plain s) (file : WeightsFileState p fb s) (mon : WeightsMonActive p plain fb h)
    (pc : s.RIP ∈ writeLoopPCs) (st : WriteLoopState p fb base f_phase f_rec h s) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have wrapperZeroStep (row : GateEffectSite) (d : BitVec 5)
      (noMem : ∀ st', (row.effect st').writes.flatMap writeBytes = [])
      (hw : ∀ st', (row.effect st').writes = [⟨(Operand.reg d : Operand 64), (0 : BitVec 64)⟩])
      (hr : ∀ st', (row.effect st').rip = row.pc + BitVec.ofNat 64 row.bytes.length)
      (dNe : d ≠ 3 ∧ d ≠ 4 ∧ d ≠ 6 ∧ d ≠ 7 ∧ d ≠ 2 ∧ d ≠ 12 ∧ d ≠ 14 ∧ d ≠ 15)
      (atPC : s.RIP = row.pc)
      (stPre : (∃ f_wr, callStack h = f_wr :: f_phase :: f_rec :: base) ∧
        s.regValue .rsp = 0x4479c8 ∧ memLoad s.external 0x4479c8 64 = 0x4031ee ∧
        s.regValue .r12 = BitVec.ofNat 64 p.fd ∧ s.regValue .rdi = BitVec.ofNat 64 p.fd ∧
        s.regValue .rsi = 0x4510c0 + BitVec.ofNat 64 fb ∧
        s.regValue .rdx = BitVec.ofNat 64 (chunkSize p.j - fb))
      (keeps : gateKeepsFrames row.pc.toNat = true)
      (inPCs : row.pc + BitVec.ofNat 64 row.bytes.length ∈ writeLoopPCs)
      (nextSt : WriteLoopState p fb base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u) :
      SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step row noMem hr m sel atPC step
    have kp := kp_reg holds d (hw _)
    exact .writeLoop plain fb (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt ((kp 3 dNe.1.symm).trans rbx) ((kp 14 dNe.2.2.2.2.2.2.1.symm).trans r14)
      ((kp 15 dNe.2.2.2.2.2.2.2.symm).trans r15) (mem.of_ext_eq ext) (file.of_ext_eq ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (ripU ▸ inPCs) nextSt
  simp only [writeLoopPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x4031cb: movslq 0x10309c(%rbx), %r12
    rw [WriteLoopState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4031cb (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 12 rfl
    have r12U : u.regValue .r12 = BitVec.ofNat 64 p.fd := by
      have hw : u.regValue .r12 = (memLoad s.external (s.regValue .rbx + (0x10309c : BitVec 32).signExtend 64) 32).signExtend 64 := holds.writes
      have haddr : s.regValue .rbx + (0x10309c : BitVec 32).signExtend 64 = 0x5510dc := by rw [rbx]; decide
      rw [hw, haddr, mem.fdMem]
      exact signExtend_32_64_of_le p.fdBound
    exact .writeLoop plain fb (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [WriteLoopState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4 (by decide)).trans st.2.1, r12U⟩)
  · -- 0x4031d2: nop
    rw [WriteLoopState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4031d2 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    exact .writeLoop plain fb (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt ((kp 3).trans rbx) ((kp 14).trans r14) ((kp 15).trans r15)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [WriteLoopState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4).trans st.2.1, (kp 12).trans st.2.2⟩)
  · -- 0x4031e0: mov %r12, %rdi
    rw [WriteLoopState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4031e0 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 7 rfl
    exact .writeLoop plain fb (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [WriteLoopState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4 (by decide)).trans st.2.1, (kp 12 (by decide)).trans st.2.2, holds.writes.trans st.2.2⟩)
  · -- 0x4031e3: mov %r14, %rsi
    rw [WriteLoopState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4031e3 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 6 rfl
    exact .writeLoop plain fb (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [WriteLoopState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4 (by decide)).trans st.2.1, (kp 12 (by decide)).trans st.2.2.1,
        (kp 7 (by decide)).trans st.2.2.2, holds.writes.trans r14⟩)
  · -- 0x4031e6: mov %r15, %rdx
    rw [WriteLoopState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4031e6 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 2 rfl
    exact .writeLoop plain fb (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [WriteLoopState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4 (by decide)).trans st.2.1, (kp 12 (by decide)).trans st.2.2.1,
        (kp 7 (by decide)).trans st.2.2.2.1, (kp 6 (by decide)).trans st.2.2.2.2, holds.writes.trans r15⟩)
  · -- 0x4031e9: call 0x400160
    rw [WriteLoopState, hpc] at st
    obtain ⟨stk, hsp, hr12, hrdi, hrsi, hrdx⟩ := st
    obtain ⟨esNil, selU, ripU, spU, slotU, kp, ext, stkU⟩ :=
      direct_call_with_slot (dest := 0x400160) m sel (by rw [hpc]; decide +kernel) (by rw [hpc]; decide +kernel) step
    have away : ∀ q ∈ writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add s.RIP 5⟩,
        q.1 < 0x4510a0 ∨ 0x554728 ≤ q.1 := fun q hq => by
      rw [hsp] at hq
      have hrng := writeBytes_mem_range (by decide) q hq; left; exact Nat.lt_of_lt_of_le hrng.2 (by decide)
    exact .writeLoop plain fb (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      (mem.of_stores_outside m sel ext plainSize away) (file.of_applyByteStores ext)
      (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [WriteLoopState, ripU]; exact ⟨⟨_, stk ▸ stkU⟩, by rw [spU, hsp]; decide,
        by rw [hsp, hpc] at slotU; exact slotU, (kp 12 (by decide)).trans hr12,
        (kp 7 (by decide)).trans hrdi, (kp 6 (by decide)).trans hrsi, (kp 2 (by decide)).trans hrdx⟩)
  · -- 0x400160: xor %r10d, %r10d
    rw [WriteLoopState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsA.row400160 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 10 rfl
    exact .writeLoop plain fb (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [WriteLoopState, ripU]; obtain ⟨f_wr, hstk⟩ := st.1
          exact ⟨⟨f_wr, (keep_stk (by rw [hpc]; decide +kernel)).trans hstk⟩,
            (kp 4 (by decide)).trans st.2.1, by rw [ext]; exact st.2.2.1,
            (kp 12 (by decide)).trans st.2.2.2.1, (kp 7 (by decide)).trans st.2.2.2.2.1,
            (kp 6 (by decide)).trans st.2.2.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.2.2⟩)
  · -- 0x400163: xor %r8d, %r8d
    rw [WriteLoopState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsA.row400163 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 8 rfl
    exact .writeLoop plain fb (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [WriteLoopState, ripU]; obtain ⟨f_wr, hstk⟩ := st.1
          exact ⟨⟨f_wr, (keep_stk (by rw [hpc]; decide +kernel)).trans hstk⟩,
            (kp 4 (by decide)).trans st.2.1, by rw [ext]; exact st.2.2.1,
            (kp 12 (by decide)).trans st.2.2.2.1, (kp 7 (by decide)).trans st.2.2.2.2.1,
            (kp 6 (by decide)).trans st.2.2.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.2.2⟩)
  · -- 0x400166: xor %r9d, %r9d
    rw [WriteLoopState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsA.row400166 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 9 rfl
    exact .writeLoop plain fb (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [WriteLoopState, ripU]; obtain ⟨f_wr, hstk⟩ := st.1
          exact ⟨⟨f_wr, (keep_stk (by rw [hpc]; decide +kernel)).trans hstk⟩,
            (kp 4 (by decide)).trans st.2.1, by rw [ext]; exact st.2.2.1,
            (kp 12 (by decide)).trans st.2.2.2.1, (kp 7 (by decide)).trans st.2.2.2.2.1,
            (kp 6 (by decide)).trans st.2.2.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.2.2⟩)
  · -- 0x400169: mov $1, %eax
    rw [WriteLoopState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsA.row400169 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 0 rfl
    exact .writeLoop plain fb (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt ((kp 3 (by decide)).trans rbx) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (mon.snoc_silent rfl esNil (by rw [ext])) (by rw [ripU]; decide)
      (by rw [WriteLoopState, ripU]; obtain ⟨f_wr, hstk⟩ := st.1
          exact ⟨⟨f_wr, (keep_stk (by rw [hpc]; decide +kernel)).trans hstk⟩,
            (kp 4 (by decide)).trans st.2.1, by rw [ext]; exact st.2.2.1,
            (kp 12 (by decide)).trans st.2.2.2.1, (kp 7 (by decide)).trans st.2.2.2.2.1,
            (kp 6 (by decide)).trans st.2.2.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.2.2, holds.writes⟩)
  · -- 0x40016e: syscall -> enters `writePending`!
    rw [WriteLoopState, hpc] at st
    obtain ⟨⟨f_wr, hstk⟩, hsp, hslot, hr12, hrdi, hrsi, hrdx, hrax⟩ := st
    obtain ⟨task, entry, esNil, uExt, uCur, uFound, uPhase, uSetup, uReady, hIssue, hNr, hArgs, hRegs, hGB⟩ :=
      weights_syscall_issue (issuePC := 0x40016e) (.inl rfl) m sel hpc step
    have hSlotBytes : ∀ k < 8, Control.gateByte u (0x4479c8 + k) = some (storedByte (0x4031ee : BitVec 64) k) :=
      fun k hk => (hGB _).trans (weights_bss_word_byte m sel 0x4479c8 0x4031ee hslot k hk
        (by change 0x408000 ≤ 0x4479c8 + k; omega) (by change 0x4479c8 + k < 0x554728; omega))
    have hFdBytes : ∀ k < 4, Control.gateByte u (0x5510dc + k) = some (storedByte (BitVec.ofNat 32 p.fd) k) :=
      fun k hk => (hGB _).trans (weights_bss_word_byte m sel 0x5510dc (BitVec.ofNat 32 p.fd) mem.fdMem k hk
        (by change 0x408000 ≤ 0x5510dc + k; omega) (by change 0x5510dc + k < 0x554728; omega))
    have ⟨hfdPres, hbaPres⟩ := weights_syscall_issue_preserves_file (issuePC := 0x40016e) (.inl rfl) m sel hpc step
    have uPlainAt : bytesAt u 0x4510c0 plain := hbaPres _ _ mem.plainAt
    have uJAt : bytesAt u 0x5510d8 (littleBytes 4 p.j) := hbaPres _ _ mem.jAt
    have uFile : WeightsFileState p fb u := file.of_setTask uExt (hfdPres p.fd)
    exact .writePending plain fb noChildU f_wr f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans hstk) phCont recCont plainSize fbLt
      task entry uCur uFound uPhase uSetup uReady (noChildU ▸ invU.endpoint.refined.lifetime.domain)
      hIssue (by unfold Engine.syscallNumber; rw [hRegs .rax (by decide) (by decide), hrax]; decide)
      ((hRegs .rdi (by decide) (by decide)).trans hrdi)
      ((hRegs .rsi (by decide) (by decide)).trans hrsi)
      ((hRegs .rdx (by decide) (by decide)).trans hrdx)
      ((hRegs .rbx (by decide) (by decide)).trans rbx)
      ((hRegs .r12 (by decide) (by decide)).trans hr12)
      ((hRegs .r14 (by decide) (by decide)).trans r14)
      ((hRegs .r15 (by decide) (by decide)).trans r15)
      ((hRegs .rsp (by decide) (by decide)).trans hsp)
      hSlotBytes hFdBytes uPlainAt uJAt uFile (mon.snoc_silent rfl esNil (by rw [uExt]; rfl))

private theorem writePostErr_of_sameView {base f_phase f_rec h h' s u} (v : SameProcessView s u)
    (stkEq : callStack h' = callStack h) (pc : s.RIP ∈ writePostErrPCs)
    (st : WritePostErrState base f_phase f_rec h s) : WritePostErrState base f_phase f_rec h' u := by
  have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
  have hflg : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
    (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
  have hmem := memLoad_of_sameView v 0x4479c8 64
  simp only [writePostErrPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h1 | h1 | h1 | h1 | h1 <;>
    (unfold WritePostErrState at st ⊢; rw [hrip, h1]; rw [h1] at st; simpa only [stkEq, hreg, hflg, hmem] using st)

private theorem step_writePostErr {p base h s w i u es w' f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
    (pc : s.RIP ∈ writePostErrPCs) (st : WritePostErrState base f_phase f_rec h s) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  simp only [writePostErrPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc
  · -- 0x400170: ret -> 0x4031ee
    rw [WritePostErrState, hpc] at st
    obtain ⟨⟨f_wr, hstk⟩, hsp, hslot, hneg, hne4⟩ := st
    obtain ⟨_, selU, ripU, _, _, kp, stkU⟩ := weights_ret_regs (retPC := 0x400170) (by decide) m sel hpc step
    have ripEq : u.RIP = 0x4031ee := ripU.trans (by rw [hsp]; exact hslot)
    have hax : u.regValue .rax = s.regValue .rax := kp 0 (by decide)
    exact .writePostErr (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      (by rw [ripEq]; decide)
      (by rw [WritePostErrState, ripEq]; exact ⟨by rw [stkU, hstk]; rfl, hax.symm ▸ hneg, hax.symm ▸ hne4⟩)
  · -- 0x4031ee: cmp $-4, %rax
    rw [WritePostErrState, hpc] at st
    obtain ⟨_, selU, _, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4031ee (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have hzf : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          (s.regValue .rax - (0xfc : BitVec 8).signExtend 64 == 0) := holds.flags.2.2.2.1
      rw [zf, show (0xfc : BitVec 8).signExtend 64 = (-4 : BitVec 64) by decide]
      simp only [beq_eq_false_iff_ne]
      intro h0
      exact st.2.2 (by have := congrArg (· + (-4 : BitVec 64)) h0; simpa [BitVec.sub_add_cancel] using this)
    exact .writePostErr (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      (by rw [ripU]; decide)
      (by rw [WritePostErrState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        by rw [show u.regValue .rax = s.regValue .rax from kp 0]; exact st.2.1, hzf⟩)
  · -- 0x4031f2: je 0x4031e0 (not taken!)
    rw [WritePostErrState, hpc] at st
    obtain ⟨_, selU, regsEq, _, dest⟩ := weights_jcc_exact (pc := 0x4031f2) (f := .jcc8 4 0xec)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2.2] at dest; simp only [Bool.false_eq_true, ↓reduceIte] at dest
    have hax : u.regValue .rax = s.regValue .rax := by simp [X86.State.regValue, regsEq]
    exact .writePostErr (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      (by rw [dest]; decide)
      (by rw [WritePostErrState, dest]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1, hax.symm ▸ st.2.1⟩)
  · -- 0x4031f4: test %rax, %rax (`rax.toInt < 0` -> `SF = true, OF = false` -> `condHolds 14 = true`)
    rw [WritePostErrState, hpc] at st
    obtain ⟨_, selU, _, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4031f4 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have hle : condHolds 14 (StatusFlags.ofRFLAGS u.RFLAGS) = true := by
      change ((StatusFlags.ofRFLAGS u.RFLAGS).ZF ||
        ((StatusFlags.ofRFLAGS u.RFLAGS).SF != (StatusFlags.ofRFLAGS u.RFLAGS).OF)) = true
      have hsf : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb := holds.flags.2.2.2.2.1
      have hof : (StatusFlags.ofRFLAGS u.RFLAGS).OF = false := holds.flags.2.2.2.2.2
      have hmsb : (s.regValue .rax).msb = true := BitVec.msb_eq_toInt.trans (decide_eq_true st.2)
      rw [hsf, hof, BitVec.and_self, hmsb]; simp
    exact .writePostErr (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      (by rw [ripU]; decide)
      (by rw [WritePostErrState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1, hle⟩)
  · -- 0x4031f7: jle 0x4057dd (taken!) -> `phaseDone`!
    rw [WritePostErrState, hpc] at st
    obtain ⟨_, selU, _, _, dest⟩ := weights_jcc_exact (pc := 0x4031f7) (f := .jcc32 14 0x000025e0)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2] at dest; simp only [↓reduceIte] at dest
    exact .phaseDone (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans st.1) phCont recCont (by rw [dest]; decide)

private theorem writePostOk_of_sameView {p fb n base f_phase f_rec h h' s u} (v : SameProcessView s u)
    (stkEq : callStack h' = callStack h) (pc : s.RIP ∈ writePostOkPCs)
    (st : WritePostOkState p fb n base f_phase f_rec h s) : WritePostOkState p fb n base f_phase f_rec h' u := by
  have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
  have hflg : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
    (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
  have hmem := memLoad_of_sameView v 0x4479c8 64
  simp only [writePostOkPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    (unfold WritePostOkState at st ⊢; rw [hrip, h1]; rw [h1] at st; simpa only [stkEq, hreg, hflg, hmem] using st)

set_option maxHeartbeats 800000 in
private theorem step_writePostOk {base h s w i u es w' p plain fb n f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
    (plainSize : plain.size = chunkSize p.j) (fbLt : fb < chunkSize p.j)
    (nPos : 0 < n) (nLe : n ≤ chunkSize p.j - fb)
    (rbx : s.regValue .rbx = 0x44e040) (r12 : s.regValue .r12 = BitVec.ofNat 64 p.fd)
    (mem : PostCryptoMem p plain s) (file : WeightsFileState p (fb + n) s)
    (monPost : if fb + n = chunkSize p.j ∧ p.j + 1 < chunkCount
      then (monAt installed h).session.phase = .weights p.kw p.keys (p.j + 1)
      else WeightsMonActive p plain (fb + n) h)
    (pc : s.RIP ∈ writePostOkPCs) (st : WritePostOkState p fb n base f_phase f_rec h s) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have cSzLe := chunkSize_le p.j
  have monStep {esNil : es = []} {nsmEq : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests} :
      if fb + n = chunkSize p.j ∧ p.j + 1 < chunkCount
      then (monAt installed (h ++ [⟨s, .run i, u, es⟩])).session.phase = .weights p.kw p.keys (p.j + 1)
      else WeightsMonActive p plain (fb + n) (h ++ [⟨s, .run i, u, es⟩]) := by
    by_cases hcond : fb + n = chunkSize p.j ∧ p.j + 1 < chunkCount
    · rw [if_pos hcond] at monPost ⊢
      rw [(monAt_snoc_silent (h := h) (e := ⟨s, .run i, u, es⟩) rfl (by rw [esNil]; rfl)
        (nsm_silent_of_eq nsmEq)).1]
      exact monPost
    · simp only [hcond, ↓reduceIte] at monPost ⊢
      exact monPost.snoc_silent rfl esNil nsmEq
  simp only [writePostOkPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x400170: ret -> 0x4031ee
    rw [WritePostOkState, hpc] at st
    obtain ⟨⟨f_wr, hstk⟩, hsp, hslot, hax, hr14, hr15⟩ := st
    obtain ⟨esNil, selU, ripU, spU, ext, kp, stkU⟩ := weights_ret_regs (retPC := 0x400170) (by decide) m sel hpc step
    have ripEq : u.RIP = 0x4031ee := ripU.trans (by rw [hsp]; exact hslot)
    exact .writePostOk plain fb n (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt nPos nLe ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (monStep (esNil := esNil) (nsmEq := by rw [ext]))
      (by rw [ripEq]; decide)
      (by rw [WritePostOkState, ripEq]; exact ⟨by rw [stkU, hstk]; rfl, by rw [spU, hsp]; decide,
        (kp 0 (by decide)).trans hax, (kp 14 (by decide)).trans hr14, (kp 15 (by decide)).trans hr15⟩)
  · -- 0x4031ee: cmp $-4, %rax
    rw [WritePostOkState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4031ee (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have hzf : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          (s.regValue .rax - (0xfc : BitVec 8).signExtend 64 == 0) := holds.flags.2.2.2.1
      rw [zf, st.2.2.1, show (0xfc : BitVec 8).signExtend 64 = (-4 : BitVec 64) by decide]
      simp only [beq_eq_false_iff_ne]
      intro h0
      have heq : BitVec.ofNat 64 n = (-4 : BitVec 64) := by
        have := congrArg (· + (-4 : BitVec 64)) h0; simpa [BitVec.sub_add_cancel] using this
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
      have : (-4 : BitVec 64).toNat = 2 ^ 64 - 4 := by decide
      omega
    exact .writePostOk plain fb n (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt nPos nLe ((kp 3).trans rbx) ((kp 12).trans r12)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (monStep (esNil := esNil) (nsmEq := by rw [ext]))
      (by rw [ripU]; decide)
      (by rw [WritePostOkState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4).trans st.2.1, (kp 0).trans st.2.2.1, (kp 14).trans st.2.2.2.1, (kp 15).trans st.2.2.2.2, hzf⟩)
  · -- 0x4031f2: je 0x4031e0 (not taken!)
    rw [WritePostOkState, hpc] at st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x4031f2) (f := .jcc8 4 0xec)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2.2.2.2.2] at dest; simp only [Bool.false_eq_true, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact .writePostOk plain fb n (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt nPos nLe ((kp .rbx).trans rbx) ((kp .r12).trans r12)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (monStep (esNil := esNil) (nsmEq := by rw [ext]))
      (by rw [dest]; decide)
      (by rw [WritePostOkState, dest]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp .rsp).trans st.2.1, (kp .rax).trans st.2.2.1, (kp .r14).trans st.2.2.2.1, (kp .r15).trans st.2.2.2.2.1⟩)
  · -- 0x4031f4: test %rax, %rax (`0 < n ≤ 1048576` -> `ZF = false, SF = false, OF = false`)
    rw [WritePostOkState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4031f4 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have hle : condHolds 14 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change ((StatusFlags.ofRFLAGS u.RFLAGS).ZF ||
        ((StatusFlags.ofRFLAGS u.RFLAGS).SF != (StatusFlags.ofRFLAGS u.RFLAGS).OF)) = false
      have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rax &&& s.regValue .rax) == 0) := holds.flags.2.2.2.1
      have hsf : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb := holds.flags.2.2.2.2.1
      have hof : (StatusFlags.ofRFLAGS u.RFLAGS).OF = false := holds.flags.2.2.2.2.2
      rw [hzf, hsf, hof, st.2.2.1, BitVec.and_self]
      have hne0 : (BitVec.ofNat 64 n == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h0
        have := congrArg BitVec.toNat h0
        have h0n : (0 : BitVec 64).toNat = 0 := rfl
        rw [BitVec.toNat_ofNat, h0n, Nat.mod_eq_of_lt (by omega)] at this; omega
      have hmsb : (BitVec.ofNat 64 n).msb = false := by
        rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact decide_eq_false (by omega)
      rw [hne0, hmsb]; rfl
    exact .writePostOk plain fb n (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt nPos nLe ((kp 3).trans rbx) ((kp 12).trans r12)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (monStep (esNil := esNil) (nsmEq := by rw [ext]))
      (by rw [ripU]; decide)
      (by rw [WritePostOkState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4).trans st.2.1, (kp 0).trans st.2.2.1, (kp 14).trans st.2.2.2.1, (kp 15).trans st.2.2.2.2, hle⟩)
  · -- 0x4031f7: jle 0x4057dd (not taken!)
    rw [WritePostOkState, hpc] at st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x4031f7) (f := .jcc32 14 0x000025e0)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2.2.2.2.2] at dest; simp only [Bool.false_eq_true, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact .writePostOk plain fb n (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt nPos nLe ((kp .rbx).trans rbx) ((kp .r12).trans r12)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (monStep (esNil := esNil) (nsmEq := by rw [ext]))
      (by rw [dest]; decide)
      (by rw [WritePostOkState, dest]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp .rsp).trans st.2.1, (kp .rax).trans st.2.2.1, (kp .r14).trans st.2.2.2.1, (kp .r15).trans st.2.2.2.2.1⟩)
  · -- 0x4031fd: cmp %rax, %r15 (`n ≤ chunkSize p.j - fb` -> `CF = false`)
    rw [WritePostOkState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4031fd (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have hcf : condHolds 2 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).CF = false
      have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .r15).toNat < (s.regValue .rax).toNat) := holds.flags.1
      rw [cf, st.2.2.2.2, st.2.2.1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    exact .writePostOk plain fb n (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt nPos nLe ((kp 3).trans rbx) ((kp 12).trans r12)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (monStep (esNil := esNil) (nsmEq := by rw [ext]))
      (by rw [ripU]; decide)
      (by rw [WritePostOkState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4).trans st.2.1, (kp 0).trans st.2.2.1, (kp 14).trans st.2.2.2.1, (kp 15).trans st.2.2.2.2, hcf⟩)
  · -- 0x403200: jb 0x4057dd (not taken!)
    rw [WritePostOkState, hpc] at st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x403200) (f := .jcc32 2 0x000025d7)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2.2.2.2.2] at dest; simp only [Bool.false_eq_true, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact .writePostOk plain fb n (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt nPos nLe ((kp .rbx).trans rbx) ((kp .r12).trans r12)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (monStep (esNil := esNil) (nsmEq := by rw [ext]))
      (by rw [dest]; decide)
      (by rw [WritePostOkState, dest]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp .rsp).trans st.2.1, (kp .rax).trans st.2.2.1, (kp .r14).trans st.2.2.2.1, (kp .r15).trans st.2.2.2.2.1⟩)
  · -- 0x403206: add %rax, %r14
    rw [WritePostOkState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row403206 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 14 rfl
    have r14U : u.regValue .r14 = 0x4510c0 + BitVec.ofNat 64 (fb + n) := by
      have hw : u.regValue .r14 = s.regValue .r14 + s.regValue .rax := holds.writes
      rw [hw, st.2.2.2.1, st.2.2.1, BitVec.add_assoc, BitVec.ofNat_add]
    exact .writePostOk plain fb n (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt nPos nLe ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (monStep (esNil := esNil) (nsmEq := by rw [ext]))
      (by rw [ripU]; decide)
      (by rw [WritePostOkState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4 (by decide)).trans st.2.1, (kp 0 (by decide)).trans st.2.2.1, r14U, (kp 15 (by decide)).trans st.2.2.2.2⟩)
  · -- 0x403209: sub %rax, %r15
    rw [WritePostOkState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row403209 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 15 rfl
    have hdiff : BitVec.ofNat 64 (chunkSize p.j - fb) - BitVec.ofNat 64 n =
        BitVec.ofNat 64 (chunkSize p.j - (fb + n)) := by
      apply BitVec.toNat_inj.mp
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : chunkSize p.j - fb < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : chunkSize p.j - (fb + n) < 2 ^ 64)]
      rw [show 2 ^ 64 - n + (chunkSize p.j - fb) = (chunkSize p.j - (fb + n)) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have r15U : u.regValue .r15 = BitVec.ofNat 64 (chunkSize p.j - (fb + n)) := by
      have hw : u.regValue .r15 = s.regValue .r15 - s.regValue .rax := holds.writes
      rw [hw, st.2.2.2.2, st.2.2.1, hdiff]
    have hnz : condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) = decide (fb + n < chunkSize p.j) := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = decide (fb + n < chunkSize p.j)
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .r15 - s.regValue .rax == 0) := holds.flags.2.2.2.1
      rw [zf, st.2.2.2.2, st.2.2.1, hdiff]
      by_cases hlt : fb + n < chunkSize p.j
      · simp only [hlt, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne]
        intro h0; have := congrArg BitVec.toNat h0
        have h0n : (0 : BitVec 64).toNat = 0 := rfl
        rw [BitVec.toNat_ofNat, h0n, Nat.mod_eq_of_lt (by omega)] at this; omega
      · have heq : chunkSize p.j - (fb + n) = 0 := by omega
        simp [hlt, heq]
    exact .writePostOk plain fb n (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      plainSize fbLt nPos nLe ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      (mem.of_ext_eq ext) (file.of_ext_eq ext) (monStep (esNil := esNil) (nsmEq := by rw [ext]))
      (by rw [ripU]; decide)
      (by rw [WritePostOkState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4 (by decide)).trans st.2.1, (kp 14 (by decide)).trans st.2.2.2.1, r15U, hnz⟩)
  · -- 0x40320c: jne 0x4031e0 -> if `fb + n < chunkSize p.j` loop back to `writeLoop`, else enter `afterWrite`!
    rw [WritePostOkState, hpc] at st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x40320c) (f := .jcc8 5 0xd2)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2.2.2.2] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_phase :: f_rec :: base :=
      (keep_stk (by rw [hpc]; decide +kernel)).trans st.1
    by_cases hlt : fb + n < chunkSize p.j
    · simp only [hlt, decide_true, ↓reduceIte] at dest
      have hnotEnd : ¬ (fb + n = chunkSize p.j ∧ p.j + 1 < chunkCount) := fun h => by omega
      have monActive : WeightsMonActive p plain (fb + n) h := by simpa only [ite_eq_right hnotEnd] using monPost
      exact .writeLoop plain (fb + n) (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
        plainSize hlt ((kp .rbx).trans rbx) ((kp .r14).trans st.2.2.1) ((kp .r15).trans st.2.2.2.1)
        (mem.of_ext_eq ext) (file.of_ext_eq ext) (monActive.snoc_silent rfl esNil (by rw [ext]))
        (by rw [dest]; decide)
        (by rw [WriteLoopState, dest]; exact ⟨stkU, (kp .rsp).trans st.2.1, (kp .r12).trans r12⟩)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at dest
      have hfull : fb + n = chunkSize p.j := by omega
      by_cases hjlt : p.j + 1 < chunkCount
      · rw [if_pos ⟨hfull, hjlt⟩] at monPost
        have monU : (monAt installed (h ++ [⟨s, .run i, u, es⟩])).session.phase = .weights p.kw p.keys (p.j + 1) := by
          rw [(monAt_snoc_silent (h := h) (e := ⟨s, .run i, u, es⟩) rfl (by rw [esNil]; rfl)
            (nsm_silent_of_eq (by rw [ext]))).1]
          exact monPost
        exact .afterWriteNotLast p.j (solo_of_selected invU selU noChildU) noChildU f_phase f_rec stkU
          phCont recCont hjlt ((kp .rbx).trans rbx) (by rw [dest]; decide)
          (by rw [AfterWriteNotLastState, dest]; exact (mem.of_ext_eq ext).jAt) rfl monU
      · have hlast : p.j + 1 = chunkCount := by have := p.jBound; omega
        have hnotEnd : ¬ (fb + n = chunkSize p.j ∧ p.j + 1 < chunkCount) := fun h => hjlt h.2
        have monActive : WeightsMonActive p plain (fb + n) h := by simpa only [ite_eq_right hnotEnd] using monPost
        have monU := monActive.snoc_silent (s := s) (d := .run i) (u := u) (es := es) rfl esNil (by rw [ext])
        exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
          hlast ((kp .rbx).trans rbx) (hfull ▸ file.of_ext_eq ext) monU.phase (monU.fileBytes.trans hfull)
          (by rw [dest]; decide)
          (by rw [AfterWriteLastState, dest]; exact ⟨stkU, (kp .rsp).trans st.2.1,
            (mem.of_ext_eq ext).jAt, (mem.of_ext_eq ext).fdMem⟩)

/-! ### Step 6: `afterWriteNotLast`, `afterWriteLast`, `closePost` -/

private theorem afterWriteNotLast_of_sameView {j s u} (v : SameProcessView s u)
    (pc : s.RIP ∈ afterWriteNotLastPCs) (st : AfterWriteNotLastState j s) : AfterWriteNotLastState j u := by
  have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
  have hflg : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
    (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
  have hba := bytesAt_of_sameView_iff v
  simp only [afterWriteNotLastPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h1 | h1 | h1 | h1 | h1 <;>
    (unfold AfterWriteNotLastState at st ⊢; rw [hrip, h1]; rw [h1] at st; simpa only [hreg, hflg, hba] using st)

/-- Copy of `Receive.littleBytes4_eq` (`ReadFrameSyscall`, not imported here). -/
private theorem littleBytes4_eq' (n : Nat) :
    littleBytes 4 n = ⟨#[UInt8.ofNat (n % 256), UInt8.ofNat (n / 256 % 256),
      UInt8.ofNat (n / 65536 % 256), UInt8.ofNat (n / 16777216 % 256)]⟩ := by
  unfold littleBytes octets Hpke.be Standards.SECG.ECC.Encoding.natToOctets
  have hr : Array.range 4 = #[0, 1, 2, 3] := by decide
  rw [hr]
  simp [ByteArray.toList, ByteArray.toList.loop, Array.map, ByteArray.size, ByteArray.get!]

/-- Copy of `Receive.bytesAt_of_gateBytes` (`LoadSym`, not imported here). -/
private theorem bytesAt_of_gateBytes' {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {addr : Nat} {bs : ByteArray}
    (hall : ∀ i : Fin bs.size, Control.gateByte s (addr + i.val) = some (bs.data[i.val]'i.isLt)) :
    bytesAt s addr bs := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  exact bytesAt_of_observed_bytes ht hsp (fun i => by
    have hlt : i.val < bs.size := by
      rw [show bs.size = bs.data.toList.length from Array.length_toList.symm]; exact i.isLt
    have hget : bs.data.toList[i] = bs.data[i.val]'hlt := Array.getElem_toList hlt
    rw [hget]
    exact hall ⟨i.val, hlt⟩)

/-- The index word from its four stored bytes. -/
private theorem index_bytes_of_stored {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) {n : Nat} (small : n < 2 ^ 32)
    (stored : ∀ k < 4, Control.gateByte s (0x5510d8 + k) = some (storedByte (BitVec.ofNat 32 n) k)) :
    bytesAt s 0x5510d8 (littleBytes 4 n) := by
  rw [littleBytes4_eq']
  apply bytesAt_of_gateBytes' m active
  intro ⟨k, hk⟩
  change k < 4 at hk
  show Control.gateByte s (0x5510d8 + k) = _
  rw [stored k hk]
  congr 1
  apply UInt8.toNat_inj.mp
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [storedByte, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small]

private theorem step_afterWriteNotLast {p base h s w i u es w' j f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
    (jLt : j + 1 < chunkCount) (rbx : s.regValue .rbx = 0x44e040)
    (pc : s.RIP ∈ afterWriteNotLastPCs) (st : AfterWriteNotLastState j s)
    (jEq : j = p.j) (mon : (monAt installed h).session.phase = .weights p.kw p.keys (j + 1)) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have monStep {esNil : es = []} {nsmEq : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests} :
      (monAt installed (h ++ [⟨s, .run i, u, es⟩])).session.phase = .weights p.kw p.keys (j + 1) := by
    rw [(monAt_snoc_silent (h := h) (e := ⟨s, .run i, u, es⟩) rfl (by rw [esNil]; rfl)
      (nsm_silent_of_eq nsmEq)).1]
    exact mon
  have hjSmall : j + 1 < 2 ^ 32 := by unfold chunkCount at jLt; omega
  simp only [afterWriteNotLastPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc
  · -- 0x40320e: mov 0x103098(%rbx), %eax
    rw [AfterWriteNotLastState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40320e (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 0 rfl
    have hjLoad := weights_index_memLoad m sel (by omega) st
    have axU : u.regValue .rax = BitVec.ofNat 64 j := by
      have hw : u.regValue .rax = (memLoad s.external (s.regValue .rbx + (0x103098 : BitVec 32).signExtend 64) 32).setWidth 64 := holds.writes
      have haddr : s.regValue .rbx + (0x103098 : BitVec 32).signExtend 64 = 0x5510d8 := by rw [rbx]; decide
      rw [hw, haddr, hjLoad]
      apply BitVec.toNat_inj.mp
      simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 32), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    exact .afterWriteNotLast j (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont jLt
      ((kp 3 (by decide)).trans rbx) (by rw [ripU]; decide) (by rw [AfterWriteNotLastState, ripU]; exact axU)
      jEq (monStep (esNil := esNil) (nsmEq := by rw [ext]))
  · -- 0x403214: inc %eax
    rw [AfterWriteNotLastState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row403214 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 0 rfl
    have axU : u.regValue .rax = BitVec.ofNat 64 (j + 1) := by
      have hw : u.regValue .rax = ((s.regValue .rax).setWidth 32 + 1).setWidth 64 := holds.writes
      rw [hw, st]
      apply BitVec.toNat_inj.mp
      rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : (1 : BitVec 32).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact .afterWriteNotLast j (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont jLt
      ((kp 3 (by decide)).trans rbx) (by rw [ripU]; decide) (by rw [AfterWriteNotLastState, ripU]; exact axU)
      jEq (monStep (esNil := esNil) (nsmEq := by rw [ext]))
  · -- 0x403216: mov %eax, 0x103098(%rbx)
    rw [AfterWriteNotLastState, hpc] at st
    obtain ⟨esNil, selU, holds, ext, _⟩ := mem_row_step WeightsRowsB.row403216 m sel hpc step
    have kp := kp_mem holds rfl
    have ripU : u.RIP = 0x40321c := holds.rip
    have haddr : s.regValue .rbx + (0x103098 : BitVec 32).signExtend 64 = 0x5510d8 := by
      rw [rbx]; decide
    have hw : memLoad u.external (s.regValue .rbx + (0x103098 : BitVec 32).signExtend 64) 32 =
        (s.regValue .rax).setWidth 32 := holds.writes
    rw [haddr, st] at hw
    have hw' : memLoad u.external 0x5510d8 32 = BitVec.ofNat 32 (j + 1) := by
      rw [hw]
      apply BitVec.toNat_inj.mp
      simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjSmall,
        Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64)]
    have idxU : bytesAt u 0x5510d8 (littleBytes 4 (j + 1)) :=
      index_bytes_of_stored invU.endpoint.refined.machine selU hjSmall (fun k hk =>
        bss_word_byte_after_stores m sel ext 0x5510d8 _ hw' k hk
          (by change 0x408000 ≤ 0x5510d8 + k; omega) (by change 0x5510d8 + k < 0x554728; omega))
    exact .afterWriteNotLast j (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont jLt
      ((kp 3).trans rbx) (by rw [ripU]; decide)
      (by rw [AfterWriteNotLastState, ripU]; exact ⟨(kp 0).trans st, idxU⟩)
      jEq (monStep (esNil := esNil) (nsmEq := by rw [ext]))
  · -- 0x40321c: cmp $0x1aad, %eax
    rw [AfterWriteNotLastState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40321c (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have hnz : condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) = true := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = true
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          ((s.regValue .rax).setWidth 32 - (0x1aad : BitVec 32) == 0) := holds.flags.2.2.2.1
      rw [zf, st.1]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro h0
      have heq : (BitVec.ofNat 64 (j + 1)).setWidth 32 = (0x1aad : BitVec 32) := by
        have := congrArg (· + (0x1aad : BitVec 32)) h0; simpa [BitVec.sub_add_cancel] using this
      have hnat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt hjSmall] at hnat
      unfold chunkCount at jLt; change j + 1 = 0x1aad at hnat; omega
    exact .afterWriteNotLast j (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont jLt
      ((kp 3).trans rbx) (by rw [ripU]; decide)
      (by rw [AfterWriteNotLastState, ripU]; exact ⟨hnz,
        bytesAt_of_tables_backing (by rw [ext]) (by rw [ext]) (by rw [ext]) st.2⟩)
      jEq (monStep (esNil := esNil) (nsmEq := by rw [ext]))
  · -- 0x403221: jne 0x402bd8 (taken!) -> `phaseDone`!
    rw [AfterWriteNotLastState, hpc] at st
    obtain ⟨_, selU, _, _, dest⟩ := weights_jcc_exact (pc := 0x403221) (f := .jcc32 5 0xfffff9b1)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.1] at dest; simp only [↓reduceIte] at dest
    exact .phaseDone (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) phCont recCont (by rw [dest]; decide)

set_option maxHeartbeats 1200000 in
private theorem afterWriteLast_of_sameView {p base f_phase f_rec h h' s u} (v : SameProcessView s u)
    (stkEq : callStack h' = callStack h) (pc : s.RIP ∈ afterWriteLastPCs)
    (st : AfterWriteLastState p base f_phase f_rec h s) : AfterWriteLastState p base f_phase f_rec h' u := by
  have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
  have hflg : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
    (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
  have hmem32 := memLoad_of_sameView v 0x5510dc 32
  have hmem64 := memLoad_of_sameView v 0x4479c8 64
  have hba := bytesAt_of_sameView_iff v
  simp only [afterWriteLastPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    (unfold AfterWriteLastState at st ⊢; rw [hrip, h1]; rw [h1] at st;
     simpa only [stkEq, hreg, hflg, hmem32, hmem64, hba] using st)

set_option maxHeartbeats 1200000 in
private theorem step_afterWriteLast {base h s w i u es w' p f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
    (lastChunk : p.j + 1 = chunkCount) (rbx : s.regValue .rbx = 0x44e040)
    (file : WeightsFileState p (chunkSize p.j) s)
    (monPhase : (monAt installed h).session.phase = .writing p.kw p.keys p.j)
    (monFull : (monAt installed h).fileBytes = chunkSize p.j)
    (pc : s.RIP ∈ afterWriteLastPCs) (st : AfterWriteLastState p base f_phase f_rec h s) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have hjSmall : p.j + 1 < 2 ^ 32 := by rw [lastChunk]; decide
  have monSilent {esNil : es = []} {nsmEq : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests} :
      (monAt installed (h ++ [⟨s, .run i, u, es⟩])).session.phase = .writing p.kw p.keys p.j ∧
      (monAt installed (h ++ [⟨s, .run i, u, es⟩])).fileBytes = chunkSize p.j := by
    have ⟨hs, hf⟩ := monAt_snoc_silent (h := h) (e := ⟨s, .run i, u, es⟩) rfl (by rw [esNil]; rfl) (nsm_silent_of_eq nsmEq)
    exact ⟨by rw [hs]; exact monPhase, hf.trans monFull⟩
  have wipeKeyStep (row : GateEffectSite) (off : BitVec 32)
      (atPC : s.RIP = row.pc)
      (effEq : ∀ st', row.effect st' = movM8Imm8Effect row.pc (.base 3 (.d32 off)) 0 st')
      (offHi : (0x44e040 + off.signExtend 64).toNat + 1 ≤ 0x5510dc)
      (keeps : gateKeepsFrames row.pc.toNat = true)
      (inPCs : row.pc + 7 ∈ afterWriteLastPCs)
      (stPre : callStack h = f_phase :: f_rec :: base ∧ s.regValue .rsp = 0x4479d0 ∧
        memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 p.fd)
      (stNext : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_phase :: f_rec :: base ∧
        u.regValue .rsp = 0x4479d0 ∧ memLoad u.external 0x5510dc 32 = BitVec.ofNat 32 p.fd →
        AfterWriteLastState p base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u) :
      SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
    obtain ⟨esNil, selU, holds, ext, hst⟩ := mem_row_step row m sel atPC step
    have hw : (row.effect (attemptState s i.bits)).writes =
        [⟨(Operand.mem (s.regValue .rbx + off.signExtend 64) : Operand 8), (0 : BitVec 8)⟩] := by
      rw [effEq]; rfl
    have kp := kp_mem holds hw
    have ripU : u.RIP = row.pc + (7 : BitVec 64) := holds.rip.trans (by rw [effEq]; rfl)
    have away : ∀ q ∈ pid1Stores s i, q.1 < (0x5510dc : BitVec 64).toNat ∨ (0x5510dc : BitVec 64).toNat + 4 ≤ q.1 := by
      intro q hq; rw [hst, hw] at hq
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      rw [rbx] at hq
      have hrng := writeBytes_mem_range (by omega) q hq; left; change q.1 < 0x5510dc; omega
    have fdU : memLoad u.external 0x5510dc 32 = BitVec.ofNat 32 p.fd :=
      (memLoad_applyByteStores_outside m sel ext (by decide) (by decide) (by decide) away).trans stPre.2.2
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp 3).trans rbx) (file.of_applyByteStores ext) mph mfb (ripU ▸ inPCs)
      (stNext ⟨(keep_stk (atPC ▸ keeps)).trans stPre.1, (kp 4).trans stPre.2.1, fdU⟩)
  have closeZeroStep (row : GateEffectSite) (d : BitVec 5)
      (atPC : s.RIP = row.pc)
      (noMem : ∀ st', (row.effect st').writes.flatMap writeBytes = [])
      (hr : ∀ st', (row.effect st').rip = row.pc + BitVec.ofNat 64 row.bytes.length)
      (hw : ∀ st', ∃ v : BitVec 64, (row.effect st').writes = [⟨(Operand.reg d : Operand 64), v⟩])
      (dNe : d ≠ 3 ∧ d ≠ 4 ∧ d ≠ 7)
      (keeps : gateKeepsFrames row.pc.toNat = true)
      (inPCs : row.pc + BitVec.ofNat 64 row.bytes.length ∈ afterWriteLastPCs)
      (stPre : (∃ f_cl, callStack h = f_cl :: f_phase :: f_rec :: base) ∧
        s.regValue .rsp = 0x4479c8 ∧ memLoad s.external 0x4479c8 64 = 0x4032b2 ∧
        s.regValue .rdi = BitVec.ofNat 64 p.fd)
      (stNext : (∃ f_cl, callStack (h ++ [⟨s, .run i, u, es⟩]) = f_cl :: f_phase :: f_rec :: base) ∧
        u.regValue .rsp = 0x4479c8 ∧ memLoad u.external 0x4479c8 64 = 0x4032b2 ∧
        u.regValue .rdi = BitVec.ofNat 64 p.fd →
        AfterWriteLastState p base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u) :
      SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step row noMem hr m sel atPC step
    obtain ⟨_, hwEq⟩ := hw (attemptState s i.bits)
    have kp := kp_reg holds d hwEq
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    obtain ⟨f_cl, hstk⟩ := stPre.1
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp 3 dNe.1.symm).trans rbx) (file.of_ext_eq ext) mph mfb (ripU ▸ inPCs)
      (stNext ⟨⟨f_cl, (keep_stk (atPC ▸ keeps)).trans hstk⟩, (kp 4 dNe.2.1.symm).trans stPre.2.1,
        by rw [ext]; exact stPre.2.2.1, (kp 7 dNe.2.2.symm).trans stPre.2.2.2⟩)
  simp only [afterWriteLastPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x40320e: mov 0x103098(%rbx), %eax
    rw [AfterWriteLastState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40320e (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 0 rfl
    have hjLoad := weights_index_memLoad m sel p.jBound st.2.2.1
    have axU : u.regValue .rax = BitVec.ofNat 64 p.j := by
      have hw : u.regValue .rax = (memLoad s.external (s.regValue .rbx + (0x103098 : BitVec 32).signExtend 64) 32).setWidth 64 := holds.writes
      have haddr : s.regValue .rbx + (0x103098 : BitVec 32).signExtend 64 = 0x5510d8 := by rw [rbx]; decide
      rw [hw, haddr, hjLoad]
      apply BitVec.toNat_inj.mp
      simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p.j < 2 ^ 32), Nat.mod_eq_of_lt (by omega : p.j < 2 ^ 64)]
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp 3 (by decide)).trans rbx) (file.of_ext_eq ext) mph mfb (by rw [ripU]; decide)
      (by rw [AfterWriteLastState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4 (by decide)).trans st.2.1, axU, by rw [ext]; exact st.2.2.2⟩)
  · -- 0x403214: inc %eax
    rw [AfterWriteLastState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row403214 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 0 rfl
    have axU : u.regValue .rax = BitVec.ofNat 64 (p.j + 1) := by
      have hw : u.regValue .rax = ((s.regValue .rax).setWidth 32 + 1).setWidth 64 := holds.writes
      rw [hw, st.2.2.1]
      apply BitVec.toNat_inj.mp
      rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : (1 : BitVec 32).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp 3 (by decide)).trans rbx) (file.of_ext_eq ext) mph mfb (by rw [ripU]; decide)
      (by rw [AfterWriteLastState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4 (by decide)).trans st.2.1, axU, by rw [ext]; exact st.2.2.2⟩)
  · -- 0x403216: mov %eax, 0x103098(%rbx) (writes [0x5510d8, 0x5510dc), disjoint from 0x5510dc!)
    rw [AfterWriteLastState, hpc] at st
    obtain ⟨esNil, selU, holds, ext, hst⟩ := mem_row_step WeightsRowsB.row403216 m sel hpc step
    have kp := kp_mem holds rfl
    have away : ∀ q ∈ pid1Stores s i, q.1 < (0x5510dc : BitVec 64).toNat ∨ (0x5510dc : BitVec 64).toNat + 4 ≤ q.1 := by
      intro q hq; rw [hst] at hq
      simp only [WeightsRowsB.row403216, GateEffectSite.effect, GateEffectSite.ofModels, movM32R32LowEffect,
        storeEffect, AddrMode.addr, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      have haddr : AddrMode.reg64 3 (attemptState s i.bits) + (Disp.d32 0x103098).value = 0x5510d8 := by
        change s.regValue .rbx + (0x103098 : BitVec 32).signExtend 64 = 0x5510d8; rw [rbx]; decide
      rw [haddr] at hq
      have hrng := writeBytes_mem_range (by decide) q hq
      have h55 : (0x5510d8 : BitVec 64).toNat = 0x5510d8 := rfl
      rw [h55] at hrng; left; change q.1 < 0x5510dc; omega
    have fdU : memLoad u.external 0x5510dc 32 = BitVec.ofNat 32 p.fd :=
      (memLoad_applyByteStores_outside m sel ext (by decide) (by decide) (by decide) away).trans st.2.2.2
    have ripU : u.RIP = 0x40321c := holds.rip
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp 3).trans rbx) (file.of_applyByteStores ext) mph mfb (by rw [ripU]; decide)
      (by rw [AfterWriteLastState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4).trans st.2.1, (kp 0).trans st.2.2.1, fdU⟩)
  · -- 0x40321c: cmp $0x1aad, %eax (`p.j + 1 = chunkCount = 0x1aad` -> `ZF = true` -> `condHolds 5 = false`)
    rw [AfterWriteLastState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row40321c (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have hnz : condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = false
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          ((s.regValue .rax).setWidth 32 - (0x1aad : BitVec 32) == 0) := holds.flags.2.2.2.1
      rw [zf, st.2.2.1, lastChunk]; decide
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp 3).trans rbx) (file.of_ext_eq ext) mph mfb (by rw [ripU]; decide)
      (by rw [AfterWriteLastState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4).trans st.2.1, hnz, by rw [ext]; exact st.2.2.2⟩)
  · -- 0x403221: jne 0x402bd8 (not taken!) -> 0x403227
    rw [AfterWriteLastState, hpc] at st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x403221) (f := .jcc32 5 0xfffff9b1)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2.2.1] at dest; simp only [Bool.false_eq_true, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp .rbx).trans rbx) (file.of_ext_eq ext) mph mfb (by rw [dest]; decide)
      (by rw [AfterWriteLastState, dest]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp .rsp).trans st.2.1, by rw [ext]; exact st.2.2.2⟩)
  -- 0x403227..0x403290: 16 key-wipe `movb $0, (0x3060 + k)(%rbx)` instructions
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row403227 0x3060 hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x40322e := (mem_row_step WeightsRowsB.row403227 m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row40322e 0x3061 hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x403235 := (mem_row_step WeightsRowsB.row40322e m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row403235 0x3062 hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x40323c := (mem_row_step WeightsRowsB.row403235 m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row40323c 0x3063 hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x403243 := (mem_row_step WeightsRowsB.row40323c m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row403243 0x3064 hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x40324a := (mem_row_step WeightsRowsB.row403243 m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row40324a 0x3065 hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x403251 := (mem_row_step WeightsRowsB.row40324a m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row403251 0x3066 hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x403258 := (mem_row_step WeightsRowsB.row403251 m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row403258 0x3067 hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x40325f := (mem_row_step WeightsRowsB.row403258 m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row40325f 0x3068 hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x403266 := (mem_row_step WeightsRowsB.row40325f m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row403266 0x3069 hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x40326d := (mem_row_step WeightsRowsB.row403266 m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row40326d 0x306a hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x403274 := (mem_row_step WeightsRowsB.row40326d m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row403274 0x306b hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x40327b := (mem_row_step WeightsRowsB.row403274 m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row40327b 0x306c hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x403282 := (mem_row_step WeightsRowsB.row40327b m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row403282 0x306d hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x403289 := (mem_row_step WeightsRowsB.row403282 m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row403289 0x306e hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x403290 := (mem_row_step WeightsRowsB.row403289 m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · rw [AfterWriteLastState, hpc] at st
    exact wipeKeyStep WeightsRowsB.row403290 0x306f hpc (fun _ => rfl) (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x403297 := (mem_row_step WeightsRowsB.row403290 m sel hpc step).2.2.1.rip; rw [AfterWriteLastState, ripU]; exact h')
  · -- 0x403297: movslq 0x10309c(%rbx), %rdi
    rw [AfterWriteLastState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row403297 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 7 rfl
    have diU : u.regValue .rdi = BitVec.ofNat 64 p.fd := by
      have hw : u.regValue .rdi = (memLoad s.external (s.regValue .rbx + (0x10309c : BitVec 32).signExtend 64) 32).signExtend 64 := holds.writes
      have haddr : s.regValue .rbx + (0x10309c : BitVec 32).signExtend 64 = 0x5510dc := by rw [rbx]; decide
      rw [hw, haddr, st.2.2]
      exact signExtend_32_64_of_le p.fdBound
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp 3 (by decide)).trans rbx) (file.of_ext_eq ext) mph mfb (by rw [ripU]; decide)
      (by rw [AfterWriteLastState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4 (by decide)).trans st.2.1, diU⟩)
  · -- 0x40329e: movl $0xffffffff, 0x10309c(%rbx)
    rw [AfterWriteLastState, hpc] at st
    obtain ⟨esNil, selU, holds, ext, _⟩ := mem_row_step WeightsRowsB.row40329e m sel hpc step
    have kp := kp_mem holds rfl
    have ripU : u.RIP = 0x4032a8 := holds.rip
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp 3).trans rbx) (file.of_applyByteStores ext) mph mfb (by rw [ripU]; decide)
      (by rw [AfterWriteLastState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4).trans st.2.1, (kp 7).trans st.2.2⟩)
  · -- 0x4032a8: test %rdi, %rdi (`fd ≤ 0x7fffffff` -> `SF = false`)
    rw [AfterWriteLastState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsB.row4032a8 (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_nil holds rfl
    have hsf : condHolds 8 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).SF = false
      have sf : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb := holds.flags.2.2.2.2.1
      rw [sf, st.2.2, BitVec.and_self, BitVec.msb_eq_decide, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := p.fdBound; omega)]
      exact decide_eq_false (by have := p.fdBound; omega)
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp 3).trans rbx) (file.of_ext_eq ext) mph mfb (by rw [ripU]; decide)
      (by rw [AfterWriteLastState, ripU]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp 4).trans st.2.1, (kp 7).trans st.2.2, hsf⟩)
  · -- 0x4032ab: js 0x4032bb (not taken!) -> 0x4032ad
    rw [AfterWriteLastState, hpc] at st
    obtain ⟨esNil, selU, regsEq, ext, dest⟩ := weights_jcc_exact (pc := 0x4032ab) (f := .jcc8 8 0x0e)
      (by simp [weightsJumps]) m sel hpc step
    dsimp only at dest; rw [st.2.2.2] at dest; simp only [Bool.false_eq_true, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp .rbx).trans rbx) (file.of_ext_eq ext) mph mfb (by rw [dest]; decide)
      (by rw [AfterWriteLastState, dest]; exact ⟨(keep_stk (by rw [hpc]; decide +kernel)).trans st.1,
        (kp .rsp).trans st.2.1, (kp .rdi).trans st.2.2.1⟩)
  · -- 0x4032ad: call 0x400220
    rw [AfterWriteLastState, hpc] at st
    obtain ⟨stk, hsp, hrdi⟩ := st
    obtain ⟨esNil, selU, ripU, spU, slotU, kp, ext, stkU⟩ :=
      direct_call_with_slot (dest := 0x400220) m sel (by rw [hpc]; decide +kernel) (by rw [hpc]; decide +kernel) step
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp 3 (by decide)).trans rbx) (file.of_applyByteStores ext) mph mfb (by rw [ripU]; decide)
      (by rw [AfterWriteLastState, ripU]; exact ⟨⟨_, stk ▸ stkU⟩, by rw [spU, hsp]; decide,
        by rw [hsp, hpc] at slotU; exact slotU, (kp 7 (by decide)).trans hrdi⟩)
  · -- 0x400220: xor %esi, %esi
    rw [AfterWriteLastState, hpc] at st
    exact closeZeroStep WeightsRowsA.row400220 6 hpc (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩)
      (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x400222 := (noMem_row_step WeightsRowsA.row400220 (fun _ => rfl) (fun _ => rfl) m sel hpc step).2.2.2.1; rw [AfterWriteLastState, ripU]; exact h')
  · -- 0x400222: xor %edx, %edx
    rw [AfterWriteLastState, hpc] at st
    exact closeZeroStep WeightsRowsA.row400222 2 hpc (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩)
      (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x400224 := (noMem_row_step WeightsRowsA.row400222 (fun _ => rfl) (fun _ => rfl) m sel hpc step).2.2.2.1; rw [AfterWriteLastState, ripU]; exact h')
  · -- 0x400224: xor %r10d, %r10d
    rw [AfterWriteLastState, hpc] at st
    exact closeZeroStep WeightsRowsA.row400224 10 hpc (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩)
      (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x400227 := (noMem_row_step WeightsRowsA.row400224 (fun _ => rfl) (fun _ => rfl) m sel hpc step).2.2.2.1; rw [AfterWriteLastState, ripU]; exact h')
  · -- 0x400227: xor %r8d, %r8d
    rw [AfterWriteLastState, hpc] at st
    exact closeZeroStep WeightsRowsA.row400227 8 hpc (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩)
      (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x40022a := (noMem_row_step WeightsRowsA.row400227 (fun _ => rfl) (fun _ => rfl) m sel hpc step).2.2.2.1; rw [AfterWriteLastState, ripU]; exact h')
  · -- 0x40022a: xor %r9d, %r9d
    rw [AfterWriteLastState, hpc] at st
    exact closeZeroStep WeightsRowsA.row40022a 9 hpc (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩)
      (by decide) (by decide +kernel) (by decide) st
      (fun h' => by have ripU : u.RIP = 0x40022d := (noMem_row_step WeightsRowsA.row40022a (fun _ => rfl) (fun _ => rfl) m sel hpc step).2.2.2.1; rw [AfterWriteLastState, ripU]; exact h')
  · -- 0x40022d: mov $3, %eax
    rw [AfterWriteLastState, hpc] at st
    obtain ⟨esNil, selU, ext, ripU, holds⟩ := noMem_row_step WeightsRowsA.row40022d (fun _ => rfl) (fun _ => rfl) m sel hpc step
    have kp := kp_reg holds 0 rfl
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [ext])
    obtain ⟨f_cl, hstk⟩ := st.1
    exact .afterWriteLast (solo_of_selected invU selU noChildU) noChildU f_phase f_rec phCont recCont
      lastChunk ((kp 3 (by decide)).trans rbx) (file.of_ext_eq ext) mph mfb (by rw [ripU]; decide)
      (by rw [AfterWriteLastState, ripU]; exact ⟨⟨f_cl, (keep_stk (by rw [hpc]; decide +kernel)).trans hstk⟩,
        (kp 4 (by decide)).trans st.2.1, by rw [ext]; exact st.2.2.1,
        (kp 7 (by decide)).trans st.2.2.2, holds.writes⟩)
  · -- 0x400232: syscall -> enters `closePending`!
    rw [AfterWriteLastState, hpc] at st
    obtain ⟨⟨f_cl, hstk⟩, hsp, hslot, hrdi, hrax⟩ := st
    obtain ⟨task, entry, esNil, uExt, uCur, uFound, uPhase, uSetup, uReady, hIssue, hNr, hArgs, hRegs, hGB⟩ :=
      weights_syscall_issue (issuePC := 0x400232) (.inr rfl) m sel hpc step
    have hSlotBytes : ∀ k < 8, Control.gateByte u (0x4479c8 + k) = some (storedByte (0x4032b2 : BitVec 64) k) :=
      fun k hk => (hGB _).trans (weights_bss_word_byte m sel 0x4479c8 0x4032b2 hslot k hk
        (by change 0x408000 ≤ 0x4479c8 + k; omega) (by change 0x4479c8 + k < 0x554728; omega))
    have ⟨hfdPres, _⟩ := weights_syscall_issue_preserves_file (issuePC := 0x400232) (.inr rfl) m sel hpc step
    have uFile : WeightsFileState p (chunkSize p.j) u := file.of_setTask uExt (hfdPres p.fd)
    have ⟨mph, mfb⟩ := monSilent (esNil := esNil) (nsmEq := by rw [uExt]; rfl)
    exact .closePending noChildU f_cl f_phase f_rec
      ((keep_stk (by rw [hpc]; decide +kernel)).trans hstk) phCont recCont lastChunk
      task entry uCur uFound uPhase uSetup uReady (noChildU ▸ invU.endpoint.refined.lifetime.domain)
      hIssue (by unfold Engine.syscallNumber; rw [hRegs .rax (by decide) (by decide), hrax]; decide)
      ((hRegs .rdi (by decide) (by decide)).trans hrdi)
      ((hRegs .rsp (by decide) (by decide)).trans hsp) hSlotBytes uFile mph mfb

/-! ### Step 7: Exit regions (`phaseDone`, `recordDone`, `wipe`, `mainDone`) -/

private theorem step_phaseDone {p h s} (liveFrames : LiveFrames h s)
    (retAligned : Control.selected s → Census.Prov.RetAlignedAt h s)
    {base w i u es w' f_phase f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400dc3)
    (pc : s.RIP ∈ phaseDonePCs) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  by_cases h7f5 : s.RIP = 0x4057f5
  · have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by rw [h7f5]; decide +kernel
    obtain ⟨f', tail', head', top'⟩ := retAligned sel (by rw [h7f5]; decide) (by rw [h7f5]; decide) opC3
    obtain ⟨rfl, rfl⟩ := List.cons.inj (stk.symm.trans head')
    have saved := liveFrames f_phase (stk ▸ List.mem_cons_self)
    obtain ⟨_, pop, ripU, _, ext⟩ := gate_ret_execution m sel (by rw [h7f5]; decide) (by rw [h7f5]; decide) opC3 step
    have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
    have eq25 : u.RIP = 0x400025 := ripU.trans ((saved.stackTop_eq sel top').trans phCont)
    have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_rec :: base := by
      rw [callStack_snoc, pop]; simp [adjustStack, stk]
    exact .recordDone (solo_of_selected invU selU noChildU) noChildU f_rec stkU recCont (by rw [eq25]; decide)
  · have notSpec : s.RIP ∉ ([0x4057f5] : List (BitVec 64)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h7f5
    obtain ⟨selU, inR, keep⟩ := exit_region_step phaseDone_table_ok m sel pc notSpec step notStop
    exact .phaseDone (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
      (by rw [callStack_snoc, keep]; exact stk) phCont recCont inR

private theorem step_recordDone {p h s} (liveFrames : LiveFrames h s)
    (retAligned : Control.selected s → Census.Prov.RetAlignedAt h s)
    {base w i u es w' f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_rec :: base) (recCont : f_rec.continuation = 0x400dc3)
    (pc : s.RIP ∈ recordDonePCs) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  by_cases h3b : s.RIP = 0x40003b
  · obtain ⟨selU, ripU⟩ := record_stosq_step m sel h3b step
    have inR : u.RIP ∈ recordDonePCs := by rcases ripU with r | r <;> rw [r] <;> decide
    exact .recordDone (solo_of_selected invU selU noChildU) noChildU f_rec
      ((keep_stk (by rw [h3b]; decide +kernel)).trans stk) recCont inR
  · by_cases h3e : s.RIP = 0x40003e
    · obtain ⟨_, _, selU, ripU, _, _, stkU⟩ :=
        direct_call_exec (dest := 0x400047) m sel (by rw [h3e]; decide +kernel) (by rw [h3e]; decide +kernel) step
      exact .wipe (solo_of_selected invU selU noChildU) noChildU _ f_rec (stk ▸ stkU)
        (by simp [CallFrame.continuation, h3e]) recCont (by rw [ripU]; decide)
    · by_cases h46 : s.RIP = 0x400046
      · have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by rw [h46]; decide +kernel
        obtain ⟨f', tail', head', top'⟩ := retAligned sel (by rw [h46]; decide) (by rw [h46]; decide) opC3
        obtain ⟨rfl, rfl⟩ := List.cons.inj (stk.symm.trans head')
        have saved := liveFrames f_rec (stk ▸ List.mem_cons_self)
        obtain ⟨_, pop, ripU, _, ext⟩ := gate_ret_execution m sel (by rw [h46]; decide) (by rw [h46]; decide) opC3 step
        have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
        have eqC3 : u.RIP = 0x400dc3 := ripU.trans ((saved.stackTop_eq sel top').trans recCont)
        have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = base := by
          rw [callStack_snoc, pop]; simp [adjustStack, stk]
        exact .mainDone (solo_of_selected invU selU noChildU) noChildU stkU (by rw [eqC3]; decide)
      · have notSpec : s.RIP ∉ ([0x40003b, 0x40003e, 0x400046] : List (BitVec 64)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h3b, h3e, h46⟩
        obtain ⟨selU, inR, keep⟩ := exit_region_step recordDone_table_ok m sel pc notSpec step notStop
        exact .recordDone (solo_of_selected invU selU noChildU) noChildU f_rec
          (by rw [callStack_snoc, keep]; exact stk) recCont inR

private theorem step_wipe {p h s} (liveFrames : LiveFrames h s)
    (retAligned : Control.selected s → Census.Prov.RetAlignedAt h s)
    {base w i u es w' f_wipe f_rec}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none)
    (stk : callStack h = f_wipe :: f_rec :: base)
    (wipeCont : f_wipe.continuation = 0x400043) (recCont : f_rec.continuation = 0x400dc3)
    (pc : s.RIP ∈ weightsWipePCs) :
    SoloWeightsInv p base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  by_cases h5a : s.RIP = 0x40005a
  · obtain ⟨ripU, _, ext, _, _⟩ := image_wipe_run m sel .p256 (by decide) h5a step
    have selU := selected_of_tables sel (by unfold KernelTables; rw [ext])
    have inR : u.RIP ∈ weightsWipePCs := by rcases ripU with r | r <;> rw [r, h5a] <;> decide
    exact .wipe (solo_of_selected invU selU noChildU) noChildU f_wipe f_rec
      ((keep_stk (by rw [h5a]; decide +kernel)).trans stk) wipeCont recCont inR
  · by_cases h6d : s.RIP = 0x40006d
    · obtain ⟨ripU, _, ext, _, _⟩ := image_wipe_run m sel .hkdf (by decide) h6d step
      have selU := selected_of_tables sel (by unfold KernelTables; rw [ext])
      have inR : u.RIP ∈ weightsWipePCs := by rcases ripU with r | r <;> rw [r, h6d] <;> decide
      exact .wipe (solo_of_selected invU selU noChildU) noChildU f_wipe f_rec
        ((keep_stk (by rw [h6d]; decide +kernel)).trans stk) wipeCont recCont inR
    · by_cases h80 : s.RIP = 0x400080
      · obtain ⟨ripU, _, ext, _, _⟩ := image_wipe_run m sel .aes (by decide) h80 step
        have selU := selected_of_tables sel (by unfold KernelTables; rw [ext])
        have inR : u.RIP ∈ weightsWipePCs := by rcases ripU with r | r <;> rw [r, h80] <;> decide
        exact .wipe (solo_of_selected invU selU noChildU) noChildU f_wipe f_rec
          ((keep_stk (by rw [h80]; decide +kernel)).trans stk) wipeCont recCont inR
      · by_cases h82 : s.RIP = 0x400082
        · have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by rw [h82]; decide +kernel
          obtain ⟨f', tail', head', top'⟩ := retAligned sel (by rw [h82]; decide) (by rw [h82]; decide) opC3
          obtain ⟨rfl, rfl⟩ := List.cons.inj (stk.symm.trans head')
          have saved := liveFrames f_wipe (stk ▸ List.mem_cons_self)
          obtain ⟨_, pop, ripU, _, ext⟩ := gate_ret_execution m sel (by rw [h82]; decide) (by rw [h82]; decide) opC3 step
          have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
          have eq43 : u.RIP = 0x400043 := ripU.trans ((saved.stackTop_eq sel top').trans wipeCont)
          have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_rec :: base := by
            rw [callStack_snoc, pop]; simp [adjustStack, stk]
          exact .recordDone (solo_of_selected invU selU noChildU) noChildU f_rec stkU recCont (by rw [eq43]; decide)
        · have notSpec : s.RIP ∉ ([0x40005a, 0x40006d, 0x400080, 0x400082] : List (BitVec 64)) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h5a, h6d, h80, h82⟩
          obtain ⟨selU, inR, keep⟩ := exit_region_step wipe_table_ok m sel pc notSpec step notStop
          exact .wipe (solo_of_selected invU selU noChildU) noChildU f_wipe f_rec
            (by rw [callStack_snoc, keep]; exact stk) wipeCont recCont inR

/-! ### Top-level single-step and path induction for `SoloWeightsInv` -/

set_option maxHeartbeats 1200000 in
private theorem soloWeightsInv_step_at
    {p base h s w d u es w'}
    (liveFrames : LiveFrames h s) (retAligned : Control.selected s → Census.Prov.RetAlignedAt h s)
    (mi : MachineInv s) (miU : MachineInv u) (auth : Crypto.AtCallOn h Crypto.openOp)
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (atSite : siteAt h s = .weights)
    (step : Engine.step P s d = .next u es) (notStop : enterSite u = none)
    (cur : SoloWeightsInv p base h s) :
    SoloWeightsInv p base (h ++ [⟨s, d, u, es⟩]) u := by
  let e : Edge := ⟨s, d, u, es⟩
  cases cur with
  | prologue solo noChild mem file mon pc st =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_prologue inv invU step (selected_of_solo solo) noChildU mem file mon pc st
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, hmf, fileU⟩ := file.of_solo_nonrun mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
      have ripEq : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
      exact .prologue (v.solo solo) noChildU (mem.of_sameView v) fileU
        (mon.of_eq hms hmf) (ripEq ▸ pc) (prologue_of_sameView v stkEq pc st)
  | preCrypto solo noChild f_phase f_rec stk phCont recCont rbx rsp mem file mon pc st =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_preCrypto inv invU step (selected_of_solo solo) noChildU stk phCont recCont rbx rsp mem file mon pc st
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, hmf, fileU⟩ := file.of_solo_nonrun mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
      have ripEq : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
      have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
        (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
      exact .preCrypto (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont
        ((hreg .rbx).trans rbx) ((hreg .rsp).trans rsp) (mem.of_sameView v)
        fileU (mon.of_eq hms hmf) (ripEq ▸ pc)
        (preCrypto_of_sameView v pc st)
  | crypto solo noChild f_crypto f_phase f_rec stk phCont recCont preHist postHist callE histEq callInfo
      callPC callAfterRIP callAfterSel callRbx callR14 callR15 callR8 callR9 callRspBefore callRspAfter callArgs
      inside cCert rC nC pathC liveC jAt fdMem file mon =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_crypto auth invU step solo (selected_of_solo solo) noChildU stk phCont recCont histEq callInfo
        callPC callAfterRIP callAfterSel callRbx callR14 callR15 callR8 callR9 callRspBefore callRspAfter callArgs
        inside cCert rC nC pathC liveC jAt fdMem file mon
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, hmf, fileU⟩ := file.of_solo_nonrun mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
      have other : CryptoBridge.Other pid1 s d := fun i eq _ => (notRun i eq).elim
      have nextLive := cCert.cert.frame liveC other step trivial
      have notAtRetS : ¬ (ParentUser s ∧ s.RIP.toNat = 0x40139d ∧ reg s .rsp = reg callE.before .rsp) := by
        rintro ⟨_, hrip, hrsp⟩
        exact cCert.inside liveC solo.current ⟨BitVec.toNat_inj.mp (hrip.trans cCert.returnPC.symm),
          (BitVec.toNat_inj.mp hrsp).trans cCert.returnSP.symm⟩
      have insideU : ∀ edge ∈ postHist ++ [e], ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = 0x40139d ∧
          reg edge.before .rsp = reg callE.before .rsp) := fun edge hm => by
        rcases List.mem_append.mp hm with old | last
        · exact inside edge old
        · exact List.mem_singleton.mp last ▸ notAtRetS
      exact .crypto (v.solo solo) noChildU f_crypto f_phase f_rec (stkEq.trans stk) phCont recCont
        preHist (postHist ++ [e]) callE (by simp [e, histEq, List.append_assoc]) callInfo callPC callAfterRIP
        callAfterSel callRbx callR14 callR15 callR8 callR9 callRspBefore callRspAfter callArgs insideU
        cCert rC nC pathC nextLive (bytesAt_of_sameView v jAt) ((memLoad_of_sameView v 0x5510dc 32).trans fdMem)
        fileU (mon.of_eq hms hmf)
  | postCryptoFail solo noChild f_phase f_rec stk phCont recCont pc raxNz zfFalse =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_postCryptoFail inv invU step (selected_of_solo solo) noChildU stk phCont recCont pc raxNz zfFalse
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain v | dead := solo.interleaving (fun _ _ => False) (fun i eq _ => (notRun i eq).elim) step
      · have noCall : e.call = none := by
          cases d with
          | run i => exact (notRun i rfl).elim
          | reply ans => obtain ⟨t, f, ph⟩ := solo.user; rw [VM.engine_reply_user ans solo.current f ph] at step; cases step
          | resume t ans =>
            obtain ⟨t0, f0, ph0⟩ := solo.user
            rw [VM.engine_resume_notBlocked t ans (fun v0 hv0 _ _ => by
              obtain rfl := solo.only _ _ hv0; obtain rfl := Option.some.inj (hv0.symm.trans f0)
              rw [ph0]; intro h; cases h)] at step; cases step
          | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => rfl
        have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
        have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
        have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
        have hflg : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
        have hax : u.regValue .rax = s.regValue .rax := (congrArg (fun c : KernelState => c.regValue .rax) v.cpu).trans rfl
        exact .postCryptoFail (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont
          (hrip ▸ pc) (fun h => hax.symm ▸ raxNz (hrip ▸ h)) (fun h => hflg.symm ▸ zfFalse (hrip ▸ h))
      · exact dead.elim
  | postCryptoOk plain solo noChild f_phase f_rec stk phCont recCont gcmOk plainSize rbx r14 rsp mem file mon pc st =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_postCryptoOk inv invU step (selected_of_solo solo) noChildU stk phCont recCont gcmOk plainSize
        rbx r14 rsp mem file mon pc st
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, hmf, fileU⟩ := file.of_solo_nonrun mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
      have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
      have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
        (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
      exact .postCryptoOk plain (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont
        gcmOk plainSize ((hreg .rbx).trans rbx) ((hreg .r14).trans r14) ((hreg .rsp).trans rsp)
        (mem.of_sameView v) fileU (mon.of_eq hms hmf)
        (hrip ▸ pc) (postCryptoOk_of_sameView v pc st)
  | header plain solo noChild f_phase f_rec phCont recCont jZero gcmOk plainSize mem file mon hs =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_header inv invU step (selected_of_solo solo) noChildU phCont recCont jZero gcmOk plainSize
        mem file mon hs
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, hmf, fileU⟩ := file.of_solo_nonrun mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
      exact .header plain (v.solo solo) noChildU f_phase f_rec phCont recCont jZero gcmOk plainSize
        (mem.of_sameView v) fileU (mon.of_eq hms hmf)
        (hs.of_sameView v stkEq)
  | writeLoop plain fb solo noChild f_phase f_rec phCont recCont plainSize fbLt rbx r14 r15 mem file mon pc st =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_writeLoop inv invU step (selected_of_solo solo) noChild noChildU phCont recCont plainSize fbLt
        rbx r14 r15 mem file mon pc st
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, hmf, fileU⟩ := file.of_solo_nonrun mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
      have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
      have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
        (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
      exact .writeLoop plain fb (v.solo solo) noChildU f_phase f_rec phCont recCont plainSize fbLt
        ((hreg .rbx).trans rbx) ((hreg .r14).trans r14) ((hreg .r15).trans r15)
        (mem.of_sameView v) fileU (mon.of_eq hms hmf)
        (hrip ▸ pc) (writeLoop_of_sameView v stkEq pc st)
  | writePending plain fb noChild f_wr f_phase f_rec stk phCont recCont plainSize fbLt task entry curS found
      phaseS setupS procReady domNone fromIssue nr1 arg1 arg2 arg3 ctxRbx ctxR12 ctxR14 ctxR15 ctxRsp
      slotBytes fdBytes plainAt jAt file mon =>
    by_cases isReply : ∃ answers, d = .reply answers
    · obtain ⟨answers, rfl⟩ := isReply
      obtain ⟨c, hCall, cPid, cNr, cArgs⟩ := pending_reply_call_facts curS found phaseS
      have hNr1 : c.nr = 1 := by rw [cNr, nr1]; decide
      have noChildU : outstandingChild (h ++ [e]) = none :=
        outstanding_snoc_write_or_close noChild hCall (.inl hNr1)
      have hGateSite : gateSite h s (.reply answers) = .weights := by
        have hact : actor s (.reply answers) = some pid1 := by simp [actor, curS]
        simpa [gateSite, hact] using atSite
      obtain ⟨md, sz, ps, hfd, hmd, hfw, hst⟩ := file
      have ⟨_, esNil, uSel, uRIP, uGB, uOther, hRes⟩ := weights_write_reply_post_at inv mi miU step hGateSite
        hCall cPid hNr1 found phaseS setupS procReady fromIssue domNone p.jBound plainSize fbLt p.fdBound
        (cArgs.symm ▸ arg1) (cArgs.symm ▸ arg2) (cArgs.symm ▸ arg3) hfd p.target7 p.writable rfl
        hmd hfw hst plainAt mon.phase mon.actBack mon.fileBytes
      have stkU : callStack (h ++ [e]) = f_wr :: f_phase :: f_rec :: base := by
        rw [callStack_snoc, stackChange_of_nonrun (fun i h => by cases h)]; exact stk
      have soloU := solo_of_selected invU uSel noChildU
      have mU := invU.endpoint.refined.machine
      have uSlot : memLoad u.external 0x4479c8 64 = 0x4031ee :=
        memLoad_of_gateBytes mU uSel (by decide) (by decide) (by decide) (fun k hk => (uGB _).trans (slotBytes k hk))
      rcases hRes with ⟨hNeg, hNe4⟩ | ⟨n, md', sz', ps', nPos, nLe, uRax, uMd, uFw, uStor, uFd, _, hMon⟩
      · exact .writePostErr soloU noChildU f_phase f_rec phCont recCont (by rw [uRIP]; decide)
          (by rw [WritePostErrState, uRIP]; exact ⟨⟨f_wr, stkU⟩,
            (uOther .rsp (by decide) (by decide) (by decide)).trans ctxRsp, uSlot, hNeg, hNe4⟩)
      · have uFdMem : memLoad u.external 0x5510dc 32 = BitVec.ofNat 32 p.fd :=
          memLoad_of_gateBytes mU uSel (by decide) (by decide) (by decide) (fun k hk => (uGB _).trans (fdBytes k hk))
        have uPlain : bytesAt u 0x4510c0 plain :=
          bytesAt_of_gateByte_eq inv.endpoint.refined.machine found mU uSel plainAt (fun k _ => uGB _)
        have uJ : bytesAt u 0x5510d8 (littleBytes 4 p.j) :=
          bytesAt_of_gateByte_eq inv.endpoint.refined.machine found mU uSel jAt (fun k _ => uGB _)
        have uFile : WeightsFileState p (fb + n) u := ⟨md', sz', ps', uFd, uMd, uFw, uStor⟩
        have uMonPost : if fb + n = chunkSize p.j ∧ p.j + 1 < chunkCount
            then (monAt installed (h ++ [e])).session.phase = .weights p.kw p.keys (p.j + 1)
            else WeightsMonActive p plain (fb + n) (h ++ [e]) := by
          by_cases hcond : fb + n = chunkSize p.j ∧ p.j + 1 < chunkCount
          · rw [if_pos hcond] at hMon ⊢
            rw [hMon.1]
          · simp only [hcond, ↓reduceIte] at hMon ⊢
            exact ⟨hMon.1.symm ▸ mon.phase, hMon.1.symm ▸ mon.actBack, hMon.2⟩
        exact .writePostOk plain fb n soloU noChildU f_phase f_rec phCont recCont plainSize fbLt nPos nLe
          ((uOther .rbx (by decide) (by decide) (by decide)).trans ctxRbx)
          ((uOther .r12 (by decide) (by decide) (by decide)).trans ctxR12)
          ⟨uPlain, uJ, uFdMem⟩ uFile uMonPost (by rw [uRIP]; decide)
          (by rw [WritePostOkState, uRIP]; exact ⟨⟨f_wr, stkU⟩,
            (uOther .rsp (by decide) (by decide) (by decide)).trans ctxRsp, uSlot, uRax,
            (uOther .r14 (by decide) (by decide) (by decide)).trans ctxR14,
            (uOther .r15 (by decide) (by decide) (by decide)).trans ctxR15⟩)
    · have nonreply : ∀ ans, d ≠ .reply ans := fun ans eq => isReply ⟨ans, eq⟩
      obtain ⟨uCur, uFound, uSetup, uReady, uDom, _, noCall, uGB, uTasks, uSpaces, uBack, hms, hmf, fileU⟩ :=
        file.of_pending_nonreply mi curS found phaseS setupS procReady domNone nonreply step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have notRun : ∀ i, d ≠ .run i := by
        intro i eq; subst eq
        have hnot : s.external.userExecution? pid1 = none := by
          cases hu : s.external.userExecution? pid1 with
          | none => rfl
          | some ue =>
            have h1 := TaskAt.lookup ue.toTaskAt; rw [found] at h1; cases Option.some.inj h1
            have h2 := ue.user; rw [phaseS] at h2; cases h2
        simp [Engine.step, curS, hnot] at step
      have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
      exact .writePending plain fb noChildU f_wr f_phase f_rec (stkEq.trans stk) phCont recCont
        plainSize fbLt task entry uCur uFound phaseS uSetup uReady uDom fromIssue nr1 arg1 arg2 arg3
        ctxRbx ctxR12 ctxR14 ctxR15 ctxRsp (fun k hk => (uGB _).trans (slotBytes k hk))
        (fun k hk => (uGB _).trans (fdBytes k hk))
        (bytesAt_of_tables_backing uTasks uSpaces uBack plainAt)
        (bytesAt_of_tables_backing uTasks uSpaces uBack jAt)
        fileU (mon.of_eq hms hmf)
  | writePostErr solo noChild f_phase f_rec phCont recCont pc st =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_writePostErr inv invU step (selected_of_solo solo) noChildU phCont recCont pc st
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain v | dead := solo.interleaving (fun _ _ => False) (fun i eq _ => (notRun i eq).elim) step
      · have noCall : e.call = none := by
          cases d with
          | run i => exact (notRun i rfl).elim
          | reply ans => obtain ⟨t, f, ph⟩ := solo.user; rw [VM.engine_reply_user ans solo.current f ph] at step; cases step
          | resume t ans =>
            obtain ⟨t0, f0, ph0⟩ := solo.user
            rw [VM.engine_resume_notBlocked t ans (fun v0 hv0 _ _ => by
              obtain rfl := solo.only _ _ hv0; obtain rfl := Option.some.inj (hv0.symm.trans f0)
              rw [ph0]; intro h; cases h)] at step; cases step
          | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => rfl
        have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
        have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
        have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
        exact .writePostErr (v.solo solo) noChildU f_phase f_rec phCont recCont (hrip ▸ pc)
          (writePostErr_of_sameView v stkEq pc st)
      · exact dead.elim
  | writePostOk plain fb n solo noChild f_phase f_rec phCont recCont plainSize fbLt nPos nLe rbx r12
      mem file monPost pc st =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_writePostOk inv invU step (selected_of_solo solo) noChildU phCont recCont plainSize fbLt nPos nLe
        rbx r12 mem file monPost pc st
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, hmf, fileU⟩ := file.of_solo_nonrun mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
      have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
      have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
        (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
      have monPostU : if fb + n = chunkSize p.j ∧ p.j + 1 < chunkCount
          then (monAt installed (h ++ [e])).session.phase = .weights p.kw p.keys (p.j + 1)
          else WeightsMonActive p plain (fb + n) (h ++ [e]) := by
        by_cases hcond : fb + n = chunkSize p.j ∧ p.j + 1 < chunkCount
        · rw [if_pos hcond] at monPost ⊢
          rw [hms]; exact monPost
        · simp only [hcond, ↓reduceIte] at monPost ⊢
          exact monPost.of_eq hms hmf
      exact .writePostOk plain fb n (v.solo solo) noChildU f_phase f_rec phCont recCont plainSize fbLt nPos nLe
        ((hreg .rbx).trans rbx) ((hreg .r12).trans r12) (mem.of_sameView v)
        fileU monPostU (hrip ▸ pc)
        (writePostOk_of_sameView v stkEq pc st)
  | afterWriteNotLast j solo noChild f_phase f_rec stk phCont recCont jLt rbx pc st jEq mon =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_afterWriteNotLast inv invU step (selected_of_solo solo) noChildU stk phCont recCont jLt rbx pc st
        jEq mon
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain v | dead := solo.interleaving (fun _ _ => False) (fun i eq _ => (notRun i eq).elim) step
      · have noCall : e.call = none := by
          cases d with
          | run i => exact (notRun i rfl).elim
          | reply ans => obtain ⟨t, f, ph⟩ := solo.user; rw [VM.engine_reply_user ans solo.current f ph] at step; cases step
          | resume t ans =>
            obtain ⟨t0, f0, ph0⟩ := solo.user
            rw [VM.engine_resume_notBlocked t ans (fun v0 hv0 _ _ => by
              obtain rfl := solo.only _ _ hv0; obtain rfl := Option.some.inj (hv0.symm.trans f0)
              rw [ph0]; intro h; cases h)] at step; cases step
          | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => rfl
        have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
        have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
        have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
        have hrbx : u.regValue .rbx = s.regValue .rbx := (congrArg (fun c : KernelState => c.regValue .rbx) v.cpu).trans rfl
        exact .afterWriteNotLast j (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont jLt
          (hrbx.trans rbx) (hrip ▸ pc) (afterWriteNotLast_of_sameView v pc st)
          jEq (by rw [solo_nonrun_session (h := h) mi solo notRun step]; exact mon)
      · exact dead.elim
  | afterWriteLast solo noChild f_phase f_rec phCont recCont lastChunk rbx file monPhase monFull pc st =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_afterWriteLast inv invU step (selected_of_solo solo) noChildU phCont recCont lastChunk rbx file
        monPhase monFull pc st
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain ⟨v, _, noCall, hms, hmf, fileU⟩ := file.of_solo_nonrun mi solo notRun step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
      have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
      have hrbx : u.regValue .rbx = s.regValue .rbx := (congrArg (fun c : KernelState => c.regValue .rbx) v.cpu).trans rfl
      exact .afterWriteLast (v.solo solo) noChildU f_phase f_rec phCont recCont lastChunk (hrbx.trans rbx)
        fileU (by rw [hms]; exact monPhase) (hmf.trans monFull)
        (hrip ▸ pc) (afterWriteLast_of_sameView v stkEq pc st)
  | closePending noChild f_cl f_phase f_rec stk phCont recCont lastChunk task entry curS found phaseS
      setupS procReady domNone fromIssue nr3 arg1 ctxRsp slotBytes file monPhase monFull =>
    by_cases isReply : ∃ answers, d = .reply answers
    · obtain ⟨answers, rfl⟩ := isReply
      obtain ⟨c, hCall, cPid, cNr, cArgs⟩ := pending_reply_call_facts curS found phaseS
      have hNr3 : c.nr = 3 := by rw [cNr, nr3]; decide
      have noChildU : outstandingChild (h ++ [e]) = none :=
        outstanding_snoc_write_or_close noChild hCall (.inr hNr3)
      have hGateSite : gateSite h s (.reply answers) = .weights := by
        have hact : actor s (.reply answers) = some pid1 := by simp [actor, curS]
        simpa [gateSite, hact] using atSite
      obtain ⟨_, _, _, hfd, _, _, _⟩ := file
      have ⟨_, _, uSel, uRIP, uGB, uOther⟩ := weights_close_reply_post_at inv mi miU step hGateSite
        hCall cPid hNr3 found phaseS setupS procReady fromIssue p.fdBound (cArgs.symm ▸ arg1)
        hfd p.target7 lastChunk monPhase monFull
      have stkU : callStack (h ++ [e]) = f_cl :: f_phase :: f_rec :: base := by
        rw [callStack_snoc, stackChange_of_nonrun (fun i h => by cases h)]; exact stk
      have uSlot : memLoad u.external 0x4479c8 64 = 0x4032b2 :=
        memLoad_of_gateBytes invU.endpoint.refined.machine uSel (by decide) (by decide) (by decide)
          (fun k hk => (uGB _).trans (slotBytes k hk))
      exact .closePost (solo_of_selected invU uSel noChildU) noChildU f_cl f_phase f_rec stkU phCont recCont
        uRIP ((uOther .rsp (by decide) (by decide) (by decide)).trans ctxRsp) uSlot
    · have nonreply : ∀ ans, d ≠ .reply ans := fun ans eq => isReply ⟨ans, eq⟩
      obtain ⟨uCur, uFound, uSetup, uReady, uDom, _, noCall, uGB, _, _, _, hms, hmf, fileU⟩ :=
        file.of_pending_nonreply mi curS found phaseS setupS procReady domNone nonreply step
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
      have notRun : ∀ i, d ≠ .run i := by
        intro i eq; subst eq
        have hnot : s.external.userExecution? pid1 = none := by
          cases hu : s.external.userExecution? pid1 with
          | none => rfl
          | some ue =>
            have h1 := TaskAt.lookup ue.toTaskAt; rw [found] at h1; cases Option.some.inj h1
            have h2 := ue.user; rw [phaseS] at h2; cases h2
        simp [Engine.step, curS, hnot] at step
      have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
      exact .closePending noChildU f_cl f_phase f_rec (stkEq.trans stk) phCont recCont lastChunk
        task entry uCur uFound phaseS uSetup uReady uDom fromIssue nr3 arg1 ctxRsp
        (fun k hk => (uGB _).trans (slotBytes k hk))
        fileU (by rw [hms]; exact monPhase) (hmf.trans monFull)
  | closePost solo noChild f_cl f_phase f_rec stk phCont recCont pc rsp slot =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      obtain ⟨_, selU, ripU, _, _, _, stkU⟩ :=
        weights_ret_regs (retPC := 0x400234) (by decide) inv.endpoint.refined.machine (selected_of_solo solo) pc step
      have ripEq : u.RIP = 0x4032b2 := ripU.trans (by rw [rsp]; exact slot)
      exact .phaseDone (solo_of_selected invU selU noChildU) noChildU f_phase f_rec
        (by rw [stkU, stk]; rfl) phCont recCont (by rw [ripEq]; decide)
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain v | dead := solo.interleaving (fun _ _ => False) (fun i eq _ => (notRun i eq).elim) step
      · have noCall : e.call = none := by
          cases d with
          | run i => exact (notRun i rfl).elim
          | reply ans => obtain ⟨t, f, ph⟩ := solo.user; rw [VM.engine_reply_user ans solo.current f ph] at step; cases step
          | resume t ans =>
            obtain ⟨t0, f0, ph0⟩ := solo.user
            rw [VM.engine_resume_notBlocked t ans (fun v0 hv0 _ _ => by
              obtain rfl := solo.only _ _ hv0; obtain rfl := Option.some.inj (hv0.symm.trans f0)
              rw [ph0]; intro h; cases h)] at step; cases step
          | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => rfl
        have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
        have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
        have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
        have hrsp : u.regValue .rsp = s.regValue .rsp := (congrArg (fun c : KernelState => c.regValue .rsp) v.cpu).trans rfl
        exact .closePost (v.solo solo) noChildU f_cl f_phase f_rec (stkEq.trans stk) phCont recCont
          (hrip.trans pc) (hrsp.trans rsp) ((memLoad_of_sameView v 0x4479c8 64).trans slot)
      · exact dead.elim
  | phaseDone solo noChild f_phase f_rec stk phCont recCont pc =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_phaseDone liveFrames retAligned inv invU step notStop (selected_of_solo solo) noChildU stk phCont recCont pc
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain v | dead := solo.interleaving (fun _ _ => False) (fun i eq _ => (notRun i eq).elim) step
      · have noCall : e.call = none := by
          cases d with
          | run i => exact (notRun i rfl).elim
          | reply ans => obtain ⟨t, f, ph⟩ := solo.user; rw [VM.engine_reply_user ans solo.current f ph] at step; cases step
          | resume t ans =>
            obtain ⟨t0, f0, ph0⟩ := solo.user
            rw [VM.engine_resume_notBlocked t ans (fun v0 hv0 _ _ => by
              obtain rfl := solo.only _ _ hv0; obtain rfl := Option.some.inj (hv0.symm.trans f0)
              rw [ph0]; intro h; cases h)] at step; cases step
          | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => rfl
        have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
        have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
        have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
        exact .phaseDone (v.solo solo) noChildU f_phase f_rec (stkEq.trans stk) phCont recCont (hrip ▸ pc)
      · exact dead.elim
  | recordDone solo noChild f_rec stk recCont pc =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_recordDone liveFrames retAligned inv invU step notStop (selected_of_solo solo) noChildU stk recCont pc
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain v | dead := solo.interleaving (fun _ _ => False) (fun i eq _ => (notRun i eq).elim) step
      · have noCall : e.call = none := by
          cases d with
          | run i => exact (notRun i rfl).elim
          | reply ans => obtain ⟨t, f, ph⟩ := solo.user; rw [VM.engine_reply_user ans solo.current f ph] at step; cases step
          | resume t ans =>
            obtain ⟨t0, f0, ph0⟩ := solo.user
            rw [VM.engine_resume_notBlocked t ans (fun v0 hv0 _ _ => by
              obtain rfl := solo.only _ _ hv0; obtain rfl := Option.some.inj (hv0.symm.trans f0)
              rw [ph0]; intro h; cases h)] at step; cases step
          | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => rfl
        have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
        have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
        have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
        exact .recordDone (v.solo solo) noChildU f_rec (stkEq.trans stk) recCont (hrip ▸ pc)
      · exact dead.elim
  | wipe solo noChild f_wipe f_rec stk wipeCont recCont pc =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      exact step_wipe liveFrames retAligned inv invU step notStop (selected_of_solo solo) noChildU stk wipeCont recCont pc
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain v | dead := solo.interleaving (fun _ _ => False) (fun i eq _ => (notRun i eq).elim) step
      · have noCall : e.call = none := by
          cases d with
          | run i => exact (notRun i rfl).elim
          | reply ans => obtain ⟨t, f, ph⟩ := solo.user; rw [VM.engine_reply_user ans solo.current f ph] at step; cases step
          | resume t ans =>
            obtain ⟨t0, f0, ph0⟩ := solo.user
            rw [VM.engine_resume_notBlocked t ans (fun v0 hv0 _ _ => by
              obtain rfl := solo.only _ _ hv0; obtain rfl := Option.some.inj (hv0.symm.trans f0)
              rw [ph0]; intro h; cases h)] at step; cases step
          | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => rfl
        have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
        have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
        have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
        exact .wipe (v.solo solo) noChildU f_wipe f_rec (stkEq.trans stk) wipeCont recCont (hrip ▸ pc)
      · exact dead.elim
  | mainDone solo noChild stk pc =>
    by_cases isRun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := isRun
      have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e rfl).trans noChild
      obtain ⟨selU, inR, keep⟩ :=
        exit_region_step mainDone_table_ok inv.endpoint.refined.machine (selected_of_solo solo) pc (by simp) step notStop
      exact .mainDone (solo_of_selected invU selU noChildU) noChildU (by rw [callStack_snoc, keep]; exact stk) inR
    · have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
      obtain v | dead := solo.interleaving (fun _ _ => False) (fun i eq _ => (notRun i eq).elim) step
      · have noCall : e.call = none := by
          cases d with
          | run i => exact (notRun i rfl).elim
          | reply ans => obtain ⟨t, f, ph⟩ := solo.user; rw [VM.engine_reply_user ans solo.current f ph] at step; cases step
          | resume t ans =>
            obtain ⟨t0, f0, ph0⟩ := solo.user
            rw [VM.engine_resume_notBlocked t ans (fun v0 hv0 _ _ => by
              obtain rfl := solo.only _ _ hv0; obtain rfl := Option.some.inj (hv0.symm.trans f0)
              rw [ph0]; intro h; cases h)] at step; cases step
          | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => rfl
        have noChildU : outstandingChild (h ++ [e]) = none := (outstanding_snoc_noCall h e noCall).trans noChild
        have stkEq : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, stackChange_of_nonrun notRun]; rfl
        have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
        exact .mainDone (v.solo solo) noChildU (stkEq.trans stk) (hrip ▸ pc)
      · exact dead.elim

private theorem soloWeightsInv_step
    (machineStep : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (machine : ReachedMachineInv) (auth : Crypto.AtCall Crypto.openOp)
    {p base h s w d u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (atSite : siteAt h s = .weights)
    (step : Engine.step P s d = .next u es) (notStop : enterSite u = none)
    (cur : SoloWeightsInv p base h s) :
    SoloWeightsInv p base (h ++ [⟨s, d, u, es⟩]) u :=
  soloWeightsInv_step_at (liveFrames inv) (retAligned inv) (machine inv)
    (machineStep inv (machine inv) step) (auth.onHistory h) inv invU atSite step notStop cur

private theorem soloWeightsInv_path
    (machineStep : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (machine : ReachedMachineInv) (auth : Crypto.AtCall Crypto.openOp)
    {p base front steps s w}
    (inv : Invariant installed (front ++ steps) s w)
    (foldW : front.foldl (fun site e => (enterSite e.before).getD site) .boot = .weights)
    (clear : ∀ e ∈ steps, enterSite e.before = none) (endClear : enterSite s = none)
    (a : KernelState) (path : DispatcherPath a steps s)
    (startInv : SoloWeightsInv p base front a) :
    SoloWeightsInv p base (front ++ steps) s := by
  induction path generalizing front with
  | nil => simpa using startInv
  | @cons a d u es tail b step _ rest ih =>
    let e : Edge := ⟨a, d, u, es⟩
    obtain ⟨_, invA⟩ := inv_step_source inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    obtain ⟨_, invU⟩ := archive_step inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    have aClear : enterSite a = none := clear e List.mem_cons_self
    have clearTail : ∀ x ∈ tail, enterSite x.before = none :=
      fun x mem => clear x (List.mem_cons_of_mem _ mem)
    have uClear : enterSite u = none := by
      cases rest with
      | nil => exact endClear
      | cons => exact clearTail _ List.mem_cons_self
    have atSiteA : siteAt front a = .weights := by simp [siteAt, aClear, foldW]
    have nextInv := soloWeightsInv_step machineStep liveFrames retAligned machine auth
      invA invU atSiteA step uClear startInv
    have foldU : (front ++ [e]).foldl (fun site e => (enterSite e.before).getD site) .boot = .weights := by
      simp [List.foldl_append, foldW, e, aClear]
    simpa [e, List.append_assoc] using ih (front := front ++ [e]) (by simpa [e, List.append_assoc] using inv)
      foldU clearTail endClear nextInv

end WeightsRegion

/-! ### Assembled `SiteEmission MachineInv .weights` -/

private theorem siteWeights_of_end
    (machineStep : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    {p base h s w d u es c}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (atSite : gateSite h s d = .weights) (step : Engine.step P s d = .next u es)
    (hCall : (Edge.mk s d u es).call = some c) (scrubNone : Control.scrubContext s = none)
    (atEnd : SoloWeightsInv p base h s) :
    GatePost .weights h s w d := by
  have absurdSolo : ∀ solo : Solo pid1 s, False := fun solo => by
    have sel := selected_of_solo solo
    have someCtx := Control.activeContext sel.1 sel.2
    rw [scrubNone] at someCtx; cases someCtx
  cases atEnd with
  | prologue solo => exact (absurdSolo solo).elim
  | preCrypto solo => exact (absurdSolo solo).elim
  | crypto solo => exact (absurdSolo solo).elim
  | postCryptoFail solo => exact (absurdSolo solo).elim
  | postCryptoOk _ solo => exact (absurdSolo solo).elim
  | header _ solo => exact (absurdSolo solo).elim
  | writeLoop _ _ solo => exact (absurdSolo solo).elim
  | writePostErr solo => exact (absurdSolo solo).elim
  | writePostOk _ _ _ solo => exact (absurdSolo solo).elim
  | afterWriteNotLast _ solo => exact (absurdSolo solo).elim
  | afterWriteLast solo => exact (absurdSolo solo).elim
  | closePost solo => exact (absurdSolo solo).elim
  | phaseDone solo => exact (absurdSolo solo).elim
  | recordDone solo => exact (absurdSolo solo).elim
  | wipe solo => exact (absurdSolo solo).elim
  | mainDone solo => exact (absurdSolo solo).elim
  | writePending plain fb _ _ _ _ _ _ _ plainSize fbLt task entry curS found phaseS setupS
      procReady domNone fromIssue nr1 arg1 arg2 arg3 _ _ _ _ _ _ _ plainAt _ file mon =>
    cases d with
    | run _ | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => simp [Edge.call] at hCall
    | resume tid ans =>
      exfalso
      rw [VM.engine_resume_notBlocked tid ans (fun v hv _ _ => by
        obtain rfl := domNone.onlyTask tid v hv
        obtain rfl := Option.some.inj (hv.symm.trans found)
        rw [phaseS]; intro h; cases h)] at step
      cases step
    | reply answers =>
      obtain ⟨c', hCall', cPid', cNr', cArgs'⟩ := pending_reply_call_facts curS found phaseS
      obtain rfl := Option.some.inj (hCall.symm.trans hCall')
      obtain ⟨md, sz, ps, hfd, hmd, hfw, hst⟩ := file
      exact (weights_write_reply_post machineStep inv mi step atSite hCall cPid'
        (by rw [cNr', nr1]; decide) found phaseS setupS procReady fromIssue domNone
        p.jBound plainSize fbLt p.fdBound (cArgs'.symm ▸ arg1) (cArgs'.symm ▸ arg2)
        (cArgs'.symm ▸ arg3) hfd p.target7 p.writable rfl hmd hfw hst
        plainAt mon.phase mon.actBack mon.fileBytes).1
  | closePending _ _ _ _ _ _ _ lastChunk task entry curS found phaseS setupS procReady
      domNone fromIssue nr3 arg1 _ _ file monPhase monFull =>
    cases d with
    | run _ | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => simp [Edge.call] at hCall
    | resume tid ans =>
      exfalso
      rw [VM.engine_resume_notBlocked tid ans (fun v hv _ _ => by
        obtain rfl := domNone.onlyTask tid v hv
        obtain rfl := Option.some.inj (hv.symm.trans found)
        rw [phaseS]; intro h; cases h)] at step
      cases step
    | reply answers =>
      obtain ⟨c', hCall', cPid', cNr', cArgs'⟩ := pending_reply_call_facts curS found phaseS
      obtain rfl := Option.some.inj (hCall.symm.trans hCall')
      obtain ⟨_, _, _, hfd, _, _, _⟩ := file
      exact (weights_close_reply_post machineStep inv mi step atSite hCall cPid'
        (by rw [cNr', nr3]; decide) found phaseS setupS procReady fromIssue p.fdBound
        (cArgs'.symm ▸ arg1) hfd p.target7 lastChunk monPhase monFull).1

private theorem siteWeights_start (weightsEntry : WeightsEntry)
    {pre : List Edge} {s0 : KernelState} {prior : Cursor}
    (invPre : Invariant installed pre s0 prior)
    (gu : gateUser s0) (pc0 : s0.RIP = 0x400da8)
    (hChild : outstandingChild pre = none) :
    ∃ p, SoloWeightsInv p (callStack pre) pre s0 := by
  obtain ⟨kw, keys, j, chunk, fd, opened0, md, sz, ps, kwSz, jBnd, cSz, r14Eq, rspLo,
    kwAt, chunkAt, jAt, fdBnd, fdMem, fdOpen, tgt7, wr7, off0, mdFound, fw, stor, mon⟩ :=
    weightsEntry invPre gu pc0
  let wp : WeightsParams := ⟨kw, keys, j, chunk, fd, opened0, kwSz, jBnd, cSz, fdBnd, tgt7, wr7, off0⟩
  have hOpenEq : {opened0 with offset := j * chunkSize 0 + 0} = opened0 := by
    cases opened0 with
    | mk target offset rights =>
      simp only at off0 ⊢
      rw [Nat.add_zero, ← off0]
  have fdOpen0 : descriptorFile? s0 pid1 wp.fd = some {wp.opened0 with offset := wp.j * chunkSize 0 + 0} := by
    change descriptorFile? s0 pid1 fd = some {opened0 with offset := j * chunkSize 0 + 0}
    rw [hOpenEq]; exact fdOpen
  exact ⟨wp, .prologue (solo_of_selected invPre gu hChild) hChild ⟨kwAt, chunkAt, jAt, fdMem⟩
    ⟨md, sz, ps, fdOpen0, mdFound, fw, stor⟩ mon (pc0 ▸ List.mem_cons_self)
    (by rw [PrologueState, pc0]; exact ⟨rfl, rspLo, r14Eq⟩)⟩

/-- The full `SiteEmission MachineInv .weights` obligation. -/
theorem siteWeightsEmission
    (notExec : Pid1NotExec)
    (machineStep : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    (weightsEntry : WeightsEntry) (auth : Crypto.AtCall Crypto.openOp) :
    SiteEmission MachineInv .weights := by
  intro h s w d u es inv mi network turn atSite step emitting
  cases hCall : (Edge.mk s d u es).call with
  | none =>
    rcases site_census_of_not_exec (by decide) notExec inv mi network turn atSite step hCall with silent | edge
    · exact (not_emitting_of_census (by decide) atSite step hCall silent emitting).elim
    · exact notifyPost_machineInv inv mi atSite (by decide) edge step
  | some c =>
    have pid : c.tid = pid1 := by
      have acting : actor s d = some c.tid := Files.actor_of_call hCall
      unfold gateSite at atSite; rw [acting] at atSite
      exact Classical.byContradiction fun other => by
        have ne : (c.tid != pid1) = true := by simpa using other
        simp only [ne, ↓reduceIte] at atSite; cases atSite
    have scrubNone : Control.scrubContext s = none := scrub_none_of_call hCall pid
    have actPid : actor s d = some pid1 := (Files.actor_of_call hCall).trans (congrArg some pid)
    have siteEq : siteAt h s = .weights := by simpa [gateSite, actPid] using atSite
    rcases weights_site_origin inv siteEq with mark | ⟨pre, first, tail, prior, hEq, invPre, mark, endClear, tailClear⟩
    · obtain ⟨gu, _⟩ := weights_marker_pc mark
      have someCtx := Control.activeContext gu.1 gu.2
      rw [scrubNone] at someCtx; cases someCtx
    · subst hEq
      obtain ⟨gu, pc0⟩ := weights_marker_pc mark
      obtain ⟨stepFirst, pathTail⟩ := last_segment (e := first) inv.reached
      cases hChild : outstandingChild pre with
      | some tid =>
        exact (no_child_at_weights_origin visibleKept machine inv hChild (fun s0 p => by
          have eqS0 : s0 = first.before := by cases p; rfl
          rw [eqS0]
          exact ⟨_, Control.activeContext gu.1 gu.2,
            show first.before.RIP ∈ weightsProloguePCs by rw [pc0]; exact List.mem_cons_self⟩)
          scrubNone).elim
      | none =>
        obtain ⟨_, startInv⟩ := siteWeights_start weightsEntry invPre gu pc0 hChild
        obtain ⟨_, invFirstU⟩ := archive_step inv (show pre ++ first :: tail = pre ++ first :: tail from rfl)
        have firstAfterClear : enterSite first.after = none := by
          cases pathTail with
          | nil => exact endClear
          | cons => exact tailClear _ List.mem_cons_self
        have atSiteFirst : siteAt pre first.before = .weights := by simp [siteAt, mark]
        have afterFirst := soloWeightsInv_step machineStep liveFrames retAligned machine auth
          invPre invFirstU atSiteFirst stepFirst firstAfterClear startInv
        have foldFirst : (pre ++ [first]).foldl (fun site e => (enterSite e.before).getD site) .boot = .weights := by
          simp [List.foldl_append, mark]
        have atEnd0 := soloWeightsInv_path machineStep liveFrames retAligned machine auth
          (by simpa [List.append_assoc] using inv) foldFirst tailClear endClear first.after pathTail afterFirst
        have atEnd := (by simpa [List.append_assoc] using atEnd0 :
          SoloWeightsInv _ (callStack pre) (pre ++ first :: tail) s)
        exact siteWeights_of_end machineStep inv mi atSite step hCall scrubNone atEnd

/-! ### Export for `Pid1Entries.FileAt`

The WEIGHTS arm of `Pid1Entries.WeightsFileAtRecord` reads the site's forward invariant at one
state. `weightsSiteFacts` replays the site as `siteWeightsEmission` does, with the entry fact
asked only at the entries of shorter histories (`WeightsEntryBelow`, for a level induction), and
returns what that proof uses (`WeightsSiteFacts`). -/

/-- `WeightsEntry` at the WEIGHTS entries of histories shorter than `n`, with no child
outstanding there. -/
def WeightsEntryBelow (n : Nat) : Prop :=
  ∀ {h s w}, Invariant installed h s w → h.length < n → Control.selected s → s.RIP = 0x400da8 →
    outstandingChild h = none ∧
    ∃ kw keys j chunk fd opened md sz ps,
      kw.size = 16 ∧ j < chunkCount ∧ chunk.size = chunkSize j + 16 ∧
      s.regValue .r14 = BitVec.ofNat 64 chunk.size ∧
      s.regValue .rsp = 0x44bfa0 ∧
      bytesAt s 0x4510a0 kw ∧
      bytesAt s 0x4510c0 chunk ∧
      bytesAt s 0x5510d8 (littleBytes 4 j) ∧
      fd ≤ 0x7fffffff ∧ memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 fd ∧
      descriptorFile? s pid1 fd = some opened ∧
      opened.target = .file 7 ∧ opened.Writable ∧
      opened.offset = j * chunkSize 0 ∧
      s.external.fileSystem.metadata.get? 7 = some md ∧
      VM.FileWriteInvariant s.external 7 sz ps ∧
      Files.WeightsStorage 222 s.external ∧
      (∀ plain : ByteArray, openChunk kw j chunk = some plain →
        (monAt installed h).session.phase = .writing kw keys j ∧
        (monAt installed h).session.actions.back? =
          some (.writeModel j plain (j + 1 == chunkCount)) ∧
        (monAt installed h).fileBytes = 0)

/-- The monitor is in a writing phase. -/
def WeightsWriting (h : List Edge) : Prop :=
  ∃ kw keys j, (monAt installed h).session.phase = .writing kw keys j

/-- PID 1's pending `write` of a chunk (the carrier's `writePending`). -/
def WeightsWritePending (h : List Edge) (s : KernelState) : Prop :=
  ∃ (kw : ByteArray) (keys : Keys) (j fd : Nat) (opened0 : OpenFile) (plain : ByteArray) (fb : Nat)
      (task : Task) (entry : SyscallEntry), ∃ md sz ps,
    j < chunkCount ∧ fd ≤ 0x7fffffff ∧ opened0.target = .file 7 ∧ opened0.Writable ∧
    plain.size = chunkSize j ∧ fb < chunkSize j ∧
    s.external.current = some pid1 ∧ s.external.task? pid1 = some task ∧
    task.phase = .syscall entry ∧ VM.SyscallSetup s ∧ VM.ProcessorReady s ∧
    ProcessDomain s.external none ∧
    (∃ (issueBefore : KernelState) (jIn : StepInputs), ReadyToStepAt 0 true issueBefore ∧
      issueBefore.RIP = 0x40016e ∧ entry = Syscall.entryOf (attemptState issueBefore jIn.bits)) ∧
    Engine.syscallNumber entry.context = 1 ∧
    (Engine.syscallArguments entry.context).arg1 = BitVec.ofNat 64 fd ∧
    (Engine.syscallArguments entry.context).arg2 = 0x4510c0 + BitVec.ofNat 64 fb ∧
    (Engine.syscallArguments entry.context).arg3 = BitVec.ofNat 64 (chunkSize j - fb) ∧
    (∀ k < 4, Control.gateByte s (0x5510dc + k) = some (storedByte (BitVec.ofNat 32 fd) k)) ∧
    bytesAt s 0x4510c0 plain ∧
    descriptorFile? s pid1 fd = some {opened0 with offset := j * chunkSize 0 + fb} ∧
    s.external.fileSystem.metadata.get? 7 = some md ∧ VM.FileWriteInvariant s.external 7 sz ps ∧
    Files.WeightsStorage 222 s.external ∧
    (monAt installed h).session.phase = .writing kw keys j ∧
    (monAt installed h).session.actions.back? = some (.writeModel j plain (j + 1 == chunkCount)) ∧
    (monAt installed h).fileBytes = fb

/-- PID 1's pending final `close` of the model file (the carrier's `closePending`). -/
def WeightsClosePending (h : List Edge) (s : KernelState) : Prop :=
  ∃ (kw : ByteArray) (keys : Keys) (j fd : Nat) (opened0 : OpenFile) (task : Task)
      (entry : SyscallEntry), ∃ md sz ps,
    j + 1 = chunkCount ∧ fd ≤ 0x7fffffff ∧ opened0.target = .file 7 ∧
    s.external.current = some pid1 ∧ s.external.task? pid1 = some task ∧
    task.phase = .syscall entry ∧ VM.SyscallSetup s ∧ VM.ProcessorReady s ∧
    ProcessDomain s.external none ∧
    (∃ (issueBefore : KernelState) (jIn : StepInputs), ReadyToStepAt 0 true issueBefore ∧
      issueBefore.RIP = 0x400232 ∧ entry = Syscall.entryOf (attemptState issueBefore jIn.bits)) ∧
    Engine.syscallNumber entry.context = 3 ∧
    (Engine.syscallArguments entry.context).arg1 = BitVec.ofNat 64 fd ∧
    descriptorFile? s pid1 fd = some {opened0 with offset := j * chunkSize 0 + chunkSize j} ∧
    s.external.fileSystem.metadata.get? 7 = some md ∧ VM.FileWriteInvariant s.external 7 sz ps ∧
    Files.WeightsStorage 222 s.external ∧
    (monAt installed h).session.phase = .writing kw keys j ∧
    (monAt installed h).fileBytes = chunkSize j

/-- What `Pid1Entries.FileAt` reads off the carrier at one state of the site: no child, PID 1
alone or pending in the chunk `write` or the final `close`, and the outcome of the RETs and
branches of the success path that leave it. -/
structure WeightsSiteFacts (h : List Edge) (s : KernelState) : Prop where
  noChild : outstandingChild h = none
  kind : Solo pid1 s ∨ WeightsWritePending h s ∨ WeightsClosePending h s
  writeRet : Control.selected s → s.RIP = 0x400170 →
    s.regValue .rsp = 0x4479c8 ∧ memLoad s.external 0x4479c8 64 = 0x4031ee
  eintr : Control.selected s → s.RIP = 0x4031f2 →
    condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  chunkDone : Control.selected s → s.RIP = 0x40320c →
    condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false ∨ WeightsWriting h
  notLast : Control.selected s → s.RIP = 0x403221 →
    condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true ∨ WeightsWriting h
  phaseRet : Control.selected s → s.RIP = 0x4057f5 →
    ∃ f tail, callStack h = f :: tail ∧ f.continuation = 0x400025
  recordRet : Control.selected s → s.RIP = 0x400046 →
    ∃ f tail, callStack h = f :: tail ∧ f.continuation = 0x400dc3
  wipeRet : Control.selected s → s.RIP = 0x400082 →
    ∃ f tail, callStack h = f :: tail ∧ f.continuation = 0x400043

private theorem export_range {x : BitVec 64} {l : List (BitVec 64)} {lo hi : Nat} (mem : x ∈ l)
    (ok : (l.all fun y => decide (lo ≤ y.toNat) && decide (y.toNat < hi)) = true) :
    lo ≤ x.toNat ∧ x.toNat < hi := by
  have one := List.all_eq_true.mp ok x mem
  simpa using one

private theorem export_header_rip {base f_phase f_rec h s}
    (hs : HeaderState base f_phase f_rec h s) :
    (0x40312d ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x4031c6) ∨
      (0x4066d0 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x406990) := by
  cases hs with
  | setup _ _ _ _ _ _ pc => exact .inl (export_range pc (by decide))
  | memsetPre _ _ _ _ _ _ _ _ _ pc => exact .inr (export_range pc (by decide))
  | memsetAlign _ _ _ _ _ _ _ _ _ _ pc => exact .inr (by rw [pc]; decide)
  | memsetWords _ _ _ _ _ _ _ _ pc => rcases pc with pc | pc <;> exact .inr (by rw [pc]; decide)
  | memsetPost _ _ _ _ _ _ _ _ pc => exact .inr (export_range pc (by decide))
  | fillHeader _ _ _ _ _ _ pc => exact .inl (export_range pc (by decide))
  | memcmpPre _ _ _ pc => exact .inr (export_range pc (by decide))
  | memcmpLoop _ _ _ _ _ _ _ _ _ _ _ _ _ pc => exact .inr (export_range pc (by decide))
  | memcmpTail _ _ _ _ _ _ pc => exact .inr (export_range pc (by decide))
  | cmpBytes _ _ _ _ _ _ _ _ pc => exact .inr (export_range pc (by decide))
  | memcmpMismatch _ _ _ _ pc => exact .inr (export_range pc (by decide))
  | memcmpEpilogue _ _ _ _ _ _ pc => exact .inr (export_range pc (by decide))
  | postMemcmp _ _ _ _ pc => rcases pc with pc | pc <;> exact .inl (by rw [pc]; decide)

section WeightsExport

attribute [local instance] instWeightsControlBindings

set_option maxRecDepth 32768 in
private theorem weightsSiteFacts_of {p base h s} (cur : SoloWeightsInv p base h s) :
    WeightsSiteFacts h s := by
  have hidden {task : Task} {entry : SyscallEntry} (found : s.external.task? pid1 = some task)
      (phaseS : task.phase = .syscall entry) (sel : Control.selected s) : False := by
    have user := sel.2
    rw [found] at user
    simp [phaseS, Task.Phase.isUser] at user
  have toNat {x : BitVec 64} (e : s.RIP = x) : s.RIP.toNat = x.toNat := by rw [e]
  cases cur with
  | prologue solo noChild mem file mon pc st =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ e; rw [e] at pc; exact absurd pc (by decide))
  | preCrypto solo noChild f_phase f_rec stk phCont recCont rbx rsp mem file mon pc st =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ e; rw [e] at pc; exact absurd pc (by decide))
  | crypto solo noChild f_crypto f_phase f_rec stk phCont recCont preHist postHist callE histEq
      callInfo callPC callAfterRIP callAfterSel callRbx callR14 callR15 callR8 callR9 callRspBefore
      callRspAfter callArgs inside c r n path live jAt fdMem file mon =>
    have notReached : ReleasePC.reached s.RIP.toNat = false := by
      have form := c.cert.covered live solo.current
      obtain ⟨_, site, _⟩ := c.formBytes form
      exact crypto_site_not_reached ((c.active live solo.current).1.rip ▸ site)
    have refute {x : BitVec 64} (reached : ReleasePC.reached x.toNat = true) (e : s.RIP = x) :
        False := by
      rw [toNat e] at notReached
      exact nomatch reached.symm.trans notReached
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ e; exact (refute (by decide +kernel) e).elim)
  | postCryptoFail solo noChild f_phase f_rec stk phCont recCont pc raxNz zfFalse =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ e; rw [e] at pc; exact absurd pc (by decide))
  | postCryptoOk plain solo noChild f_phase f_rec stk phCont recCont gcmOk plainSize rbx r14 rsp
      mem file mon pc st =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ e; rw [e] at pc; exact absurd pc (by decide))
  | header plain solo noChild f_phase f_rec phCont recCont jZero gcmOk plainSize mem file mon hs =>
    have range := export_header_rip hs
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ e; rw [toNat e] at range; exact absurd range (by decide))
  | writeLoop plain fb solo noChild f_phase f_rec phCont recCont plainSize fbLt rbx r14 r15 mem
      file mon pc st =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ e; rw [e] at pc; exact absurd pc (by decide))
  | writePending plain fb noChild f_wr f_phase f_rec stk phCont recCont plainSize fbLt task entry
      curS found phaseS setupS procReady domNone fromIssue nr1 arg1 arg2 arg3 ctxRbx ctxR12 ctxR14
      ctxR15 ctxRsp slotBytes fdBytes plainAt jAt file mon =>
    obtain ⟨md, sz, ps, hfd, hmd, hfw, hst⟩ := file
    refine ⟨noChild, .inr (.inl ⟨p.kw, p.keys, p.j, p.fd, p.opened0, plain, fb, task, entry, md, sz,
      ps, p.jBound, p.fdBound, p.target7, p.writable, plainSize, fbLt, curS, found, phaseS, setupS,
      procReady, domNone, fromIssue, nr1, arg1, arg2, arg3, fdBytes, plainAt, hfd, hmd, hfw, hst,
      mon.phase, mon.actBack, mon.fileBytes⟩), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro sel _; exact (hidden found phaseS sel).elim)
  | writePostErr solo noChild f_phase f_rec phCont recCont pc st =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ e
      rw [WritePostErrState, toNat e] at st
      exact ⟨st.2.1, st.2.2.1⟩
    · intro _ e
      rw [WritePostErrState, toNat e] at st
      exact st.2.2
    all_goals (intro _ e; rw [e] at pc; exact absurd pc (by decide))
  | writePostOk plain fb n solo noChild f_phase f_rec phCont recCont plainSize fbLt nPos nLe rbx
      r12 mem file monPost pc st =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ e
      rw [WritePostOkState, toNat e] at st
      exact ⟨st.2.1, st.2.2.1⟩
    · intro _ e
      rw [WritePostOkState, toNat e] at st
      exact st.2.2.2.2.2
    · intro _ e
      rw [WritePostOkState, toNat e] at st
      by_cases more : fb + n < chunkSize p.j
      · have notDone : ¬ (fb + n = chunkSize p.j ∧ p.j + 1 < chunkCount) := fun d => by omega
        rw [if_neg notDone] at monPost
        exact .inr ⟨p.kw, p.keys, p.j, monPost.phase⟩
      · exact .inl (st.2.2.2.2.trans (decide_eq_false more))
    all_goals (intro _ e; rw [e] at pc; exact absurd pc (by decide))
  | afterWriteNotLast j solo noChild f_phase f_rec stk phCont recCont jLt rbx pc st =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try (intro _ e; rw [e] at pc; exact absurd pc (by decide))
    intro _ e
    rw [AfterWriteNotLastState, toNat e] at st
    exact .inl st.1
  | afterWriteLast solo noChild f_phase f_rec phCont recCont lastChunk rbx file monPhase monFull
      pc st =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try (intro _ e; rw [e] at pc; exact absurd pc (by decide))
    exact fun _ _ => .inr ⟨p.kw, p.keys, p.j, monPhase⟩
  | closePending noChild f_cl f_phase f_rec stk phCont recCont lastChunk task entry curS found
      phaseS setupS procReady domNone fromIssue nr3 arg1 ctxRsp slotBytes file monPhase monFull =>
    obtain ⟨md, sz, ps, hfd, hmd, hfw, hst⟩ := file
    refine ⟨noChild, .inr (.inr ⟨p.kw, p.keys, p.j, p.fd, p.opened0, task, entry, md, sz, ps,
      lastChunk, p.fdBound, p.target7, curS, found, phaseS, setupS, procReady, domNone, fromIssue,
      nr3, arg1, hfd, hmd, hfw, hst, monPhase, monFull⟩), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro sel _; exact (hidden found phaseS sel).elim)
  | closePost solo noChild f_cl f_phase f_rec stk phCont recCont pc rsp slot =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ e; rw [e] at pc; exact absurd pc (by decide))
  | phaseDone solo noChild f_phase f_rec stk phCont recCont pc =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try (intro _ e; rw [e] at pc; exact absurd pc (by decide))
    exact fun _ _ => ⟨f_phase, f_rec :: base, stk, phCont⟩
  | recordDone solo noChild f_rec stk recCont pc =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try (intro _ e; rw [e] at pc; exact absurd pc (by decide))
    exact fun _ _ => ⟨f_rec, base, stk, recCont⟩
  | wipe solo noChild f_wipe f_rec stk wipeCont recCont pc =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try (intro _ e; rw [e] at pc; exact absurd pc (by decide))
    exact fun _ _ => ⟨f_wipe, f_rec :: base, stk, wipeCont⟩
  | mainDone solo noChild stk pc =>
    refine ⟨noChild, .inl solo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ e; rw [e] at pc; exact absurd pc (by decide))

/-- At the not-last exit (`jne 0x402bd8` at 0x403221, taken), the carrier is past the chunk's last
write, and the monitor is in the next chunk's WEIGHTS phase. -/
private theorem soloWeightsInv_notLast {p base h s w i u es} (inv : Invariant installed h s w)
    (cur : SoloWeightsInv p base h s) (sel : Control.selected s) (pc0 : s.RIP = 0x403221)
    (step : Engine.step P s (.run i) = .next u es) (taken : u.RIP = 0x402bd8) :
    p.j + 1 < chunkCount ∧ (monAt installed h).session.phase = .weights p.kw p.keys (p.j + 1) ∧
      bytesAt s 0x5510d8 (littleBytes 4 (p.j + 1)) := by
  have hidden {task : Task} {entry : SyscallEntry} (found : s.external.task? pid1 = some task)
      (phaseS : task.phase = .syscall entry) (sel : Control.selected s) : False := by
    have user := sel.2
    rw [found] at user
    simp [phaseS, Task.Phase.isUser] at user
  cases cur with
  | prologue solo noChild mem file mon pc st =>
    rw [pc0] at pc
    exact absurd pc (by decide)
  | preCrypto solo noChild f_phase f_rec stk phCont recCont rbx rsp mem file mon pc st =>
    rw [pc0] at pc
    exact absurd pc (by decide)
  | crypto solo noChild f_crypto f_phase f_rec stk phCont recCont preHist postHist callE histEq
      callInfo callPC callAfterRIP callAfterSel callRbx callR14 callR15 callR8 callR9 callRspBefore
      callRspAfter callArgs inside c r n path live jAt fdMem file mon =>
    have notReached : ReleasePC.reached s.RIP.toNat = false := by
      have form := c.cert.covered live solo.current
      obtain ⟨_, site, _⟩ := c.formBytes form
      exact crypto_site_not_reached ((c.active live solo.current).1.rip ▸ site)
    rw [pc0] at notReached
    exact nomatch (by decide +kernel : ReleasePC.reached (0x403221 : BitVec 64).toNat = true).symm.trans notReached
  | postCryptoFail solo noChild f_phase f_rec stk phCont recCont pc raxNz zfFalse =>
    rw [pc0] at pc
    exact absurd pc (by decide)
  | postCryptoOk plain solo noChild f_phase f_rec stk phCont recCont gcmOk plainSize rbx r14 rsp
      mem file mon pc st =>
    rw [pc0] at pc
    exact absurd pc (by decide)
  | header plain solo noChild f_phase f_rec phCont recCont jZero gcmOk plainSize mem file mon hs =>
    have range := export_header_rip hs
    rw [pc0] at range
    exact absurd range (by decide)
  | writeLoop plain fb solo noChild f_phase f_rec phCont recCont plainSize fbLt rbx r14 r15 mem
      file mon pc st =>
    rw [pc0] at pc
    exact absurd pc (by decide)
  | writePending plain fb noChild f_wr f_phase f_rec stk phCont recCont plainSize fbLt task entry
      curS found phaseS setupS procReady domNone fromIssue nr1 arg1 arg2 arg3 ctxRbx ctxR12 ctxR14
      ctxR15 ctxRsp slotBytes fdBytes plainAt jAt file mon =>
    exact (hidden found phaseS sel).elim
  | writePostErr solo noChild f_phase f_rec phCont recCont pc st =>
    rw [pc0] at pc
    exact absurd pc (by decide)
  | writePostOk plain fb n solo noChild f_phase f_rec phCont recCont plainSize fbLt nPos nLe rbx
      r12 mem file monPost pc st =>
    rw [pc0] at pc
    exact absurd pc (by decide)
  | afterWriteNotLast j solo noChild f_phase f_rec stk phCont recCont jLt rbx pc st jEq mon =>
    subst jEq
    rw [AfterWriteNotLastState, pc0] at st
    exact ⟨jLt, mon, st.2⟩
  | afterWriteLast solo noChild f_phase f_rec phCont recCont lastChunk rbx file monPhase monFull
      pc st =>
    exfalso
    rw [AfterWriteLastState, pc0] at st
    obtain ⟨_, _, _, _, dest⟩ := weights_jcc_exact (pc := 0x403221) (f := .jcc32 5 0xfffff9b1)
      (by simp [weightsJumps]) inv.endpoint.refined.machine sel pc0 step
    dsimp only at dest; rw [st.2.2.1] at dest; simp only [Bool.false_eq_true, ↓reduceIte] at dest
    rw [dest] at taken
    exact absurd taken (by decide)
  | closePending noChild f_cl f_phase f_rec stk phCont recCont lastChunk task entry curS found
      phaseS setupS procReady domNone fromIssue nr3 arg1 ctxRsp slotBytes file monPhase monFull =>
    exact (hidden found phaseS sel).elim
  | closePost solo noChild f_cl f_phase f_rec stk phCont recCont pc rsp slot =>
    rw [pc0] at pc
    exact absurd pc (by decide)
  | phaseDone solo noChild f_phase f_rec stk phCont recCont pc =>
    rw [pc0] at pc
    exact absurd pc (by decide)
  | recordDone solo noChild f_rec stk recCont pc =>
    rw [pc0] at pc
    exact absurd pc (by decide)
  | wipe solo noChild f_wipe f_rec stk wipeCont recCont pc =>
    rw [pc0] at pc
    exact absurd pc (by decide)
  | mainDone solo noChild stk pc =>
    rw [pc0] at pc
    exact absurd pc (by decide)

/-- The carrier's facts at every state of the WEIGHTS site, with the entry fact asked only at
the entries of histories shorter than `n`. -/
theorem weightsSiteFacts
    (machineStep : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (machine : ReachedMachineInv) (auth : Crypto.AtCall Crypto.openOp)
    {n : Nat} (entry : WeightsEntryBelow n)
    {h s w} (inv : Invariant installed h s w) (lt : h.length < n)
    (atSite : siteAt h s = .weights) : WeightsSiteFacts h s := by
  have start : ∀ {pre : List Edge} {s0 : KernelState} {prior : Cursor},
      Invariant installed pre s0 prior → pre.length < n → gateUser s0 → s0.RIP = 0x400da8 →
      ∃ p, SoloWeightsInv p (callStack pre) pre s0 := by
    intro pre s0 prior invPre ltPre gu pc0
    obtain ⟨hChild, kw, keys, j, chunk, fd, opened0, md, sz, ps, kwSz, jBnd, cSz, r14Eq, rspLo,
      kwAt, chunkAt, jAt, fdBnd, fdMem, fdOpen, tgt7, wr7, off0, mdFound, fw, stor, mon⟩ :=
      entry invPre ltPre gu pc0
    let wp : WeightsParams := ⟨kw, keys, j, chunk, fd, opened0, kwSz, jBnd, cSz, fdBnd, tgt7, wr7, off0⟩
    have hOpenEq : {opened0 with offset := j * chunkSize 0 + 0} = opened0 := by
      cases opened0 with
      | mk target offset rights =>
        simp only at off0 ⊢
        rw [Nat.add_zero, ← off0]
    have fdOpen0 : descriptorFile? s0 pid1 wp.fd =
        some {wp.opened0 with offset := wp.j * chunkSize 0 + 0} := by
      change descriptorFile? s0 pid1 fd = some {opened0 with offset := j * chunkSize 0 + 0}
      rw [hOpenEq]; exact fdOpen
    exact ⟨wp, .prologue (solo_of_selected invPre gu hChild) hChild ⟨kwAt, chunkAt, jAt, fdMem⟩
      ⟨md, sz, ps, fdOpen0, mdFound, fw, stor⟩ mon (pc0 ▸ List.mem_cons_self)
      (by rw [PrologueState, pc0]; exact ⟨rfl, rspLo, r14Eq⟩)⟩
  rcases weights_site_origin inv atSite with
    mark | ⟨pre, first, tail, prior, hEq, invPre, mark, endClear, tailClear⟩
  · obtain ⟨gu, pc0⟩ := weights_marker_pc mark
    obtain ⟨_, start0⟩ := start inv lt gu pc0
    exact weightsSiteFacts_of start0
  · subst hEq
    obtain ⟨gu, pc0⟩ := weights_marker_pc mark
    obtain ⟨stepFirst, pathTail⟩ := last_segment (e := first) inv.reached
    have ltPre : pre.length < n := by
      simp only [List.length_append, List.length_cons] at lt
      omega
    obtain ⟨_, startInv⟩ := start invPre ltPre gu pc0
    obtain ⟨_, invFirstU⟩ :=
      archive_step inv (show pre ++ first :: tail = pre ++ first :: tail from rfl)
    have firstAfterClear : enterSite first.after = none := by
      cases pathTail with
      | nil => exact endClear
      | cons => exact tailClear _ List.mem_cons_self
    have atSiteFirst : siteAt pre first.before = .weights := by simp [siteAt, mark]
    have afterFirst := soloWeightsInv_step machineStep liveFrames retAligned machine auth
      invPre invFirstU atSiteFirst stepFirst firstAfterClear startInv
    have foldFirst : (pre ++ [first]).foldl (fun site e => (enterSite e.before).getD site) .boot =
        .weights := by
      simp [List.foldl_append, mark]
    have atEnd0 := soloWeightsInv_path machineStep liveFrames retAligned machine auth
      (by simpa [List.append_assoc] using inv) foldFirst tailClear endClear first.after pathTail
      afterFirst
    have atEnd := (by simpa [List.append_assoc] using atEnd0 :
      SoloWeightsInv _ (callStack pre) (pre ++ first :: tail) s)
    exact weightsSiteFacts_of atEnd


/-! ### The carrier from facts read only at the states satisfying `Q`

`weightsSiteFacts_on` is `weightsSiteFacts` with every global premise replaced by facts at the
states of one history that satisfy `Q` (the end state and the source of every archived edge). -/

/-- `WeightsEntryBelow n` asked only at the states satisfying `Q`. -/
def WeightsEntryOn (Q : List Edge → KernelState → Prop) (n : Nat) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Q h s → h.length < n → Control.selected s →
    s.RIP = 0x400da8 →
    outstandingChild h = none ∧
    ∃ kw keys j chunk fd opened md sz ps,
      kw.size = 16 ∧ j < chunkCount ∧ chunk.size = chunkSize j + 16 ∧
      s.regValue .r14 = BitVec.ofNat 64 chunk.size ∧
      s.regValue .rsp = 0x44bfa0 ∧
      bytesAt s 0x4510a0 kw ∧
      bytesAt s 0x4510c0 chunk ∧
      bytesAt s 0x5510d8 (littleBytes 4 j) ∧
      fd ≤ 0x7fffffff ∧ memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 fd ∧
      descriptorFile? s pid1 fd = some opened ∧
      opened.target = .file 7 ∧ opened.Writable ∧
      opened.offset = j * chunkSize 0 ∧
      s.external.fileSystem.metadata.get? 7 = some md ∧
      VM.FileWriteInvariant s.external 7 sz ps ∧
      Files.WeightsStorage 222 s.external ∧
      (∀ plain : ByteArray, openChunk kw j chunk = some plain →
        (monAt installed h).session.phase = .writing kw keys j ∧
        (monAt installed h).session.actions.back? =
          some (.writeModel j plain (j + 1 == chunkCount)) ∧
        (monAt installed h).fileBytes = 0)

/-- The facts one carrier step reads at its source state. -/
abbrev WeightsStepFacts (Q : List Edge → KernelState → Prop) : Prop :=
  ∀ {g t v}, Invariant installed g t v → Q g t →
    LiveFrames g t ∧ (Control.selected t → Census.Prov.RetAlignedAt g t) ∧ MachineInv t ∧
      Crypto.AtCallOn g Crypto.openOp

/-- The entry facts at a WEIGHTS marker state, for the chunk parameters `kw keys j`. -/
def WeightsEntryWith (h : List Edge) (s : KernelState) (kw : ByteArray) (keys : Keys) (j : Nat) : Prop :=
  outstandingChild h = none ∧
    ∃ chunk fd opened md sz ps,
      kw.size = 16 ∧ j < chunkCount ∧ chunk.size = chunkSize j + 16 ∧
      s.regValue .r14 = BitVec.ofNat 64 chunk.size ∧
      s.regValue .rsp = 0x44bfa0 ∧
      bytesAt s 0x4510a0 kw ∧
      bytesAt s 0x4510c0 chunk ∧
      bytesAt s 0x5510d8 (littleBytes 4 j) ∧
      fd ≤ 0x7fffffff ∧ memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 fd ∧
      descriptorFile? s pid1 fd = some opened ∧
      opened.target = .file 7 ∧ opened.Writable ∧
      opened.offset = j * chunkSize 0 ∧
      s.external.fileSystem.metadata.get? 7 = some md ∧
      VM.FileWriteInvariant s.external 7 sz ps ∧
      Files.WeightsStorage 222 s.external ∧
      (∀ plain : ByteArray, openChunk kw j chunk = some plain →
        (monAt installed h).session.phase = .writing kw keys j ∧
        (monAt installed h).session.actions.back? =
          some (.writeModel j plain (j + 1 == chunkCount)) ∧
        (monAt installed h).fileBytes = 0)

private theorem weightsStart_with {pre s0 prior kw keys j} (invPre : Invariant installed pre s0 prior)
    (entry : WeightsEntryWith pre s0 kw keys j) (gu : gateUser s0) (pc0 : s0.RIP = 0x400da8) :
    ∃ p : WeightsParams, p.kw = kw ∧ p.keys = keys ∧ p.j = j ∧
      SoloWeightsInv p (callStack pre) pre s0 := by
  obtain ⟨hChild, chunk, fd, opened0, md, sz, ps, kwSz, jBnd, cSz, r14Eq, rspLo,
    kwAt, chunkAt, jAt, fdBnd, fdMem, fdOpen, tgt7, wr7, off0, mdFound, fw, stor, mon⟩ := entry
  let wp : WeightsParams := ⟨kw, keys, j, chunk, fd, opened0, kwSz, jBnd, cSz, fdBnd, tgt7, wr7, off0⟩
  have hOpenEq : {opened0 with offset := j * chunkSize 0 + 0} = opened0 := by
    cases opened0 with
    | mk target offset rights =>
      simp only at off0 ⊢
      rw [Nat.add_zero, ← off0]
  have fdOpen0 : descriptorFile? s0 pid1 wp.fd =
      some {wp.opened0 with offset := wp.j * chunkSize 0 + 0} := by
    change descriptorFile? s0 pid1 fd = some {opened0 with offset := j * chunkSize 0 + 0}
    rw [hOpenEq]; exact fdOpen
  exact ⟨wp, rfl, rfl, rfl, .prologue (solo_of_selected invPre gu hChild) hChild ⟨kwAt, chunkAt, jAt, fdMem⟩
    ⟨md, sz, ps, fdOpen0, mdFound, fw, stor⟩ mon (pc0 ▸ List.mem_cons_self)
    (by rw [PrologueState, pc0]; exact ⟨rfl, rspLo, r14Eq⟩)⟩

private theorem weightsStart_on {Q : List Edge → KernelState → Prop} {n : Nat}
    (entry : WeightsEntryOn Q n) {pre s0 prior} (invPre : Invariant installed pre s0 prior)
    (q : Q pre s0) (ltPre : pre.length < n) (gu : gateUser s0) (pc0 : s0.RIP = 0x400da8) :
    ∃ p, SoloWeightsInv p (callStack pre) pre s0 := by
  obtain ⟨hChild, kw, keys, j, chunk, fd, opened0, md, sz, ps, rest⟩ := entry invPre q ltPre gu pc0
  obtain ⟨p, _, _, _, start⟩ :=
    weightsStart_with invPre ⟨hChild, chunk, fd, opened0, md, sz, ps, rest⟩ gu pc0
  exact ⟨p, start⟩

private theorem soloWeightsInv_path_on {Q : List Edge → KernelState → Prop}
    (facts : WeightsStepFacts Q) {p base front steps s w}
    (inv : Invariant installed (front ++ steps) s w) (q : Q (front ++ steps) s)
    (qPast : ∀ {pre e tail}, front ++ steps = pre ++ e :: tail → Q pre e.before)
    (foldW : front.foldl (fun site e => (enterSite e.before).getD site) .boot = .weights)
    (clear : ∀ e ∈ steps, enterSite e.before = none) (endClear : enterSite s = none)
    (a : KernelState) (path : DispatcherPath a steps s)
    (startInv : SoloWeightsInv p base front a) :
    SoloWeightsInv p base (front ++ steps) s := by
  induction path generalizing front with
  | nil => simpa using startInv
  | @cons a d u es tail b step _ rest ih =>
    let e : Edge := ⟨a, d, u, es⟩
    obtain ⟨_, invA⟩ := inv_step_source inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    obtain ⟨_, invU⟩ := archive_step inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    have qA : Q front a := qPast (show front ++ e :: tail = front ++ e :: tail from rfl)
    have qU : Q (front ++ [e]) u := by
      cases rest with
      | nil => simpa [e] using q
      | cons => exact qPast (pre := front ++ [e]) (by simp [e]; exact ⟨rfl, rfl⟩)
    have aClear : enterSite a = none := clear e List.mem_cons_self
    have clearTail : ∀ x ∈ tail, enterSite x.before = none :=
      fun x mem => clear x (List.mem_cons_of_mem _ mem)
    have uClear : enterSite u = none := by
      cases rest with
      | nil => exact endClear
      | cons => exact clearTail _ List.mem_cons_self
    have atSiteA : siteAt front a = .weights := by simp [siteAt, aClear, foldW]
    obtain ⟨lf, ra, mi, auth⟩ := facts invA qA
    have nextInv := soloWeightsInv_step_at lf ra mi (facts invU qU).2.2.1 auth
      invA invU atSiteA step uClear startInv
    have foldU : (front ++ [e]).foldl (fun site e => (enterSite e.before).getD site) .boot = .weights := by
      simp [List.foldl_append, foldW, e, aClear]
    simpa [e, List.append_assoc] using ih (front := front ++ [e])
      (by simpa [e, List.append_assoc] using inv) (by simpa [e, List.append_assoc] using q)
      (fun cut => qPast (by simpa [e, List.append_assoc] using cut)) foldU clearTail endClear nextInv

/-- From the carrier at the last WEIGHTS marker of a history to its end state. -/
private theorem soloWeightsInv_from {Q : List Edge → KernelState → Prop}
    (facts : WeightsStepFacts Q) {p pre first tail s w}
    (inv : Invariant installed (pre ++ first :: tail) s w) (q : Q (pre ++ first :: tail) s)
    (qPast : ∀ {a e b}, pre ++ first :: tail = a ++ e :: b → Q a e.before)
    (mark : enterSite first.before = some .weights) (endClear : enterSite s = none)
    (tailClear : ∀ e ∈ tail, enterSite e.before = none)
    (startInv : SoloWeightsInv p (callStack pre) pre first.before) :
    SoloWeightsInv p (callStack pre) (pre ++ first :: tail) s := by
  obtain ⟨stepFirst, pathTail⟩ := last_segment (e := first) inv.reached
  obtain ⟨_, invPre⟩ := inv_step_source inv (show pre ++ first :: tail = pre ++ first :: tail from rfl)
  have qPre : Q pre first.before := qPast rfl
  obtain ⟨_, invFirstU⟩ :=
    archive_step inv (show pre ++ first :: tail = pre ++ first :: tail from rfl)
  have firstAfterClear : enterSite first.after = none := by
    cases pathTail with
    | nil => exact endClear
    | cons => exact tailClear _ List.mem_cons_self
  have qFirstU : Q (pre ++ [first]) first.after := by
    cases pathTail with
    | nil => simpa using q
    | cons => exact qPast (a := pre ++ [first]) (by simp; exact ⟨rfl, rfl⟩)
  have atSiteFirst : siteAt pre first.before = .weights := by simp [siteAt, mark]
  obtain ⟨lf, ra, mi, auth⟩ := facts invPre qPre
  have afterFirst := soloWeightsInv_step_at lf ra mi (facts invFirstU qFirstU).2.2.1 auth
    invPre invFirstU atSiteFirst stepFirst firstAfterClear startInv
  have foldFirst : (pre ++ [first]).foldl (fun site e => (enterSite e.before).getD site) .boot =
      .weights := by
    simp [List.foldl_append, mark]
  have atEnd0 := soloWeightsInv_path_on facts
    (by simpa [List.append_assoc] using inv) (by simpa [List.append_assoc] using q)
    (fun cut => qPast (by simpa [List.append_assoc] using cut))
    foldFirst tailClear endClear first.after pathTail afterFirst
  simpa [List.append_assoc] using atEnd0

private theorem soloWeightsInv_on {Q : List Edge → KernelState → Prop}
    (facts : WeightsStepFacts Q) {n : Nat} (entry : WeightsEntryOn Q n)
    {h s w} (inv : Invariant installed h s w) (q : Q h s)
    (qPast : ∀ {pre e tail}, h = pre ++ e :: tail → Q pre e.before) (lt : h.length < n)
    (atSite : siteAt h s = .weights) : ∃ p base, SoloWeightsInv p base h s := by
  rcases weights_site_origin inv atSite with
    mark | ⟨pre, first, tail, prior, hEq, invPre, mark, endClear, tailClear⟩
  · obtain ⟨gu, pc0⟩ := weights_marker_pc mark
    obtain ⟨p, start0⟩ := weightsStart_on entry inv q lt gu pc0
    exact ⟨p, _, start0⟩
  · subst hEq
    obtain ⟨gu, pc0⟩ := weights_marker_pc mark
    have ltPre : pre.length < n := by
      simp only [List.length_append, List.length_cons] at lt
      omega
    obtain ⟨p, startInv⟩ := weightsStart_on entry invPre (qPast rfl) ltPre gu pc0
    exact ⟨p, _, soloWeightsInv_from facts inv q qPast mark endClear tailClear startInv⟩

/-- `weightsSiteFacts` from facts at the states satisfying `Q`: the end state and the source of
every archived edge of its history. -/
theorem weightsSiteFacts_on {Q : List Edge → KernelState → Prop}
    (facts : WeightsStepFacts Q) {n : Nat} (entry : WeightsEntryOn Q n)
    {h s w} (inv : Invariant installed h s w) (q : Q h s)
    (qPast : ∀ {pre e tail}, h = pre ++ e :: tail → Q pre e.before) (lt : h.length < n)
    (atSite : siteAt h s = .weights) : WeightsSiteFacts h s := by
  obtain ⟨_, _, cur⟩ := soloWeightsInv_on facts entry inv q qPast lt atSite
  exact weightsSiteFacts_of cur


/-- `weightsNotLast_with` with the chunk index: at the not-last exit the index word holds the next
chunk's index. -/
theorem weightsNotLastIndex_with {Q : List Edge → KernelState → Prop}
    (facts : WeightsStepFacts Q) {pre first tail s w i u es kw keys j}
    (inv : Invariant installed (pre ++ first :: tail) s w) (q : Q (pre ++ first :: tail) s)
    (qPast : ∀ {a e b}, pre ++ first :: tail = a ++ e :: b → Q a e.before)
    (mark : enterSite first.before = some .weights) (endClear : enterSite s = none)
    (tailClear : ∀ e ∈ tail, enterSite e.before = none)
    (entry : WeightsEntryWith pre first.before kw keys j)
    (sel : Control.selected s) (pc : s.RIP = 0x403221)
    (step : Engine.step P s (.run i) = .next u es) (taken : u.RIP = 0x402bd8) :
    j + 1 < chunkCount ∧
      (monAt installed (pre ++ first :: tail)).session.phase = .weights kw keys (j + 1) ∧
      bytesAt s 0x5510d8 (littleBytes 4 (j + 1)) := by
  obtain ⟨_, invPre⟩ := inv_step_source inv (show pre ++ first :: tail = pre ++ first :: tail from rfl)
  obtain ⟨gu, pc0⟩ := weights_marker_pc mark
  obtain ⟨p, rfl, rfl, rfl, startInv⟩ := weightsStart_with invPre entry gu pc0
  exact soloWeightsInv_notLast inv
    (soloWeightsInv_from facts inv q qPast mark endClear tailClear startInv) sel pc step taken

/-! ### No vsock output along the carrier -/

/-- A non-run step of a solo PID 1 has no events. -/
private theorem solo_nonrun_esNil {s u : KernelState} {d : Decision} {es : List Event}
    (mi : MachineInv s) (solo : Solo pid1 s) (nonrun : ∀ i, d ≠ .run i)
    (step : Engine.step P s d = .next u es) : es = [] := by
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
      rfl
    · have missing : s.external.task? tid = none := by
        cases htk : s.external.task? tid with
        | none => rfl
        | some v => exact (eq (solo.only tid v htk)).elim
      rw [VM.engine_schedule_absent missing] at step; cases step
  | network sid ev => exact network_no_events mi.sockets step

/-- A step of the carrier emits no vsock output: PID 1's own instructions emit none, and every
other step it admits (its `write` and `close` replies, and the interleaved turns) has no events. -/
private theorem soloWeightsInv_step_quiet {p base h s w d u es}
    (mi : MachineInv s) (miU : MachineInv u) (inv : Invariant installed h s w)
    (atSite : siteAt h s = .weights) (step : Engine.step P s d = .next u es)
    (cur : SoloWeightsInv p base h s) :
    es.filterMap installed.vsock.output = [] := by
  by_cases isRun : ∃ i, d = .run i
  · obtain ⟨i, rfl⟩ := isRun
    have current : s.external.current = some pid1 := by
      cases cur <;> first | exact Solo.current ‹Solo pid1 s› | assumption
    exact (Launch.pid1_run_noEmission (h := h) mi current step).1
  have notRun : ∀ i, d ≠ .run i := fun i eq => isRun ⟨i, eq⟩
  suffices esNil : es = [] by rw [esNil]; rfl
  cases cur
  case writePending plain fb noChild f_wr f_phase f_rec stk phCont recCont plainSize fbLt task entry
      curS found phaseS setupS procReady domNone fromIssue nr1 arg1 arg2 arg3 ctxRbx ctxR12 ctxR14
      ctxR15 ctxRsp slotBytes fdBytes plainAt jAt file mon =>
    by_cases isReply : ∃ answers, d = .reply answers
    · obtain ⟨answers, rfl⟩ := isReply
      obtain ⟨c, hCall, cPid, cNr, cArgs⟩ := pending_reply_call_facts curS found phaseS
      have hNr1 : c.nr = 1 := by rw [cNr, nr1]; decide
      have hGateSite : gateSite h s (.reply answers) = .weights := by
        have hact : actor s (.reply answers) = some pid1 := by simp [actor, curS]
        simpa [gateSite, hact] using atSite
      obtain ⟨md, sz, ps, hfd, hmd, hfw, hst⟩ := file
      exact (weights_write_reply_post_at inv mi miU step hGateSite
        hCall cPid hNr1 found phaseS setupS procReady fromIssue domNone p.jBound plainSize fbLt
        p.fdBound (cArgs.symm ▸ arg1) (cArgs.symm ▸ arg2) (cArgs.symm ▸ arg3) hfd p.target7
        p.writable rfl hmd hfw hst plainAt mon.phase mon.actBack mon.fileBytes).2.1
    · have nonreply : ∀ ans, d ≠ .reply ans := fun ans eq => isReply ⟨ans, eq⟩
      obtain ⟨_, _, _, _, _, esNil, _⟩ := file.of_pending_nonreply (h := h) mi curS found phaseS
        setupS procReady domNone nonreply step
      exact esNil
  case closePending noChild f_cl f_phase f_rec stk phCont recCont lastChunk task entry curS found
      phaseS setupS procReady domNone fromIssue nr3 arg1 ctxRsp slotBytes file monPhase monFull =>
    by_cases isReply : ∃ answers, d = .reply answers
    · obtain ⟨answers, rfl⟩ := isReply
      obtain ⟨c, hCall, cPid, cNr, cArgs⟩ := pending_reply_call_facts curS found phaseS
      have hNr3 : c.nr = 3 := by rw [cNr, nr3]; decide
      have hGateSite : gateSite h s (.reply answers) = .weights := by
        have hact : actor s (.reply answers) = some pid1 := by simp [actor, curS]
        simpa [gateSite, hact] using atSite
      obtain ⟨_, _, _, hfd, _, _, _⟩ := file
      exact (weights_close_reply_post_at inv mi miU step hGateSite
        hCall cPid hNr3 found phaseS setupS procReady fromIssue p.fdBound (cArgs.symm ▸ arg1)
        hfd p.target7 lastChunk monPhase monFull).2.1
    · have nonreply : ∀ ans, d ≠ .reply ans := fun ans eq => isReply ⟨ans, eq⟩
      obtain ⟨_, _, _, _, _, esNil, _⟩ := file.of_pending_nonreply (h := h) mi curS found phaseS
        setupS procReady domNone nonreply step
      exact esNil
  all_goals exact solo_nonrun_esNil mi ‹Solo pid1 s› notRun step

private theorem fold_clear {xs : List Edge} {site : Site}
    (clear : ∀ e ∈ xs, enterSite e.before = none) :
    xs.foldl (fun site e => (enterSite e.before).getD site) site = site := by
  induction xs generalizing site with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons, clear y List.mem_cons_self, Option.getD_none]
    exact ih (fun e m => clear e (List.mem_cons_of_mem _ m))

/-- No edge from the last WEIGHTS marker of a history to its end state emits vsock output, given
the entry facts at that marker. -/
theorem weightsQuiet_with {Q : List Edge → KernelState → Prop}
    (facts : WeightsStepFacts Q) {pre first tail s w kw keys j}
    (inv : Invariant installed (pre ++ first :: tail) s w) (q : Q (pre ++ first :: tail) s)
    (qPast : ∀ {a e b}, pre ++ first :: tail = a ++ e :: b → Q a e.before)
    (mark : enterSite first.before = some .weights) (endClear : enterSite s = none)
    (tailClear : ∀ e ∈ tail, enterSite e.before = none)
    (entry : WeightsEntryWith pre first.before kw keys j) :
    ∀ x ∈ first :: tail, x.events.filterMap installed.vsock.output = [] := by
  obtain ⟨_, invPre⟩ := inv_step_source inv (show pre ++ first :: tail = pre ++ first :: tail from rfl)
  obtain ⟨gu, pc0⟩ := weights_marker_pc mark
  obtain ⟨p, _, _, _, startInv⟩ := weightsStart_with invPre entry gu pc0
  intro x mem
  obtain ⟨mid, post, split⟩ := List.append_of_mem mem
  have cut : pre ++ first :: tail = (pre ++ mid) ++ x :: post := by rw [split]; simp
  obtain ⟨_, invX⟩ := inv_step_source inv cut
  obtain ⟨_, invXU⟩ := archive_step inv cut
  obtain ⟨stepX, pathX⟩ := last_segment (e := x) (cut ▸ inv.reached)
  have qX : Q (pre ++ mid) x.before := qPast cut
  have qXU : Q (pre ++ mid ++ [x]) x.after := by
    cases post with
    | nil =>
      cases pathX
      rw [cut] at q
      simpa using q
    | cons y post' =>
      have hy : y.before = x.after := by cases pathX; rfl
      exact hy ▸ qPast (a := pre ++ mid ++ [x]) (e := y) (b := post') (by rw [cut]; simp)
  have miX := (facts invX qX).2.2.1
  have miXU := (facts invXU qXU).2.2.1
  have curAt : SoloWeightsInv p (callStack pre) (pre ++ mid) x.before ∧
      siteAt (pre ++ mid) x.before = .weights := by
    cases mid with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at split
      obtain ⟨rfl, rfl⟩ := split
      exact ⟨by simpa using startInv, by simp [siteAt, mark]⟩
    | cons m0 mid' =>
      simp only [List.cons_append, List.cons.injEq] at split
      obtain ⟨rfl, rfl⟩ := split
      have xClear : enterSite x.before = none := tailClear x (by simp)
      have midClear : ∀ e ∈ mid', enterSite e.before = none := fun e m => tailClear e (by simp [m])
      refine ⟨soloWeightsInv_from facts invX qX (fun {a e b} c => qPast (b := b ++ x :: post)
        (by rw [show pre ++ first :: (mid' ++ x :: post) = (pre ++ first :: mid') ++ x :: post by simp, c]
            simp)) mark xClear midClear startInv, ?_⟩
      simp only [siteAt, xClear, Option.getD_none, List.foldl_append, List.foldl_cons, mark,
        Option.getD_some]
      exact fold_clear midClear
  obtain ⟨b, d, a, es⟩ := x
  exact soloWeightsInv_step_quiet miX miXU invX curAt.2 stepX curAt.1

end WeightsExport

end ProvableZdr.Gate.Proof.Receive
