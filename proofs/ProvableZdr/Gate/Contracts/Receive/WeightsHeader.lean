import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

/-! # Header verification (`j = 0`) for the WEIGHTS receive site

Covers the entire `j = 0` checkpoint header verification path inside `gate_phase`:
* `0x40312d..0x40313f`: `memset(rsp + 0x204, 0, 0xdc)` setup and indirect call
* `0x4066d0..0x406714`: `memset` (14 straight-line rows + 3 `rep stos` loops + `ret`)
* `0x403145..0x4031bd`: 6 concrete header writes + `memcmp(0x4510c0, 0x447bb0, 0x100)` call
* `0x406720..0x4067ef` & `0x406820..0x40698e`: `memcmp` 16-byte match loop + `ecx = 0`
  `compare_bytes` fast path (proving all 256 bytes match `expectedHeaderByte`) AND the
  6-step bitvector narrowing mismatch path (proving `(rax).setWidth 32 ≠ 0`)
* `0x4031c3..0x4031c5`: final `test eax, eax; jne 0x4057dd` dispatching either to
  `0x4031cb` (match) or `0x4057dd` (mismatch).

Every memory write along this entire path lies strictly inside `[0x447980, 0x447cb0)`,
so `WeightsControl` preserves `WeightsShared` and `plain` in one line. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge

/-! ### Local register/memory step helpers -/

abbrev HeaderWriteBound (xs : List (Nat × UInt8)) : Prop :=
  ∀ p ∈ xs, 0x447978 ≤ p.1 ∧ p.1 < 0x447cb0

private theorem nil_stores_ext (s : KernelState) :
    s.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing []} :=
  rfl

private theorem gateByte_of_ext {s u : KernelState} (ext : u.external = s.external) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  simp only [Control.gateByte, ext]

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

private theorem kp_reg2 {eff : X86Proofs.Effect} {s u : KernelState} (holds : eff.Holds s u)
    {n1 n2 : Nat} (d1 d2 : BitVec 5) {v1 : BitVec n1} {v2 : BitVec n2}
    (hw : eff.writes = [⟨(Operand.reg d1 : Operand n1), v1⟩, ⟨(Operand.reg d2 : Operand n2), v2⟩]) :
    ∀ r : BitVec 5, r ≠ d1 → r ≠ d2 → u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r h1 h2 =>
  holds.agrees.agree (.reg r) (by
    intro hm
    simp only [Effect.components, hw, List.map_cons, List.map_nil, Write.component, Operand.component,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false, false_or] at hm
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

private theorem writeBytes_mem_bounds {n : Nat} {addr : BitVec 64} {v : BitVec n}
    (lo : 0x447978 ≤ addr.toNat) (hi : addr.toNat + n / 8 ≤ 0x447cb0) :
    HeaderWriteBound (writeBytes ⟨(Operand.mem addr : Operand n), v⟩) := by
  intro p hp
  simp only [writeBytes, List.mem_map, List.mem_range] at hp
  obtain ⟨idx, hidx, rfl⟩ := hp
  have hadd : (addr + BitVec.ofNat 64 idx).toNat = addr.toNat + idx := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hadd]
  omega

private theorem writeBytes_mem_ne {n : Nat} {addr : BitVec 64} {v : BitVec n} {a : Nat}
    (out : a < addr.toNat ∨ addr.toNat + n / 8 ≤ a)
    (hi : addr.toNat + n / 8 < 2 ^ 64) :
    ∀ p ∈ writeBytes ⟨(Operand.mem addr : Operand n), v⟩, p.1 ≠ a := by
  intro p hp eq
  simp only [writeBytes, List.mem_map, List.mem_range] at hp
  obtain ⟨idx, hidx, rfl⟩ := hp
  have hadd : (addr + BitVec.ofNat 64 idx).toNat = addr.toNat + idx := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  dsimp only at eq
  rw [hadd] at eq
  omega

private theorem memLoad_preserved_by_stores {h s} {u : KernelState} {xs : List (Nat × UInt8)}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    {addr : BitVec 64} (lo : 0x408000 ≤ addr.toNat) (hi : addr.toNat + 8 ≤ 0x554728)
    (disj : ∀ p ∈ xs, p.1 < addr.toNat ∨ addr.toNat + 8 ≤ p.1) :
    memLoad u.external addr 64 = memLoad s.external addr 64 := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  have hchosenS : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, active.1, ht, hsp]
  have hchosenU : LinuxUserProofs.Memory.space u.external = sp := by rw [ext]; exact hchosenS
  have sep := m.separateBacking sp vm
  have go : ∀ (a : Nat) (ys : List (Nat × UInt8)) (b : BackingStore), (∀ x ∈ ys, x.1 ≠ a) →
      LinuxUserProofs.Memory.byte sp (Cleanup.applyByteStores sp b ys) a = LinuxUserProofs.Memory.byte sp b a := by
    intro a ys
    induction ys with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro b haway
      change LinuxUserProofs.Memory.byte sp (Cleanup.applyByteStores sp (LinuxUserProofs.Memory.writeByte sp b y.1 y.2) ys) a = _
      rw [ih _ (fun x hx => haway x (List.mem_cons_of_mem _ hx))]
      exact LinuxUserProofs.Memory.byte_writeByte_of_location_ne sp b y.1 y.2 a
        (fun cell h1 h2 => haway y List.mem_cons_self (sep _ _ _ h1 h2))
  have hbyte : ∀ k < 8, memByte u.external (addr + BitVec.ofNat 64 k) = memByte s.external (addr + BitVec.ofNat 64 k) := by
    intro k hk
    have ha : (addr + BitVec.ofNat 64 k).toNat = addr.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega),
        memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega), hchosenU, ext, hchosenS]
    exact go _ xs s.external.backing (fun p hp => by have h := disj p hp; omega)
  have hfold : ∀ (ls : List Nat) (init : BitVec 64), (∀ k ∈ ls, k < 8) →
      ls.foldl (fun acc k => acc ||| (BitVec.ofNat 64 (memByte u.external (addr + BitVec.ofNat 64 k)).toNat <<< (8 * k))) init =
      ls.foldl (fun acc k => acc ||| (BitVec.ofNat 64 (memByte s.external (addr + BitVec.ofNat 64 k)).toNat <<< (8 * k))) init := by
    intro ls
    induction ls with
    | nil => intro _ _; rfl
    | cons k ks ih =>
      intro init hall
      simp only [List.foldl_cons, hbyte k (hall k List.mem_cons_self)]
      exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
  exact hfold (List.range 8) 0 (fun k hk => List.mem_range.mp hk)

/-- Direct `CALL rel32` with return-slot store, `rsp` decrement, and `callStack` push. -/
theorem direct_call_with_slot {h s i u es} {dest : BitVec 64}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (direct : gateCallLength s.RIP.toNat = some 5)
    (target : relativeBranchAt s.RIP.toNat = some dest)
    (step : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.RIP = dest ∧
    u.regValue .rsp = s.regValue .rsp - 8 ∧
    memLoad u.external (s.regValue .rsp - 8) 64 = BitVec.add s.RIP 5 ∧
    (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
    u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add s.RIP 5⟩)} ∧
    callStack (h ++ [⟨s, .run i, u, es⟩]) = ⟨⟨s, .run i, u, []⟩, 5⟩ :: callStack h := by
  obtain ⟨_, esNil, selU, ripU, _, regs, stkU⟩ := direct_call_exec m active direct target step
  subst esNil
  obtain ⟨row, _, ip, len⟩ := gateCallSite_of_length direct
  obtain ⟨_, spU, slotU, _, extM⟩ := row.enter m active ip step
  have flen : row.form.length = 5 := len
  have slotEq : (⟨⟨s, .run i, u, []⟩, row.form.length⟩ : CallFrame).slot = s.regValue .rsp - 8 := rfl
  have contEq : (⟨⟨s, .run i, u, []⟩, row.form.length⟩ : CallFrame).continuation = BitVec.add s.RIP 5 := by
    unfold CallFrame.continuation; rw [flen]; rfl
  rw [slotEq] at spU slotU extM
  rw [contEq] at slotU extM
  have extBytes : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add s.RIP 5⟩)} := by
    rw [extM]
    have h1 := applyWrites_byteStores s [⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add s.RIP 5⟩]
    simpa [applyWrites, Write.apply, Operand.write, List.flatMap_cons, List.flatMap_nil] using h1
  exact ⟨rfl, selU, ripU, spU, slotU, regs, extBytes, stkU⟩

/-! ### Exact per-region register predicates -/

private def MemsetPreRegs (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x4066d0 => s.regValue .rdx = 0xdc ∧ s.regValue .rsi = 0
  | 0x4066d3 => s.regValue .r8 = 0xdc ∧ s.regValue .rsi = 0
  | 0x4066d6 => s.regValue .r8 = 0xdc ∧ s.regValue .rdx = 0x447bd4 ∧ s.regValue .rsi = 0
  | 0x4066da => s.regValue .r8 = 0xdc ∧ s.regValue .rdx = 0x447bd4 ∧ s.regValue .rcx = 0
  | 0x4066e4 => s.regValue .r8 = 0xdc ∧ s.regValue .rdx = 0x447bd4 ∧ s.regValue .rcx = 0 ∧
      s.regValue .rax = 0x0101010101010101
  | 0x4066e8 => s.regValue .r8 = 0xdc ∧ s.regValue .rdx = 0x447bd4 ∧ s.regValue .rax = 0
  | 0x4066ea => s.regValue .r8 = 0xdc ∧ s.regValue .rdx = 0x447bd4 ∧ s.regValue .rax = 0 ∧
      s.regValue .rcx = 0x447bd4
  | 0x4066ec => s.regValue .r8 = 0xdc ∧ s.regValue .rdx = 0x447bd4 ∧ s.regValue .rax = 0 ∧
      s.regValue .rcx = 0xffbb842c
  | 0x4066ef => s.regValue .r8 = 0xdc ∧ s.regValue .rdx = 0x447bd4 ∧ s.regValue .rax = 0 ∧
      s.regValue .rcx = 4
  | 0x4066f2 => s.regValue .r8 = 0xdc ∧ s.regValue .rdx = 0x447bd4 ∧ s.regValue .rax = 0 ∧
      s.regValue .rcx = 4 ∧ condHolds 2 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x4066f6 => s.regValue .r8 = 0xdc ∧ s.regValue .rdx = 0x447bd4 ∧ s.regValue .rax = 0 ∧
      s.regValue .rcx = 4
  | 0x4066f9 => s.regValue .r8 = 0xd8 ∧ s.regValue .rdx = 0x447bd4 ∧ s.regValue .rax = 0 ∧
      s.regValue .rcx = 4
  | 0x4066fc => s.regValue .r8 = 0xd8 ∧ s.regValue .rdx = 0x447bd4 ∧ s.regValue .rax = 0 ∧
      s.regValue .rcx = 4 ∧ s.regValue .rsi = 0xd8
  | 0x406700 => s.regValue .r8 = 0xd8 ∧ s.regValue .rdx = 0x447bd4 ∧ s.regValue .rax = 0 ∧
      s.regValue .rcx = 4 ∧ s.regValue .rsi = 27
  | _ => False

private def FillHeaderState (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x403145 => ∀ k < 220, Control.gateByte s (0x447bd4 + k) = some 0
  | 0x40314f => (∀ k < 220, Control.gateByte s (0x447bd4 + k) = some 0) ∧
      s.regValue .rax = 0x2616b3432
  | 0x403157 => (∀ k < 220, Control.gateByte s (0x447bd4 + k) = some 0) ∧
      (∀ k < 8, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k))
  | 0x403161 => (∀ k < 220, Control.gateByte s (0x447bd4 + k) = some 0) ∧
      (∀ k < 8, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k)) ∧
      s.regValue .rax = 0x2b0000001000
  | 0x403169 => (∀ k < 220, Control.gateByte s (0x447bd4 + k) = some 0) ∧
      (∀ k < 16, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k))
  | 0x403173 => (∀ k < 220, Control.gateByte s (0x447bd4 + k) = some 0) ∧
      (∀ k < 16, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k)) ∧
      s.regValue .rax = 0x2000000020
  | 0x40317b => (∀ k < 220, Control.gateByte s (0x447bd4 + k) = some 0) ∧
      (∀ k < 24, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k))
  | 0x403185 => (∀ k < 220, Control.gateByte s (0x447bd4 + k) = some 0) ∧
      (∀ k < 24, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k)) ∧
      s.regValue .rax = 0x7d0000000020
  | 0x40318d => (∀ k < 220, Control.gateByte s (0x447bd4 + k) = some 0) ∧
      (∀ k < 32, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k))
  | 0x403198 => (∀ k < 220, Control.gateByte s (0x447bd4 + k) = some 0) ∧
      (∀ k < 36, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k))
  | 0x4031a0 => ∀ k < 256, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k)
  | 0x4031a7 => (∀ k < 256, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k)) ∧
      condHolds 6 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x4031ad => ∀ k < 256, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k)
  | 0x4031b5 => (∀ k < 256, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k)) ∧
      s.regValue .rsi = 0x447bb0
  | 0x4031ba => (∀ k < 256, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k)) ∧
      s.regValue .rsi = 0x447bb0 ∧ s.regValue .rdx = 0x100
  | 0x4031bd => (∀ k < 256, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k)) ∧
      s.regValue .rsi = 0x447bb0 ∧ s.regValue .rdx = 0x100 ∧ s.regValue .rdi = 0x4510c0
  | _ => False

/-- Saved callee registers on `memcmp`'s stack (`[0x4479a0, 0x4479d0)`). -/
def MemcmpSaved (s : KernelState) (matched : Bool) : Prop :=
  memLoad s.external 0x4479c8 64 = 0x4031c3 ∧
  (matched = true →
    memLoad s.external 0x4479a0 64 = 0x44e040 ∧
    memLoad s.external 0x4479b0 64 = 0x4510c0 ∧
    memLoad s.external 0x4479b8 64 = 0x100000)

private def MemcmpPreState (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x406720 => s.regValue .rsp = 0x4479c8 ∧ memLoad s.external 0x4479c8 64 = 0x4031c3 ∧
      s.regValue .rbx = 0x44e040 ∧ s.regValue .r14 = 0x4510c0 ∧ s.regValue .r15 = 0x100000 ∧
      s.regValue .rdi = 0x4510c0 ∧ s.regValue .rsi = 0x447bb0 ∧ s.regValue .rdx = 0x100
  | 0x406721 => s.regValue .rsp = 0x4479c0 ∧ memLoad s.external 0x4479c8 64 = 0x4031c3 ∧
      s.regValue .rbx = 0x44e040 ∧ s.regValue .r14 = 0x4510c0 ∧ s.regValue .r15 = 0x100000 ∧
      s.regValue .rdi = 0x4510c0 ∧ s.regValue .rsi = 0x447bb0 ∧ s.regValue .rdx = 0x100
  | 0x406724 => s.regValue .rsp = 0x4479c0 ∧ s.regValue .rbp = 0x4479c0 ∧
      memLoad s.external 0x4479c8 64 = 0x4031c3 ∧
      s.regValue .rbx = 0x44e040 ∧ s.regValue .r14 = 0x4510c0 ∧ s.regValue .r15 = 0x100000 ∧
      s.regValue .rdi = 0x4510c0 ∧ s.regValue .rsi = 0x447bb0 ∧ s.regValue .rdx = 0x100
  | 0x406726 => s.regValue .rsp = 0x4479b8 ∧ s.regValue .rbp = 0x4479c0 ∧
      memLoad s.external 0x4479c8 64 = 0x4031c3 ∧ memLoad s.external 0x4479b8 64 = 0x100000 ∧
      s.regValue .rbx = 0x44e040 ∧ s.regValue .r14 = 0x4510c0 ∧
      s.regValue .rdi = 0x4510c0 ∧ s.regValue .rsi = 0x447bb0 ∧ s.regValue .rdx = 0x100
  | 0x406728 => s.regValue .rsp = 0x4479b0 ∧ s.regValue .rbp = 0x4479c0 ∧
      memLoad s.external 0x4479c8 64 = 0x4031c3 ∧ memLoad s.external 0x4479b8 64 = 0x100000 ∧
      memLoad s.external 0x4479b0 64 = 0x4510c0 ∧ s.regValue .rbx = 0x44e040 ∧
      s.regValue .rdi = 0x4510c0 ∧ s.regValue .rsi = 0x447bb0 ∧ s.regValue .rdx = 0x100
  | 0x40672a => s.regValue .rsp = 0x4479a8 ∧ s.regValue .rbp = 0x4479c0 ∧
      memLoad s.external 0x4479c8 64 = 0x4031c3 ∧ memLoad s.external 0x4479b8 64 = 0x100000 ∧
      memLoad s.external 0x4479b0 64 = 0x4510c0 ∧ s.regValue .rbx = 0x44e040 ∧
      s.regValue .rdi = 0x4510c0 ∧ s.regValue .rsi = 0x447bb0 ∧ s.regValue .rdx = 0x100
  | 0x40672b => s.regValue .rsp = 0x4479a0 ∧ s.regValue .rbp = 0x4479c0 ∧
      MemcmpSaved s true ∧
      s.regValue .rdi = 0x4510c0 ∧ s.regValue .rsi = 0x447bb0 ∧ s.regValue .rdx = 0x100
  | 0x40672f => s.regValue .rsp = 0x447990 ∧ s.regValue .rbp = 0x4479c0 ∧
      MemcmpSaved s true ∧
      s.regValue .rdi = 0x4510c0 ∧ s.regValue .rsi = 0x447bb0 ∧ s.regValue .rdx = 0x100
  | 0x406732 => s.regValue .rsp = 0x447990 ∧ s.regValue .rbp = 0x4479c0 ∧
      MemcmpSaved s true ∧
      s.regValue .rdi = 0x4510c0 ∧ s.regValue .rsi = 0x447bb0 ∧ s.regValue .rcx = 0x100
  | 0x406735 => s.regValue .rsp = 0x447990 ∧ s.regValue .rbp = 0x4479c0 ∧
      MemcmpSaved s true ∧
      s.regValue .rdi = 0x4510c0 ∧ s.regValue .rdx = 0x447bb0 ∧ s.regValue .rcx = 0x100
  | 0x406738 => s.regValue .rsp = 0x447990 ∧ s.regValue .rbp = 0x4479c0 ∧
      MemcmpSaved s true ∧
      s.regValue .rsi = 0x4510c0 ∧ s.regValue .rdx = 0x447bb0 ∧ s.regValue .rcx = 0x100
  | 0x40673b => s.regValue .rsp = 0x447990 ∧ s.regValue .rbp = 0x4479c0 ∧
      MemcmpSaved s true ∧
      s.regValue .rsi = 0x4510c0 ∧ s.regValue .rdx = 0x447bb0 ∧ s.regValue .rcx = 0x100 ∧
      s.regValue .r8 = 0x100
  | 0x40673f => s.regValue .rsp = 0x447990 ∧ s.regValue .rbp = 0x4479c0 ∧
      MemcmpSaved s true ∧
      s.regValue .rsi = 0x4510c0 ∧ s.regValue .rdx = 0x447bb0 ∧ s.regValue .rcx = 0x100 ∧
      s.regValue .r8 = 0x100 ∧ condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x406741 => s.regValue .rsp = 0x447990 ∧ s.regValue .rbp = 0x4479c0 ∧
      MemcmpSaved s true ∧
      s.regValue .rsi = 0x4510c0 ∧ s.regValue .rdx = 0x447bb0 ∧ s.regValue .rcx = 0x100 ∧
      s.regValue .r8 = 0x100
  | 0x406745 => s.regValue .rsp = 0x447990 ∧ s.regValue .rbp = 0x4479c0 ∧
      MemcmpSaved s true ∧
      s.regValue .rsi = 0x4510c0 ∧ s.regValue .rdx = 0x447bb0 ∧ s.regValue .rcx = 0x100 ∧
      s.regValue .r8 = 0x100
  | 0x406749 => s.regValue .rsp = 0x447990 ∧ s.regValue .rbp = 0x4479c0 ∧
      MemcmpSaved s true ∧
      s.regValue .rsi = 0x4510c0 ∧ s.regValue .rdx = 0x447bb0 ∧ s.regValue .rcx = 0x100 ∧
      s.regValue .r8 = 0x100
  | 0x40674c => s.regValue .rsp = 0x447990 ∧ s.regValue .rbp = 0x4479c0 ∧
      MemcmpSaved s true ∧
      s.regValue .rsi = 0x4510c0 ∧ s.regValue .rdx = 0x447bb0 ∧ s.regValue .rcx = 0x100 ∧
      s.regValue .r8 = 0x100 ∧ s.regValue .r11 = 0
  | _ => False

private def MemcmpLoopState (s : KernelState) (k : Nat) : Prop :=
  let baseA : BitVec 64 := 0x4510c0 + BitVec.ofNat 64 (16 * k)
  let baseB : BitVec 64 := 0x447bb0 + BitVec.ofNat 64 (16 * k)
  match s.RIP.toNat with
  | 0x406750 => s.regValue .r11 = BitVec.ofNat 64 (16 * k)
  | 0x406754 => s.regValue .r11 = BitVec.ofNat 64 (16 * k) ∧
      s.regValue .rax = memLoad s.external baseA 64
  | 0x406759 => s.regValue .r11 = BitVec.ofNat 64 (16 * k) ∧
      s.regValue .rax = memLoad s.external baseA 64 ∧
      s.regValue .rbx = memLoad s.external (baseA + 8) 64
  | 0x40675d => s.regValue .r11 = BitVec.ofNat 64 (16 * k) ∧
      s.regValue .rax = memLoad s.external baseA 64 ∧
      s.regValue .rbx = memLoad s.external (baseA + 8) 64 ∧
      s.regValue .rdi = memLoad s.external baseB 64
  | 0x406762 => s.regValue .r11 = BitVec.ofNat 64 (16 * k) ∧
      s.regValue .rax = memLoad s.external baseA 64 ∧
      s.regValue .rbx = memLoad s.external (baseA + 8) 64 ∧
      s.regValue .rdi = memLoad s.external baseB 64 ∧
      s.regValue .r14 = memLoad s.external (baseB + 8) 64
  | 0x406765 => s.regValue .r11 = BitVec.ofNat 64 (16 * k) ∧
      s.regValue .rax = memLoad s.external baseA 64 ∧
      s.regValue .rbx = memLoad s.external (baseA + 8) 64 ∧
      s.regValue .rdi = memLoad s.external baseB 64 ∧
      s.regValue .r14 = memLoad s.external (baseB + 8) 64 ∧
      s.regValue .r15 = s.regValue .rbx
  | 0x406768 => s.regValue .r11 = BitVec.ofNat 64 (16 * k) ∧
      s.regValue .rax = memLoad s.external baseA 64 ∧
      s.regValue .rbx = memLoad s.external (baseA + 8) 64 ∧
      s.regValue .rdi = memLoad s.external baseB 64 ∧
      s.regValue .r14 = memLoad s.external (baseB + 8) 64 ∧
      s.regValue .r15 = s.regValue .rbx ^^^ s.regValue .r14
  | 0x40676b => s.regValue .r11 = BitVec.ofNat 64 (16 * k) ∧
      s.regValue .rax = memLoad s.external baseA 64 ∧
      s.regValue .rbx = memLoad s.external (baseA + 8) 64 ∧
      s.regValue .rdi = memLoad s.external baseB 64 ∧
      s.regValue .r14 = memLoad s.external (baseB + 8) 64 ∧
      s.regValue .r15 = s.regValue .rbx ^^^ s.regValue .r14 ∧
      s.regValue .r12 = s.regValue .rax
  | 0x40676e => s.regValue .r11 = BitVec.ofNat 64 (16 * k) ∧
      s.regValue .rax = memLoad s.external baseA 64 ∧
      s.regValue .rbx = memLoad s.external (baseA + 8) 64 ∧
      s.regValue .rdi = memLoad s.external baseB 64 ∧
      s.regValue .r14 = memLoad s.external (baseB + 8) 64 ∧
      s.regValue .r15 = s.regValue .rbx ^^^ s.regValue .r14 ∧
      s.regValue .r12 = s.regValue .rax ^^^ s.regValue .rdi
  | 0x406771 => s.regValue .r11 = BitVec.ofNat 64 (16 * k) ∧
      s.regValue .rax = memLoad s.external baseA 64 ∧
      s.regValue .rbx = memLoad s.external (baseA + 8) 64 ∧
      s.regValue .rdi = memLoad s.external baseB 64 ∧
      s.regValue .r14 = memLoad s.external (baseB + 8) 64 ∧
      condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) =
        decide ((s.regValue .rax ^^^ s.regValue .rdi) ||| (s.regValue .rbx ^^^ s.regValue .r14) ≠ 0)
  | 0x406773 => s.regValue .r11 = BitVec.ofNat 64 (16 * k) ∧
      memLoad s.external baseA 64 = memLoad s.external baseB 64 ∧
      memLoad s.external (baseA + 8) 64 = memLoad s.external (baseB + 8) 64
  | 0x406777 => s.regValue .r11 = BitVec.ofNat 64 (16 * (k + 1)) ∧
      (∀ j < 16 * (k + 1), Control.gateByte s (0x4510c0 + j) = Control.gateByte s (0x447bb0 + j))
  | 0x40677a => s.regValue .r11 = BitVec.ofNat 64 (16 * (k + 1)) ∧
      condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = decide (k + 1 < 16) ∧
      (∀ j < 16 * (k + 1), Control.gateByte s (0x4510c0 + j) = Control.gateByte s (0x447bb0 + j))
  | _ => False

private def CmpBytesZeroState (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x406820 => s.regValue .rcx = 0
  | 0x406823 => s.regValue .rcx = 0 ∧ s.regValue .r9 = 0
  | 0x406827 => s.regValue .rcx = 0 ∧ s.regValue .r9 = 0
  | 0x40682b => s.regValue .rcx = 0 ∧ s.regValue .r9 = 0
  | 0x40682e => s.regValue .rcx = 0 ∧ condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  | 0x406860 => s.regValue .rcx = 0
  | 0x406863 => s.regValue .rcx = 0 ∧ s.regValue .r9 = 0
  | 0x406867 => s.regValue .rcx = 0 ∧ s.regValue .r9 = 0
  | 0x40686b => s.regValue .rcx = 0 ∧ s.regValue .r9 = 0
  | 0x40686e => s.regValue .rcx = 0 ∧ condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  | 0x40689f => s.regValue .rcx = 0
  | 0x4068a2 => s.regValue .rcx = 0 ∧ s.regValue .r9 = 0
  | 0x4068a6 => s.regValue .rcx = 0 ∧ condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  | 0x4068e0 => s.regValue .rcx = 0
  | 0x4068e2 => s.regValue .rcx = 0 ∧ s.regValue .rax = 0
  | 0x4068e5 => s.regValue .rax = 0 ∧ condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  | 0x40698e => s.regValue .rax = 0
  | _ => False

private def MemcmpMismatchState (s : KernelState) : Prop :=
  match s.RIP.toNat with
  | 0x406790 => s.regValue .rax ≠ s.regValue .rdi ∨ s.regValue .rbx ≠ s.regValue .r14
  | 0x406793 => (s.regValue .rax ≠ s.regValue .rdi ∨ s.regValue .rbx ≠ s.regValue .r14) ∧
      condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = decide (s.regValue .rax ≠ s.regValue .rdi)
  | 0x406795 => s.regValue .rbx ≠ s.regValue .r14
  | 0x406798 => s.regValue .rbx ≠ s.regValue .r14 ∧ condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x40679a => s.regValue .rbx ≠ s.regValue .r14
  | 0x40679d => s.regValue .rax ≠ s.regValue .r14
  | 0x4067a0 => s.regValue .rax ≠ s.regValue .rdi
  | 0x4067a2 => s.regValue .rax ≠ s.regValue .rdi ∧
      condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) =
        decide ((s.regValue .rax).setWidth 32 ≠ (s.regValue .rdi).setWidth 32)
  | 0x4067a4 => s.regValue .rax ≠ s.regValue .rdi ∧
      (s.regValue .rax).setWidth 32 = (s.regValue .rdi).setWidth 32
  | 0x4067a8 => (s.regValue .rax >>> 32) ≠ s.regValue .rdi ∧ (s.regValue .rdi).toNat < 2 ^ 32
  | 0x4067ac => s.regValue .rax ≠ s.regValue .rdi ∧
      (s.regValue .rax).toNat < 2 ^ 32 ∧ (s.regValue .rdi).toNat < 2 ^ 32
  | 0x4067af => (s.regValue .rax).setWidth 32 ≠ (s.regValue .rdi).setWidth 32 ∧
      condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x4067b1 => (s.regValue .rax).setWidth 32 ≠ (s.regValue .rdi).setWidth 32
  | 0x4067b4 => (s.regValue .rax).setWidth 32 ≠ (s.regValue .rdi).setWidth 32 ∧
      condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) =
        decide ((s.regValue .rax).setWidth 16 ≠ (s.regValue .rdi).setWidth 16)
  | 0x4067b6 => (s.regValue .rax).setWidth 32 ≠ (s.regValue .rdi).setWidth 32 ∧
      (s.regValue .rax).setWidth 16 = (s.regValue .rdi).setWidth 16
  | 0x4067b9 => ((s.regValue .rax).setWidth 32 >>> 16) ≠ (s.regValue .rdi).setWidth 32 ∧
      ((s.regValue .rdi).setWidth 32).toNat < 2 ^ 16
  | 0x4067bc => (s.regValue .rax).setWidth 32 ≠ (s.regValue .rdi).setWidth 32 ∧
      ((s.regValue .rax).setWidth 32).toNat < 2 ^ 16 ∧ ((s.regValue .rdi).setWidth 32).toNat < 2 ^ 16
  | 0x4067be => (s.regValue .rax).setWidth 16 ≠ (s.regValue .rdi).setWidth 16 ∧
      condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 0x4067c0 => (s.regValue .rax).setWidth 16 ≠ (s.regValue .rdi).setWidth 16
  | 0x4067c3 => (s.regValue .rax).setWidth 16 ≠ (s.regValue .rdi).setWidth 16 ∧
      condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) =
        decide ((s.regValue .rax).setWidth 8 ≠ (s.regValue .rdi).setWidth 8)
  | 0x4067c5 => (s.regValue .rax).setWidth 16 ≠ (s.regValue .rdi).setWidth 16 ∧
      (s.regValue .rax).setWidth 8 = (s.regValue .rdi).setWidth 8
  | 0x4067c8 => (s.regValue .rax).setWidth 16 ≠ (s.regValue .rdi).setWidth 16 ∧
      (s.regValue .rax).setWidth 8 = (s.regValue .rdi).setWidth 8 ∧
      (s.regValue .rdi).toNat < 2 ^ 16
  | 0x4067cb => ((s.regValue .rax).setWidth 16 >>> 8) ≠ (s.regValue .rdi).setWidth 16 ∧
      (s.regValue .rdi).toNat < 2 ^ 8
  | 0x4067ce => ((s.regValue .rax).setWidth 16 >>> 8) ≠ (s.regValue .rdi).setWidth 16 ∧
      (s.regValue .rax).toNat < 2 ^ 16 ∧ (s.regValue .rdi).toNat < 2 ^ 8
  | 0x4067d1 => (s.regValue .rax).setWidth 16 ≠ (s.regValue .rdi).setWidth 16 ∧
      (s.regValue .rax).toNat < 2 ^ 8 ∧ (s.regValue .rdi).toNat < 2 ^ 8
  | 0x4067d4 => (s.regValue .rax).setWidth 8 ≠ (s.regValue .rdi).setWidth 8 ∧
      condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  | 0x4067da => (s.regValue .rax).setWidth 8 ≠ (s.regValue .rdi).setWidth 8
  | 0x4067dd => s.regValue .rax = ((s.regValue .rax).setWidth 8).setWidth 64 ∧
      (s.regValue .rax).setWidth 8 ≠ (s.regValue .rdi).setWidth 8
  | 0x4067e1 => s.regValue .rax = ((s.regValue .rax).setWidth 8).setWidth 64 ∧
      s.regValue .rcx = ((s.regValue .rcx).setWidth 8).setWidth 64 ∧
      (s.regValue .rax).setWidth 8 ≠ (s.regValue .rcx).setWidth 8
  | _ => False

private def MemcmpEpilogueState (s : KernelState) (matched : Bool) : Prop :=
  match s.RIP.toNat with
  | 0x4067e3 => s.regValue .rsp = 0x447990
  | 0x4067e7 => s.regValue .rsp = 0x4479a0
  | 0x4067e8 => s.regValue .rsp = 0x4479a8 ∧ (matched = true → s.regValue .rbx = 0x44e040)
  | 0x4067ea => s.regValue .rsp = 0x4479b0 ∧ (matched = true → s.regValue .rbx = 0x44e040)
  | 0x4067ec => s.regValue .rsp = 0x4479b8 ∧
      (matched = true → s.regValue .rbx = 0x44e040 ∧ s.regValue .r14 = 0x4510c0)
  | 0x4067ee => s.regValue .rsp = 0x4479c0 ∧
      (matched = true → s.regValue .rbx = 0x44e040 ∧ s.regValue .r14 = 0x4510c0 ∧
        s.regValue .r15 = 0x100000)
  | 0x4067ef => s.regValue .rsp = 0x4479c8 ∧
      (matched = true → s.regValue .rbx = 0x44e040 ∧ s.regValue .r14 = 0x4510c0 ∧
        s.regValue .r15 = 0x100000)
  | _ => False

/-! ### Top-level `HeaderState` and `HeaderExit` -/

/-- Exact forward invariant covering `0x40312d..0x4031c5`, `memset`, `memcmp`, and `compare_bytes`. -/
inductive HeaderState (base : List CallFrame) (f_phase f_rec : CallFrame)
    (h : List Edge) (s : KernelState) : Prop where
  | setup (stk : callStack h = f_phase :: f_rec :: base)
      (rsp : s.regValue .rsp = 0x4479d0) (rbx : s.regValue .rbx = 0x44e040)
      (r14 : s.regValue .r14 = 0x4510c0) (r15 : s.regValue .r15 = 0x100000)
      (rcx : s.regValue .rcx = 0x100010)
      (pc : s.RIP ∈ ([0x40312d, 0x403135, 0x40313a, 0x40313c, 0x40313f] : List (BitVec 64)))
      (hdi : s.RIP ∈ ([0x403135, 0x40313a, 0x40313c, 0x40313f] : List (BitVec 64)) → s.regValue .rdi = 0x447bd4)
      (hdx : s.RIP ∈ ([0x40313a, 0x40313c, 0x40313f] : List (BitVec 64)) → s.regValue .rdx = 0xdc)
      (hsi : s.RIP ∈ ([0x40313c, 0x40313f] : List (BitVec 64)) → s.regValue .rsi = 0)
      (hr12 : s.RIP = 0x40313f → s.regValue .r12 = 0x100010)
  | memsetPre (f_ms : CallFrame) (stk : callStack h = f_ms :: f_phase :: f_rec :: base)
      (rsp : s.regValue .rsp = 0x4479c8) (retSlot : memLoad s.external 0x4479c8 64 = 0x403145)
      (rbx : s.regValue .rbx = 0x44e040) (r12 : s.regValue .r12 = 0x100010)
      (r14 : s.regValue .r14 = 0x4510c0) (r15 : s.regValue .r15 = 0x100000)
      (rdi : s.regValue .rdi = 0x447bd4)
      (pc : s.RIP ∈ ([0x4066d0, 0x4066d3, 0x4066d6, 0x4066da, 0x4066e4, 0x4066e8, 0x4066ea,
          0x4066ec, 0x4066ef, 0x4066f2, 0x4066f6, 0x4066f9, 0x4066fc, 0x406700] : List (BitVec 64)))
      (state : MemsetPreRegs s)
  | memsetAlign (f_ms : CallFrame) (stk : callStack h = f_ms :: f_phase :: f_rec :: base)
      (rsp : s.regValue .rsp = 0x4479c8) (retSlot : memLoad s.external 0x4479c8 64 = 0x403145)
      (rbx : s.regValue .rbx = 0x44e040) (r12 : s.regValue .r12 = 0x100010)
      (r14 : s.regValue .r14 = 0x4510c0) (r15 : s.regValue .r15 = 0x100000)
      (k : Nat) (hk : k ≤ 4) (pc : s.RIP = 0x406704)
      (rdi : s.regValue .rdi = BitVec.ofNat 64 (0x447bd4 + k))
      (rcx : s.regValue .rcx = BitVec.ofNat 64 (4 - k))
      (rax : s.regValue .rax = 0) (rsi : s.regValue .rsi = 27) (r8 : s.regValue .r8 = 0)
      (rdx : s.regValue .rdx = 0x447bd4)
      (zeros : ∀ i < k, Control.gateByte s (0x447bd4 + i) = some 0)
  | memsetWords (f_ms : CallFrame) (stk : callStack h = f_ms :: f_phase :: f_rec :: base)
      (rsp : s.regValue .rsp = 0x4479c8) (retSlot : memLoad s.external 0x4479c8 64 = 0x403145)
      (rbx : s.regValue .rbx = 0x44e040) (r12 : s.regValue .r12 = 0x100010)
      (r14 : s.regValue .r14 = 0x4510c0) (r15 : s.regValue .r15 = 0x100000)
      (pc : s.RIP = 0x406706 ∨ s.RIP = 0x406709)
      (k : Nat) (hk : k ≤ 27) (hk0 : s.RIP = 0x406706 → k = 0)
      (rdi : s.regValue .rdi = BitVec.ofNat 64 (0x447bd8 + 8 * k))
      (rcx : s.RIP = 0x406709 → s.regValue .rcx = BitVec.ofNat 64 (27 - k))
      (rsi : s.RIP = 0x406706 → s.regValue .rsi = 27)
      (rax : s.regValue .rax = 0) (r8 : s.regValue .r8 = 0) (rdx : s.regValue .rdx = 0x447bd4)
      (zeros : ∀ i < 4 + 8 * k, Control.gateByte s (0x447bd4 + i) = some 0)
  | memsetPost (f_ms : CallFrame) (stk : callStack h = f_ms :: f_phase :: f_rec :: base)
      (rsp : s.regValue .rsp = 0x4479c8) (retSlot : memLoad s.external 0x4479c8 64 = 0x403145)
      (rbx : s.regValue .rbx = 0x44e040) (r12 : s.regValue .r12 = 0x100010)
      (r14 : s.regValue .r14 = 0x4510c0) (r15 : s.regValue .r15 = 0x100000)
      (pc : s.RIP ∈ ([0x40670c, 0x40670f, 0x406711, 0x406714] : List (BitVec 64)))
      (hr8 : s.RIP = 0x40670c → s.regValue .r8 = 0)
      (hrcx : s.RIP = 0x40670f → s.regValue .rcx = 0)
      (zeros : ∀ i < 220, Control.gateByte s (0x447bd4 + i) = some 0)
  | fillHeader (stk : callStack h = f_phase :: f_rec :: base)
      (rsp : s.regValue .rsp = 0x4479d0) (rbx : s.regValue .rbx = 0x44e040)
      (r12 : s.regValue .r12 = 0x100010) (r14 : s.regValue .r14 = 0x4510c0)
      (r15 : s.regValue .r15 = 0x100000)
      (pc : s.RIP ∈ ([0x403145, 0x40314f, 0x403157, 0x403161, 0x403169, 0x403173,
          0x40317b, 0x403185, 0x40318d, 0x403198, 0x4031a0, 0x4031a7,
          0x4031ad, 0x4031b5, 0x4031ba, 0x4031bd] : List (BitVec 64)))
      (state : FillHeaderState s)
  | memcmpPre (f_mc : CallFrame) (stk : callStack h = f_mc :: f_phase :: f_rec :: base)
      (hdr : ∀ k < 256, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k))
      (pc : s.RIP ∈ ([0x406720, 0x406721, 0x406724, 0x406726, 0x406728, 0x40672a,
          0x40672b, 0x40672f, 0x406732, 0x406735, 0x406738, 0x40673b, 0x40673f,
          0x406741, 0x406745, 0x406749, 0x40674c] : List (BitVec 64)))
      (state : MemcmpPreState s)
  | memcmpLoop (f_mc : CallFrame) (stk : callStack h = f_mc :: f_phase :: f_rec :: base)
      (hdr : ∀ k < 256, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k))
      (saved : MemcmpSaved s true)
      (rsp : s.regValue .rsp = 0x447990) (rbp : s.regValue .rbp = 0x4479c0)
      (rsi : s.regValue .rsi = 0x4510c0) (rdx : s.regValue .rdx = 0x447bb0)
      (rcx : s.regValue .rcx = 0x100) (r8 : s.regValue .r8 = 0x100)
      (k : Nat) (hk : k < 16)
      (matched : ∀ i < 16 * k, Control.gateByte s (0x4510c0 + i) = Control.gateByte s (0x447bb0 + i))
      (pc : s.RIP ∈ ([0x406750, 0x406754, 0x406759, 0x40675d, 0x406762, 0x406765,
          0x406768, 0x40676b, 0x40676e, 0x406771, 0x406773, 0x406777, 0x40677a] : List (BitVec 64)))
      (state : MemcmpLoopState s k)
  | memcmpTail (f_mc : CallFrame) (stk : callStack h = f_mc :: f_phase :: f_rec :: base)
      (saved : MemcmpSaved s true)
      (allMatch : ∀ i < 256, Control.gateByte s (0x4510c0 + i) = some (expectedHeaderByte i))
      (rsp : s.regValue .rsp = 0x447990) (rbp : s.regValue .rbp = 0x4479c0)
      (pc : s.RIP ∈ ([0x40677c, 0x40677f, 0x406782, 0x406785, 0x406789, 0x40678e] : List (BitVec 64)))
      (hrcx : s.RIP ∈ ([0x40677c, 0x40677f, 0x406782] : List (BitVec 64)) → s.regValue .rcx = 0x100)
      (hrcx0 : s.RIP ∈ ([0x406785, 0x406789] : List (BitVec 64)) → s.regValue .rcx = 0)
      (hrax0 : s.RIP = 0x40678e → s.regValue .rax = 0)
  | cmpBytes (f_cb f_mc : CallFrame) (stk : callStack h = f_cb :: f_mc :: f_phase :: f_rec :: base)
      (saved : MemcmpSaved s true)
      (allMatch : ∀ i < 256, Control.gateByte s (0x4510c0 + i) = some (expectedHeaderByte i))
      (rsp : s.regValue .rsp = 0x447988) (retSlot : memLoad s.external 0x447988 64 = 0x40678e)
      (rbp : s.regValue .rbp = 0x4479c0)
      (pc : s.RIP ∈ ([0x406820, 0x406823, 0x406827, 0x40682b, 0x40682e,
          0x406860, 0x406863, 0x406867, 0x40686b, 0x40686e,
          0x40689f, 0x4068a2, 0x4068a6, 0x4068e0, 0x4068e2, 0x4068e5, 0x40698e] : List (BitVec 64)))
      (state : CmpBytesZeroState s)
  | memcmpMismatch (f_mc : CallFrame) (stk : callStack h = f_mc :: f_phase :: f_rec :: base)
      (saved : MemcmpSaved s false)
      (rsp : s.regValue .rsp = 0x447990)
      (pc : s.RIP ∈ ([0x406790, 0x406793, 0x406795, 0x406798, 0x40679a, 0x40679d,
          0x4067a0, 0x4067a2, 0x4067a4, 0x4067a8, 0x4067ac, 0x4067af,
          0x4067b1, 0x4067b4, 0x4067b6, 0x4067b9, 0x4067bc, 0x4067be,
          0x4067c0, 0x4067c3, 0x4067c5, 0x4067c8, 0x4067cb, 0x4067ce,
          0x4067d1, 0x4067d4, 0x4067da, 0x4067dd, 0x4067e1] : List (BitVec 64)))
      (state : MemcmpMismatchState s)
  | memcmpEpilogue (f_mc : CallFrame) (stk : callStack h = f_mc :: f_phase :: f_rec :: base)
      (matched : Bool) (saved : MemcmpSaved s matched)
      (allMatch : matched = true → ∀ i < 256, Control.gateByte s (0x4510c0 + i) = some (expectedHeaderByte i))
      (raxRes : if matched then (s.regValue .rax).setWidth 32 = 0 else (s.regValue .rax).setWidth 32 ≠ 0)
      (pc : s.RIP ∈ ([0x4067e3, 0x4067e7, 0x4067e8, 0x4067ea, 0x4067ec, 0x4067ee, 0x4067ef] : List (BitVec 64)))
      (state : MemcmpEpilogueState s matched)
  | postMemcmp (stk : callStack h = f_phase :: f_rec :: base)
      (matched : Bool)
      (allMatch : matched = true → ∀ i < 256, Control.gateByte s (0x4510c0 + i) = some (expectedHeaderByte i))
      (regs : matched = true →
        s.regValue .rbx = 0x44e040 ∧ s.regValue .r14 = 0x4510c0 ∧
        s.regValue .r15 = 0x100000 ∧ s.regValue .rsp = 0x4479d0)
      (pc : s.RIP = 0x4031c3 ∨ s.RIP = 0x4031c5)
      (raxRes : s.RIP = 0x4031c3 → if matched then (s.regValue .rax).setWidth 32 = 0 else (s.regValue .rax).setWidth 32 ≠ 0)
      (zfRes : s.RIP = 0x4031c5 → condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = !matched)

/-- Outcome of one `.run` step from `HeaderState`. -/
inductive HeaderStepOutcome (base : List CallFrame) (f_phase f_rec : CallFrame)
    (h' : List Edge) (u : KernelState) : Prop where
  | stay (st : HeaderState base f_phase f_rec h' u)
  | matched (stk : callStack h' = f_phase :: f_rec :: base)
      (pc : u.RIP = 0x4031cb)
      (rbx : u.regValue .rbx = 0x44e040) (r14 : u.regValue .r14 = 0x4510c0)
      (r15 : u.regValue .r15 = 0x100000) (rsp : u.regValue .rsp = 0x4479d0)
      (hdrMatch : ∀ i < 256, Control.gateByte u (0x4510c0 + i) = some (expectedHeaderByte i))
  | mismatched (stk : callStack h' = f_phase :: f_rec :: base) (pc : u.RIP = 0x4057dd)

/-! ### Preservation under `SameProcessView` (non-`.run` interleavings) -/

private theorem memLoad_of_sameView {s u : KernelState} (v : SameProcessView s u) (a : BitVec 64) :
    memLoad u.external a 64 = memLoad s.external a 64 := by
  apply memLoad_congr
  intro i _
  have htk : u.external.task? = s.external.task? := by funext t; simp [KernelData.task?, v.tasks]
  have read (q : Nat) : LinuxUser.Machine.Platform.readByte u.external q =
      LinuxUser.Machine.Platform.readByte s.external q := by
    unfold LinuxUser.Machine.Platform.readByte
    simp only [KernelData.currentSpace?, KernelData.currentTask?, KernelData.space?,
      v.current, htk, v.spaces, v.backing]
  simp only [memByte, X86.Machine.PhysicalMemory.read, read]

private theorem gateByte_of_sameView {s u : KernelState} (v : SameProcessView s u) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  unfold Control.gateByte
  simp only [KernelData.task?, KernelData.space?, v.tasks, v.spaces, v.backing]

private theorem memcmpMismatch_of_regs {s u : KernelState}
    (hrip : u.RIP = s.RIP) (hflg : u.RFLAGS = s.RFLAGS)
    (hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r)
    (pc : s.RIP ∈ ([0x406790, 0x406793, 0x406795, 0x406798, 0x40679a, 0x40679d,
        0x4067a0, 0x4067a2, 0x4067a4, 0x4067a8, 0x4067ac, 0x4067af,
        0x4067b1, 0x4067b4, 0x4067b6, 0x4067b9, 0x4067bc, 0x4067be,
        0x4067c0, 0x4067c3, 0x4067c5, 0x4067c8, 0x4067cb, 0x4067ce,
        0x4067d1, 0x4067d4, 0x4067da, 0x4067dd, 0x4067e1] : List (BitVec 64)))
    (st : MemcmpMismatchState s) : MemcmpMismatchState u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (unfold MemcmpMismatchState at st ⊢; rw [hrip, h]; rw [h] at st; simpa only [hreg, hflg] using st)

set_option maxRecDepth 32768 in
theorem HeaderState.of_sameView {base f_phase f_rec h h' s u}
    (v : SameProcessView s u) (stkEq : callStack h' = callStack h)
    (hs : HeaderState base f_phase f_rec h s) : HeaderState base f_phase f_rec h' u := by
  have hrip : u.RIP = s.RIP := (congrArg (·.RIP) v.cpu).trans rfl
  have hflg : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
  have hreg : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r =>
    (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
  have hmem : ∀ a, memLoad u.external a 64 = memLoad s.external a 64 := memLoad_of_sameView v
  have hgb : ∀ a, Control.gateByte u a = Control.gateByte s a := gateByte_of_sameView v
  have hms : ∀ m, MemcmpSaved s m → MemcmpSaved u m := fun _ h => by
    simpa only [MemcmpSaved, hmem] using h
  cases hs with
  | setup stk rsp rbx r14 r15 rcx pc hdi hdx hsi hr12 =>
    exact .setup (stkEq.trans stk) (by rw [hreg]; exact rsp) (by rw [hreg]; exact rbx)
      (by rw [hreg]; exact r14) (by rw [hreg]; exact r15) (by rw [hreg]; exact rcx)
      (hrip ▸ pc) (fun hm => by rw [hreg]; exact hdi (hrip ▸ hm))
      (fun hm => by rw [hreg]; exact hdx (hrip ▸ hm))
      (fun hm => by rw [hreg]; exact hsi (hrip ▸ hm))
      (fun hm => by rw [hreg]; exact hr12 (hrip ▸ hm))
  | memsetPre f_ms stk rsp retSlot rbx r12 r14 r15 rdi pc st =>
    refine .memsetPre f_ms (stkEq.trans stk) (by rw [hreg]; exact rsp) (by rw [hmem]; exact retSlot)
      (by rw [hreg]; exact rbx) (by rw [hreg]; exact r12) (by rw [hreg]; exact r14)
      (by rw [hreg]; exact r15) (by rw [hreg]; exact rdi) (hrip ▸ pc) ?_
    unfold MemsetPreRegs at st ⊢; rw [hrip]; simpa only [hreg, hflg] using st
  | memsetAlign f_ms stk rsp retSlot rbx r12 r14 r15 k hk pc rdi rcx rax rsi r8 rdx zeros =>
    exact .memsetAlign f_ms (stkEq.trans stk) (by rw [hreg]; exact rsp) (by rw [hmem]; exact retSlot)
      (by rw [hreg]; exact rbx) (by rw [hreg]; exact r12) (by rw [hreg]; exact r14)
      (by rw [hreg]; exact r15) k hk (hrip ▸ pc) (by rw [hreg]; exact rdi)
      (by rw [hreg]; exact rcx) (by rw [hreg]; exact rax) (by rw [hreg]; exact rsi)
      (by rw [hreg]; exact r8) (by rw [hreg]; exact rdx) (fun i hi => (hgb _).trans (zeros i hi))
  | memsetWords f_ms stk rsp retSlot rbx r12 r14 r15 pc k hk hk0 rdi rcx rsi rax r8 rdx zeros =>
    exact .memsetWords f_ms (stkEq.trans stk) (by rw [hreg]; exact rsp) (by rw [hmem]; exact retSlot)
      (by rw [hreg]; exact rbx) (by rw [hreg]; exact r12) (by rw [hreg]; exact r14)
      (by rw [hreg]; exact r15) (hrip ▸ pc) k hk (fun hp => hk0 (hrip ▸ hp))
      (by rw [hreg]; exact rdi) (fun hp => by rw [hreg]; exact rcx (hrip ▸ hp))
      (fun hp => by rw [hreg]; exact rsi (hrip ▸ hp)) (by rw [hreg]; exact rax)
      (by rw [hreg]; exact r8) (by rw [hreg]; exact rdx) (fun i hi => (hgb _).trans (zeros i hi))
  | memsetPost f_ms stk rsp retSlot rbx r12 r14 r15 pc hr8 hrcx zeros =>
    exact .memsetPost f_ms (stkEq.trans stk) (by rw [hreg]; exact rsp) (by rw [hmem]; exact retSlot)
      (by rw [hreg]; exact rbx) (by rw [hreg]; exact r12) (by rw [hreg]; exact r14)
      (by rw [hreg]; exact r15) (hrip ▸ pc) (fun hp => by rw [hreg]; exact hr8 (hrip ▸ hp))
      (fun hp => by rw [hreg]; exact hrcx (hrip ▸ hp)) (fun i hi => (hgb _).trans (zeros i hi))
  | fillHeader stk rsp rbx r12 r14 r15 pc st =>
    refine .fillHeader (stkEq.trans stk) (by rw [hreg]; exact rsp) (by rw [hreg]; exact rbx)
      (by rw [hreg]; exact r12) (by rw [hreg]; exact r14) (by rw [hreg]; exact r15) (hrip ▸ pc) ?_
    unfold FillHeaderState at st ⊢; rw [hrip]; simpa only [hreg, hflg, hgb] using st
  | memcmpPre f_mc stk hdr pc st =>
    refine .memcmpPre f_mc (stkEq.trans stk) (fun k hk => (hgb _).trans (hdr k hk)) (hrip ▸ pc) ?_
    unfold MemcmpPreState at st ⊢; rw [hrip]; simpa only [hreg, hflg, hmem, MemcmpSaved] using st
  | memcmpLoop f_mc stk hdr saved rsp rbp rsi rdx rcx r8 k hk matched pc st =>
    refine .memcmpLoop f_mc (stkEq.trans stk) (fun j hj => (hgb _).trans (hdr j hj)) (hms true saved)
      (by rw [hreg]; exact rsp) (by rw [hreg]; exact rbp) (by rw [hreg]; exact rsi)
      (by rw [hreg]; exact rdx) (by rw [hreg]; exact rcx) (by rw [hreg]; exact r8)
      k hk (fun i hi => by rw [hgb, hgb]; exact matched i hi) (hrip ▸ pc) ?_
    unfold MemcmpLoopState at st ⊢; rw [hrip]; simpa only [hreg, hflg, hmem, hgb] using st
  | memcmpTail f_mc stk saved allMatch rsp rbp pc hrcx hrcx0 hrax0 =>
    exact .memcmpTail f_mc (stkEq.trans stk) (hms true saved) (fun i hi => (hgb _).trans (allMatch i hi))
      (by rw [hreg]; exact rsp) (by rw [hreg]; exact rbp) (hrip ▸ pc)
      (fun hp => by rw [hreg]; exact hrcx (hrip ▸ hp))
      (fun hp => by rw [hreg]; exact hrcx0 (hrip ▸ hp))
      (fun hp => by rw [hreg]; exact hrax0 (hrip ▸ hp))
  | cmpBytes f_cb f_mc stk saved allMatch rsp retSlot rbp pc st =>
    refine .cmpBytes f_cb f_mc (stkEq.trans stk) (hms true saved) (fun i hi => (hgb _).trans (allMatch i hi))
      (by rw [hreg]; exact rsp) (by rw [hmem]; exact retSlot) (by rw [hreg]; exact rbp) (hrip ▸ pc) ?_
    unfold CmpBytesZeroState at st ⊢; rw [hrip]; simpa only [hreg, hflg] using st
  | memcmpMismatch f_mc stk saved rsp pc st =>
    exact .memcmpMismatch f_mc (stkEq.trans stk) (hms false saved) (by rw [hreg]; exact rsp) (hrip ▸ pc)
      (memcmpMismatch_of_regs hrip hflg hreg pc st)
  | memcmpEpilogue f_mc stk matched saved allMatch raxRes pc st =>
    refine .memcmpEpilogue f_mc (stkEq.trans stk) matched (hms matched saved)
      (fun hm i hi => (hgb _).trans (allMatch hm i hi)) (by rw [hreg]; exact raxRes) (hrip ▸ pc) ?_
    unfold MemcmpEpilogueState at st ⊢; rw [hrip]; simpa only [hreg] using st
  | postMemcmp stk matched allMatch regs pc raxRes zfRes =>
    exact .postMemcmp (stkEq.trans stk) matched (fun hm i hi => (hgb _).trans (allMatch hm i hi))
      (fun hm => by simpa only [hreg] using regs hm) (hrip ▸ pc)
      (fun hp => by rw [hreg]; exact raxRes (hrip ▸ hp))
      (fun hp => by rw [hflg]; exact zfRes (hrip ▸ hp))

/-! ### Step proofs per region -/

private theorem keep_stk {h s i u es} (kpc : gateKeepsFrames s.RIP.toNat = true) :
    callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
  rw [callStack_snoc, stackChange_of_keepPC (e := ⟨s, .run i, u, es⟩) kpc]; rfl

private theorem header_step_setup {base f_phase f_rec h s i u es}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_phase :: f_rec :: base)
    (rsp : s.regValue .rsp = 0x4479d0) (rbx : s.regValue .rbx = 0x44e040)
    (r14 : s.regValue .r14 = 0x4510c0) (r15 : s.regValue .r15 = 0x100000)
    (rcx : s.regValue .rcx = 0x100010)
    (pc : s.RIP ∈ ([0x40312d, 0x403135, 0x40313a, 0x40313c, 0x40313f] : List (BitVec 64)))
    (hdi : s.RIP ∈ ([0x403135, 0x40313a, 0x40313c, 0x40313f] : List (BitVec 64)) → s.regValue .rdi = 0x447bd4)
    (hdx : s.RIP ∈ ([0x40313a, 0x40313c, 0x40313f] : List (BitVec 64)) → s.regValue .rdx = 0xdc)
    (hsi : s.RIP ∈ ([0x40313c, 0x40313f] : List (BitVec 64)) → s.regValue .rsi = 0)
    (hr12 : s.RIP = 0x40313f → s.regValue .r12 = 0x100010) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc
  · -- 0x40312d: lea rdi, [rsp + 0x204]
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row40312d (fun _ => rfl) (fun _ => rfl) m active hpc step
    have ripU : u.RIP = 0x403135 := holds.rip
    have rdiU : u.regValue .rdi = 0x447bd4 := by
      have w := holds.writes; change u.regValue .rdi = s.regValue .rsp + 0x204 at w; rw [w, rsp]; decide
    have kp := kp_reg holds (d := 7) rfl
    refine ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.setup
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      ((kp 1 (by decide)).trans rcx) (by rw [ripU]; decide) (fun _ => rdiU)
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x403135 : BitVec 64) ∉ _) hm).elim)
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x403135 : BitVec 64) ∉ _) hm).elim)
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x403135 : BitVec 64) ≠ 0x40313f) hm).elim))⟩
  · -- 0x403135: mov edx, 0xdc
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row403135 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have ripU : u.RIP = 0x40313a := holds.rip
    have rdxU : u.regValue .rdx = 0xdc := holds.writes
    have kp := kp_reg holds (d := 2) rfl
    refine ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.setup
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      ((kp 1 (by decide)).trans rcx) (by rw [ripU]; decide)
      (fun _ => (kp 7 (by decide)).trans (hdi (by rw [hpc]; decide)))
      (fun _ => rdxU)
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x40313a : BitVec 64) ∉ _) hm).elim)
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x40313a : BitVec 64) ≠ 0x40313f) hm).elim))⟩
  · -- 0x40313a: xor esi, esi
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row40313a (fun _ => rfl) (fun _ => rfl) m active hpc step
    have ripU : u.RIP = 0x40313c := holds.rip
    have rsiU : u.regValue .rsi = 0 := by
      have w := holds.writes
      change u.regValue .rsi = ((s.regValue .rsi).setWidth 32 ^^^ (s.regValue .rsi).setWidth 32).setWidth 64 at w
      rw [w]; simp
    have kp := kp_reg holds (d := 6) rfl
    refine ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.setup
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      ((kp 1 (by decide)).trans rcx) (by rw [ripU]; decide)
      (fun _ => (kp 7 (by decide)).trans (hdi (by rw [hpc]; decide)))
      (fun _ => (kp 2 (by decide)).trans (hdx (by rw [hpc]; decide)))
      (fun _ => rsiU)
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x40313c : BitVec 64) ≠ 0x40313f) hm).elim))⟩
  · -- 0x40313c: mov r12, rcx
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row40313c (fun _ => rfl) (fun _ => rfl) m active hpc step
    have ripU : u.RIP = 0x40313f := holds.rip
    have r12U : u.regValue .r12 = 0x100010 := by
      have w := holds.writes; change u.regValue .r12 = s.regValue .rcx at w; exact w.trans rcx
    have kp := kp_reg holds (d := 12) rfl
    refine ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.setup
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      ((kp 1 (by decide)).trans rcx) (by rw [ripU]; decide)
      (fun _ => (kp 7 (by decide)).trans (hdi (by rw [hpc]; decide)))
      (fun _ => (kp 2 (by decide)).trans (hdx (by rw [hpc]; decide)))
      (fun _ => (kp 6 (by decide)).trans (hsi (by rw [hpc]; decide)))
      (fun _ => r12U))⟩
  · -- 0x40313f: call [rip + 0x41b3] (= memset at 0x4066d0)
    obtain ⟨esNil, selU, ripU, kp, rspU, slotU, extEq, hsub, stkU⟩ := weights_memset_call m active hpc i step
    have spVal : u.regValue .rsp = 0x4479c8 := by rw [rspU, rsp]; decide
    have slVal : memLoad u.external 0x4479c8 64 = 0x403145 := by
      have : s.regValue .rsp - 8 = 0x4479c8 := by rw [rsp]; decide
      rwa [this] at slotU
    have bnd : HeaderWriteBound (pid1Stores s i) := fun p hp =>
      writeBytes_mem_bounds (by rw [rsp]; decide) (by rw [rsp]; decide) p (hsub p hp)
    refine ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.memsetPre _ (stk ▸ stkU)
      spVal slVal ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans (hr12 hpc))
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      ((kp 7 (by decide)).trans (hdi (by rw [hpc]; decide)))
      (by rw [ripU]; decide) ?_)⟩
    unfold MemsetPreRegs; rw [ripU]
    exact ⟨(kp 2 (by decide)).trans (hdx (by rw [hpc]; decide)),
      (kp 6 (by decide)).trans (hsi (by rw [hpc]; decide))⟩

set_option maxHeartbeats 800000 in
private theorem header_step_memsetPre {base f_phase f_rec h s i u es f_ms}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_ms :: f_phase :: f_rec :: base)
    (rsp : s.regValue .rsp = 0x4479c8) (retSlot : memLoad s.external 0x4479c8 64 = 0x403145)
    (rbx : s.regValue .rbx = 0x44e040) (r12 : s.regValue .r12 = 0x100010)
    (r14 : s.regValue .r14 = 0x4510c0) (r15 : s.regValue .r15 = 0x100000)
    (rdi : s.regValue .rdi = 0x447bd4)
    (pc : s.RIP ∈ ([0x4066d0, 0x4066d3, 0x4066d6, 0x4066da, 0x4066e4, 0x4066e8, 0x4066ea,
        0x4066ec, 0x4066ef, 0x4066f2, 0x4066f6, 0x4066f9, 0x4066fc, 0x406700] : List (BitVec 64)))
    (st : MemsetPreRegs s) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  have mkPre {nxt : BitVec 64} (esNil : es = []) (selU : Control.selected u) (extEq : u.external = s.external)
      (kpc : gateKeepsFrames s.RIP.toNat = true) (ripU : u.RIP = nxt)
      (hsp : u.regValue .rsp = 0x4479c8) (hbx : u.regValue .rbx = 0x44e040)
      (hr12 : u.regValue .r12 = 0x100010) (hr14 : u.regValue .r14 = 0x4510c0)
      (hr15 : u.regValue .r15 = 0x100000) (hdi : u.regValue .rdi = 0x447bd4)
      (hin : nxt ∈ ([0x4066d0, 0x4066d3, 0x4066d6, 0x4066da, 0x4066e4, 0x4066e8, 0x4066ea,
          0x4066ec, 0x4066ef, 0x4066f2, 0x4066f6, 0x4066f9, 0x4066fc, 0x406700] : List (BitVec 64)))
      (stU : MemsetPreRegs u) :
      es = [] ∧ Control.selected u ∧
      (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
        backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
      HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u :=
    ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩,
      .stay (.memsetPre f_ms ((keep_stk kpc).trans stk) hsp (extEq ▸ retSlot) hbx hr12 hr14 hr15 hdi (ripU ▸ hin) stU)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x4066d0: mov r8, rdx
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066d0 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 8) rfl
    have r8U : u.regValue .r8 = 0xdc := by have w := holds.writes; exact w.trans st.1
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) ((kp 7 (by decide)).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨r8U, (kp 6 (by decide)).trans st.2⟩)
  · -- 0x4066d3: mov rdx, rdi
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066d3 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 2) rfl
    have rdxU : u.regValue .rdx = 0x447bd4 := by have w := holds.writes; exact w.trans rdi
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) ((kp 7 (by decide)).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨(kp 8 (by decide)).trans st.1, rdxU, (kp 6 (by decide)).trans st.2⟩)
  · -- 0x4066d6: movzx ecx, sil
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066d6 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 1) rfl
    have rcxU : u.regValue .rcx = 0 := by
      have w := holds.writes; change u.regValue .rcx = ((s.regValue .rsi).setWidth 8).setWidth 64 at w
      rw [w, st.2.2]; decide
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) ((kp 7 (by decide)).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨(kp 8 (by decide)).trans st.1, (kp 2 (by decide)).trans st.2.1, rcxU⟩)
  · -- 0x4066da: movabs rax, 0x0101010101010101
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066da (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) ((kp 7 (by decide)).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨(kp 8 (by decide)).trans st.1, (kp 2 (by decide)).trans st.2.1, (kp 1 (by decide)).trans st.2.2, holds.writes⟩)
  · -- 0x4066e4: imul rax, rcx
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066e4 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    have raxU : u.regValue .rax = 0 := by
      have w := holds.writes
      change u.regValue .rax = BitVec.ofInt 64 ((s.regValue .rax).toInt * (s.regValue .rcx).toInt) at w
      rw [w, st.2.2.1, st.2.2.2]; decide
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) ((kp 7 (by decide)).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨(kp 8 (by decide)).trans st.1, (kp 2 (by decide)).trans st.2.1, raxU⟩)
  · -- 0x4066e8: mov ecx, edx
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066e8 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 1) rfl
    have rcxU : u.regValue .rcx = 0x447bd4 := by
      have w := holds.writes; change u.regValue .rcx = ((s.regValue .rdx).setWidth 32).setWidth 64 at w
      rw [w, st.2.1]; decide
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) ((kp 7 (by decide)).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨(kp 8 (by decide)).trans st.1, (kp 2 (by decide)).trans st.2.1, (kp 0 (by decide)).trans st.2.2, rcxU⟩)
  · -- 0x4066ea: neg ecx
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066ea (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 1) rfl
    have rcxU : u.regValue .rcx = 0xffbb842c := by
      have w := holds.writes; change u.regValue .rcx = (-(s.regValue .rcx).setWidth 32).setWidth 64 at w
      rw [w, st.2.2.2]; decide
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) ((kp 7 (by decide)).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨(kp 8 (by decide)).trans st.1, (kp 2 (by decide)).trans st.2.1, (kp 0 (by decide)).trans st.2.2.1, rcxU⟩)
  · -- 0x4066ec: and ecx, 7
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066ec (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 1) rfl
    have rcxU : u.regValue .rcx = 4 := by
      have w := holds.writes; change u.regValue .rcx = (((s.regValue .rcx).setWidth 32) &&& (BitVec.signExtend 32 (7 : BitVec 8))).setWidth 64 at w
      rw [w, st.2.2.2]; decide
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) ((kp 7 (by decide)).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨(kp 8 (by decide)).trans st.1, (kp 2 (by decide)).trans st.2.1, (kp 0 (by decide)).trans st.2.2.1, rcxU⟩)
  · -- 0x4066ef: cmp r8, rcx
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066ef (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have flg : condHolds 2 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).CF = false
      have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec (s.regValue .r8) (s.regValue .rcx)).CF := holds.flags.1
      rw [cf, st.1, st.2.2.2]; decide
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4).trans rsp) ((kp 3).trans rbx) ((kp 12).trans r12)
      ((kp 14).trans r14) ((kp 15).trans r15) ((kp 7).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨(kp 8).trans st.1, (kp 2).trans st.2.1, (kp 0).trans st.2.2.1, (kp 1).trans st.2.2.2, flg⟩)
  · -- 0x4066f2: cmovb rcx, r8 (cond 2 = false -> rcx unchanged = 4)
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066f2 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 1) rfl
    have rcxU : u.regValue .rcx = 4 := by
      have w := holds.writes
      change u.regValue .rcx = (if condHolds 2 (StatusFlags.ofRFLAGS s.RFLAGS) then s.regValue .r8 else s.regValue .rcx) at w
      rw [w, st.2.2.2.2]; exact st.2.2.2.1
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) ((kp 7 (by decide)).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨(kp 8 (by decide)).trans st.1, (kp 2 (by decide)).trans st.2.1, (kp 0 (by decide)).trans st.2.2.1, rcxU⟩)
  · -- 0x4066f6: sub r8, rcx
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066f6 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 8) rfl
    have r8U : u.regValue .r8 = 0xd8 := by
      have w := holds.writes; change u.regValue .r8 = s.regValue .r8 - s.regValue .rcx at w
      rw [w, st.1, st.2.2.2]; decide
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) ((kp 7 (by decide)).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨r8U, (kp 2 (by decide)).trans st.2.1, (kp 0 (by decide)).trans st.2.2.1, (kp 1 (by decide)).trans st.2.2.2⟩)
  · -- 0x4066f9: mov rsi, r8
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066f9 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 6) rfl
    have rsiU : u.regValue .rsi = 0xd8 := by have w := holds.writes; exact w.trans st.1
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) ((kp 7 (by decide)).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨(kp 8 (by decide)).trans st.1, (kp 2 (by decide)).trans st.2.1, (kp 0 (by decide)).trans st.2.2.1, (kp 1 (by decide)).trans st.2.2.2, rsiU⟩)
  · -- 0x4066fc: shr rsi, 3
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4066fc (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 6) rfl
    have rsiU : u.regValue .rsi = 27 := by
      have w := holds.writes; change u.regValue .rsi = s.regValue .rsi >>> (3 % 64) at w
      rw [w, st.2.2.2.2]; decide
    exact mkPre esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) ((kp 7 (by decide)).trans rdi)
      (by decide) (by unfold MemsetPreRegs; rw [rip0]; exact ⟨(kp 8 (by decide)).trans st.1, (kp 2 (by decide)).trans st.2.1, (kp 0 (by decide)).trans st.2.2.1, (kp 1 (by decide)).trans st.2.2.2.1, rsiU⟩)
  · -- 0x406700: and r8d, 7 -> enters memsetAlign (k = 0)
    unfold MemsetPreRegs at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406700 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 8) rfl
    have r8U : u.regValue .r8 = 0 := by
      have w := holds.writes; change u.regValue .r8 = (((s.regValue .r8).setWidth 32) &&& (BitVec.signExtend 32 (7 : BitVec 8))).setWidth 64 at w
      rw [w, st.1]; decide
    refine ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memsetAlign f_ms
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) (extEq ▸ retSlot) ((kp 3 (by decide)).trans rbx)
      ((kp 12 (by decide)).trans r12) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      0 (by omega) rip0 ((kp 7 (by decide)).trans rdi)
      ((kp 1 (by decide)).trans st.2.2.2.1) ((kp 0 (by decide)).trans st.2.2.1)
      ((kp 6 (by decide)).trans st.2.2.2.2) r8U ((kp 2 (by decide)).trans st.2.1) (fun _ h => by omega))⟩

private theorem header_step_memsetAlign {base f_phase f_rec h s i u es f_ms k}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_ms :: f_phase :: f_rec :: base)
    (rsp : s.regValue .rsp = 0x4479c8) (retSlot : memLoad s.external 0x4479c8 64 = 0x403145)
    (rbx : s.regValue .rbx = 0x44e040) (r12 : s.regValue .r12 = 0x100010)
    (r14 : s.regValue .r14 = 0x4510c0) (r15 : s.regValue .r15 = 0x100000)
    (hk : k ≤ 4) (pc : s.RIP = 0x406704)
    (rdi : s.regValue .rdi = BitVec.ofNat 64 (0x447bd4 + k))
    (rcx : s.regValue .rcx = BitVec.ofNat 64 (4 - k))
    (rax : s.regValue .rax = 0) (rsi : s.regValue .rsi = 27) (r8 : s.regValue .r8 = 0)
    (rdx : s.regValue .rdx = 0x447bd4)
    (zeros : ∀ j < k, Control.gateByte s (0x447bd4 + j) = some 0) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨esNil, selU, holds, extEq, hstores⟩ := weights_memset_stos_step m active .align pc i step
  have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_ms :: f_phase :: f_rec :: base :=
    (keep_stk (by rw [pc]; decide +kernel)).trans stk
  by_cases hdone : k = 4
  · subst hdone
    have rcx0 : X86Proofs.rcx.read (attemptState s i.bits) = 0 := by
      change s.regValue .rcx = 0; simpa using rcx
    simp only [WeightsMemsetRep.width, WeightsMemsetRep.pc, WeightsMemsetRep.code, List.length_cons,
      List.length_nil, repStosStepEffect, rcx0, ↓reduceIte] at holds hstores
    have extSame : u.external = s.external := by rw [extEq, hstores]; rfl
    have kp := fun r (h7 : r ≠ 7) (h1 : r ≠ 1) => kp_reg2 holds 7 1 rfl r h7 h1
    have ripU : u.RIP = 0x406706 := holds.rip
    have rdiU : u.regValue .rdi = BitVec.ofNat 64 (0x447bd8 + 8 * 0) := by
      have hw : u.regValue .rdi = s.regValue .rdi := holds.writes.1
      rw [hw, rdi]
    exact ⟨esNil, selU, ⟨[], by simp, extSame.trans (nil_stores_ext s)⟩, .stay (.memsetWords f_ms stkU
      ((kp 4 (by decide) (by decide)).trans rsp) (extSame ▸ retSlot) ((kp 3 (by decide) (by decide)).trans rbx)
      ((kp 12 (by decide) (by decide)).trans r12) ((kp 14 (by decide) (by decide)).trans r14)
      ((kp 15 (by decide) (by decide)).trans r15) (.inl ripU) 0 (by omega) (fun _ => rfl)
      rdiU (fun h => by rw [ripU] at h; cases h) (fun _ => (kp 6 (by decide) (by decide)).trans rsi)
      ((kp 0 (by decide) (by decide)).trans rax) ((kp 8 (by decide) (by decide)).trans r8)
      ((kp 2 (by decide) (by decide)).trans rdx)
      (fun j hj => (gateByte_of_ext extSame _).trans (zeros j hj)))⟩
  · have hlt : k < 4 := by omega
    have rcxNz : X86Proofs.rcx.read (attemptState s i.bits) ≠ 0 := by
      intro hz; change s.regValue .rcx = 0 at hz; rw [rcx] at hz
      have := congrArg BitVec.toNat hz; rw [BitVec.toNat_ofNat] at this
      change (4 - k) % 2 ^ 64 = 0 at this; omega
    simp only [WeightsMemsetRep.width, WeightsMemsetRep.pc, WeightsMemsetRep.code, List.length_cons,
      List.length_nil, repStosStepEffect, rcxNz, ↓reduceIte] at holds hstores
    have kp : ∀ r : BitVec 5, r ≠ 1 → r ≠ 7 → u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r h1 h7 =>
      holds.agrees.agree (.reg r) (by
        intro hm; simp only [repStosIterEffect_components, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm | hm | hm
        · exact h7 (Component.reg.inj hm)
        · exact h1 (Component.reg.inj hm)
        · cases hm
        · cases hm) rfl
    have rdiNat : (s.regValue .rdi).toNat = 0x447bd4 + k := by
      rw [rdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hstEq : pid1Stores s i = [(0x447bd4 + k, 0)] := by
      rw [hstores]
      simp only [repStosIterEffect, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
        writeBytes]
      rw [show 8 * 1 / 8 = 1 from rfl, List.range_one]
      simp only [List.map_cons, List.map_nil, BitVec.add_zero]
      change [((s.regValue .rdi).toNat, UInt8.ofNat (((s.regValue .rax).setWidth 8).toNat >>> 0))] = _
      rw [rdiNat, rax]; rfl
    have bnd : HeaderWriteBound (pid1Stores s i) := by
      rw [hstEq]; intro p hp; obtain rfl := List.mem_singleton.mp hp; dsimp only; omega
    have retSlotU : memLoad u.external 0x4479c8 64 = 0x403145 :=
      (memLoad_preserved_by_stores m active extEq (by decide) (by decide) (fun p hp => by
        rw [hstEq] at hp; obtain rfl := List.mem_singleton.mp hp; dsimp only
        change 0x447bd4 + k < 0x4479c8 ∨ 0x4479c8 + 8 ≤ 0x447bd4 + k; omega)).trans retSlot
    have byteAtK : Control.gateByte u (0x447bd4 + k) = some 0 := by
      have hw := holds.writes.2.2
      change memLoad u.external (s.regValue .rdi) 8 = (s.regValue .rax).setWidth 8 at hw
      rw [rax] at hw
      have hb := bss_word_byte_after_stores m active extEq (s.regValue .rdi) (0 : BitVec 8) hw 0 (by decide) (by omega) (by omega)
      rw [rdiNat, Nat.add_zero, show storedByte (0 : BitVec 8) 0 = 0 by decide] at hb
      exact hb
    have zerosU : ∀ j < k + 1, Control.gateByte u (0x447bd4 + j) = some 0 := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact byteAtK
      · exact (gateByte_applyByteStores_outside m active extEq (fun p hp => by
          rw [hstEq] at hp; obtain rfl := List.mem_singleton.mp hp; dsimp only; omega)).trans (zeros j (by omega))
    have rdiU : u.regValue .rdi = BitVec.ofNat 64 (0x447bd4 + (k + 1)) := by
      have hw := holds.writes.1; change u.regValue .rdi = s.regValue .rdi + 1 at hw
      rw [hw, rdi]; apply BitVec.toNat_inj.mp; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have rcxU : u.regValue .rcx = BitVec.ofNat 64 (4 - (k + 1)) := by
      have hw := holds.writes.2.1; change u.regValue .rcx = s.regValue .rcx - 1 at hw
      rw [hw, rcx]; apply BitVec.toNat_inj.mp
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      change (2 ^ 64 - 1 + (4 - k) % 2 ^ 64) % 2 ^ 64 = (4 - (k + 1)) % 2 ^ 64; omega
    have ripH := holds.rip
    change u.RIP = (if s.regValue .rcx - 1 = 0 then (0x406704 : BitVec 64) + 2 else 0x406704) at ripH
    by_cases hlast : k = 3
    · subst hlast
      have hsub0 : s.regValue .rcx - 1 = 0 := by rw [rcx]; decide
      simp only [hsub0, ↓reduceIte] at ripH
      have rdiEnd : u.regValue .rdi = BitVec.ofNat 64 (0x447bd8 + 8 * 0) := by simpa using rdiU
      exact ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.memsetWords f_ms stkU
        ((kp 4 (by decide) (by decide)).trans rsp) retSlotU
        ((kp 3 (by decide) (by decide)).trans rbx) ((kp 12 (by decide) (by decide)).trans r12)
        ((kp 14 (by decide) (by decide)).trans r14) ((kp 15 (by decide) (by decide)).trans r15)
        (.inl ripH) 0 (by omega) (fun _ => rfl) rdiEnd
        (fun h => by rw [ripH] at h; cases h) (fun _ => (kp 6 (by decide) (by decide)).trans rsi)
        ((kp 0 (by decide) (by decide)).trans rax) ((kp 8 (by decide) (by decide)).trans r8)
        ((kp 2 (by decide) (by decide)).trans rdx) zerosU)⟩
    · have hsubNz : s.regValue .rcx - 1 ≠ 0 := by
        rw [rcx]; intro h0; have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
        change (2 ^ 64 - 1 + (4 - k) % 2 ^ 64) % 2 ^ 64 = 0 at this; omega
      simp only [hsubNz, ↓reduceIte] at ripH
      exact ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.memsetAlign f_ms stkU
        ((kp 4 (by decide) (by decide)).trans rsp) retSlotU
        ((kp 3 (by decide) (by decide)).trans rbx) ((kp 12 (by decide) (by decide)).trans r12)
        ((kp 14 (by decide) (by decide)).trans r14) ((kp 15 (by decide) (by decide)).trans r15)
        (k + 1) (by omega) ripH rdiU rcxU
        ((kp 0 (by decide) (by decide)).trans rax) ((kp 6 (by decide) (by decide)).trans rsi)
        ((kp 8 (by decide) (by decide)).trans r8) ((kp 2 (by decide) (by decide)).trans rdx) zerosU)⟩

private theorem header_step_memsetWords {base f_phase f_rec h s i u es f_ms k}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_ms :: f_phase :: f_rec :: base)
    (rsp : s.regValue .rsp = 0x4479c8) (retSlot : memLoad s.external 0x4479c8 64 = 0x403145)
    (rbx : s.regValue .rbx = 0x44e040) (r12 : s.regValue .r12 = 0x100010)
    (r14 : s.regValue .r14 = 0x4510c0) (r15 : s.regValue .r15 = 0x100000)
    (pc : s.RIP = 0x406706 ∨ s.RIP = 0x406709)
    (hk : k ≤ 27) (hk0 : s.RIP = 0x406706 → k = 0)
    (rdi : s.regValue .rdi = BitVec.ofNat 64 (0x447bd8 + 8 * k))
    (rcx : s.RIP = 0x406709 → s.regValue .rcx = BitVec.ofNat 64 (27 - k))
    (rsi : s.RIP = 0x406706 → s.regValue .rsi = 27)
    (rax : s.regValue .rax = 0) (r8 : s.regValue .r8 = 0) (rdx : s.regValue .rdx = 0x447bd4)
    (zeros : ∀ j < 4 + 8 * k, Control.gateByte s (0x447bd4 + j) = some 0) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  rcases pc with h06 | h09
  · -- 0x406706: mov rcx, rsi
    obtain rfl := hk0 h06
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406706 (fun _ => rfl) (fun _ => rfl) m active h06 step
    have kp := kp_reg holds (d := 1) rfl
    have rcxU : u.regValue .rcx = BitVec.ofNat 64 27 := holds.writes.trans (rsi h06)
    have ripU : u.RIP = 0x406709 := holds.rip
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memsetWords f_ms
      ((keep_stk (by rw [h06]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) (extEq ▸ retSlot) ((kp 3 (by decide)).trans rbx)
      ((kp 12 (by decide)).trans r12) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      (.inr ripU) 0 (by omega) (fun _ => rfl)
      ((kp 7 (by decide)).trans rdi) (fun _ => rcxU) (fun h => by rw [ripU] at h; cases h)
      ((kp 0 (by decide)).trans rax) ((kp 8 (by decide)).trans r8) ((kp 2 (by decide)).trans rdx)
      (fun j hj => (gateByte_of_ext extEq _).trans (zeros j hj)))⟩
  · -- 0x406709: rep stosq
    have rcxS := rcx h09
    obtain ⟨esNil, selU, holds, extEq, hstores⟩ := weights_memset_stos_step m active .words h09 i step
    have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_ms :: f_phase :: f_rec :: base :=
      (keep_stk (by rw [h09]; decide +kernel)).trans stk
    by_cases hdone : k = 27
    · subst hdone
      have rcx0 : X86Proofs.rcx.read (attemptState s i.bits) = 0 := by change s.regValue .rcx = 0; simpa using rcxS
      simp only [WeightsMemsetRep.width, WeightsMemsetRep.pc, WeightsMemsetRep.code, List.length_cons,
        List.length_nil, repStosStepEffect, rcx0, ↓reduceIte] at holds hstores
      have extSame : u.external = s.external := by rw [extEq, hstores]; rfl
      have kp := fun r (h7 : r ≠ 7) (h1 : r ≠ 1) => kp_reg2 holds 7 1 rfl r h7 h1
      have ripU : u.RIP = 0x40670c := holds.rip
      exact ⟨esNil, selU, ⟨[], by simp, extSame.trans (nil_stores_ext s)⟩, .stay (.memsetPost f_ms stkU
        ((kp 4 (by decide) (by decide)).trans rsp) (extSame ▸ retSlot) ((kp 3 (by decide) (by decide)).trans rbx)
        ((kp 12 (by decide) (by decide)).trans r12) ((kp 14 (by decide) (by decide)).trans r14)
        ((kp 15 (by decide) (by decide)).trans r15) (by rw [ripU]; decide)
        (fun _ => (kp 8 (by decide) (by decide)).trans r8) (fun h => by rw [ripU] at h; cases h)
        (fun j hj => (gateByte_of_ext extSame _).trans (zeros j hj)))⟩
    · have hlt : k < 27 := by omega
      have rcxNz : X86Proofs.rcx.read (attemptState s i.bits) ≠ 0 := by
        intro hz; change s.regValue .rcx = 0 at hz; rw [rcxS] at hz
        have := congrArg BitVec.toNat hz; rw [BitVec.toNat_ofNat] at this
        change (27 - k) % 2 ^ 64 = 0 at this; omega
      simp only [WeightsMemsetRep.width, WeightsMemsetRep.pc, WeightsMemsetRep.code, List.length_cons,
        List.length_nil, repStosStepEffect, rcxNz, ↓reduceIte] at holds hstores
      have kp : ∀ r : BitVec 5, r ≠ 1 → r ≠ 7 → u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r h1 h7 =>
        holds.agrees.agree (.reg r) (by
          intro hm; simp only [repStosIterEffect_components, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm | hm | hm
          · exact h7 (Component.reg.inj hm)
          · exact h1 (Component.reg.inj hm)
          · cases hm
          · cases hm) rfl
      have rdiNat : (s.regValue .rdi).toNat = 0x447bd8 + 8 * k := by
        rw [rdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hstEq : pid1Stores s i = writeBytes ⟨(Operand.mem (s.regValue .rdi) : Operand 64), (0 : BitVec 64)⟩ := by
        rw [hstores]
        simp only [repStosIterEffect, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, writeBytes]
        change (List.range 8).map (fun j => ((s.regValue .rdi + BitVec.ofNat 64 j).toNat,
          UInt8.ofNat (((s.regValue .rax).setWidth 64).toNat >>> (8 * j)))) = _
        rw [rax]; rfl
      have bnd : HeaderWriteBound (pid1Stores s i) := by
        rw [hstEq]; exact writeBytes_mem_bounds (by omega) (by omega)
      have retSlotU : memLoad u.external 0x4479c8 64 = 0x403145 :=
        (memLoad_preserved_by_stores m active extEq (by decide) (by decide) (fun p hp => by
          rw [hstEq] at hp
          simp only [writeBytes, List.mem_map, List.mem_range] at hp
          obtain ⟨idx, hidx, rfl⟩ := hp
          have ha : (s.regValue .rdi + BitVec.ofNat 64 idx).toNat = 0x447bd8 + 8 * k + idx := by
            rw [BitVec.toNat_add, rdiNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp only; rw [ha]
          change 0x447bd8 + 8 * k + idx < 0x4479c8 ∨ 0x4479c8 + 8 ≤ 0x447bd8 + 8 * k + idx; omega)).trans retSlot
      have zerosU : ∀ j < 4 + 8 * (k + 1), Control.gateByte u (0x447bd4 + j) = some 0 := by
        intro j hj
        by_cases hnew : 4 + 8 * k ≤ j
        · have hw := holds.writes.2.2
          change memLoad u.external (s.regValue .rdi) 64 = (s.regValue .rax).setWidth 64 at hw
          rw [rax] at hw
          have hb := bss_word_byte_after_stores m active extEq (s.regValue .rdi) (0 : BitVec 64) hw (j - (4 + 8 * k))
            (by omega) (by omega) (by omega)
          have haddr : (s.regValue .rdi).toNat + (j - (4 + 8 * k)) = 0x447bd4 + j := by omega
          rw [haddr] at hb
          have hsb : storedByte (0 : BitVec 64) (j - (4 + 8 * k)) = 0 := by
            simp [storedByte]
          rwa [hsb] at hb
        · exact (gateByte_applyByteStores_outside m active extEq (fun p hp => by
            rw [hstEq] at hp
            exact writeBytes_mem_ne (by omega) (by omega) p hp)).trans (zeros j (by omega))
      have rdiU : u.regValue .rdi = BitVec.ofNat 64 (0x447bd8 + 8 * (k + 1)) := by
        have hw := holds.writes.1; change u.regValue .rdi = s.regValue .rdi + 8 at hw
        rw [hw, rdi]; apply BitVec.toNat_inj.mp; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have rcxU : u.regValue .rcx = BitVec.ofNat 64 (27 - (k + 1)) := by
        have hw := holds.writes.2.1; change u.regValue .rcx = s.regValue .rcx - 1 at hw
        rw [hw, rcxS]; apply BitVec.toNat_inj.mp
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        change (2 ^ 64 - 1 + (27 - k) % 2 ^ 64) % 2 ^ 64 = (27 - (k + 1)) % 2 ^ 64; omega
      have ripH := holds.rip
      change u.RIP = (if s.regValue .rcx - 1 = 0 then (0x406709 : BitVec 64) + 3 else 0x406709) at ripH
      by_cases hlast : k = 26
      · subst hlast
        have hsub0 : s.regValue .rcx - 1 = 0 := by rw [rcxS]; decide
        simp only [hsub0, ↓reduceIte] at ripH
        exact ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.memsetPost f_ms stkU
          ((kp 4 (by decide) (by decide)).trans rsp) retSlotU
          ((kp 3 (by decide) (by decide)).trans rbx) ((kp 12 (by decide) (by decide)).trans r12)
          ((kp 14 (by decide) (by decide)).trans r14) ((kp 15 (by decide) (by decide)).trans r15)
          (by rw [ripH]; decide) (fun _ => (kp 8 (by decide) (by decide)).trans r8)
          (fun h => by rw [ripH] at h; cases h) zerosU)⟩
      · have hsubNz : s.regValue .rcx - 1 ≠ 0 := by
          rw [rcxS]; intro h0; have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
          change (2 ^ 64 - 1 + (27 - k) % 2 ^ 64) % 2 ^ 64 = 0 at this; omega
        simp only [hsubNz, ↓reduceIte] at ripH
        exact ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.memsetWords f_ms stkU
          ((kp 4 (by decide) (by decide)).trans rsp) retSlotU
          ((kp 3 (by decide) (by decide)).trans rbx) ((kp 12 (by decide) (by decide)).trans r12)
          ((kp 14 (by decide) (by decide)).trans r14) ((kp 15 (by decide) (by decide)).trans r15)
          (.inr ripH) (k + 1) (by omega) (fun h => by rw [ripH] at h; cases h)
          rdiU (fun _ => rcxU) (fun h => by rw [ripH] at h; cases h)
          ((kp 0 (by decide) (by decide)).trans rax) ((kp 8 (by decide) (by decide)).trans r8)
          ((kp 2 (by decide) (by decide)).trans rdx) zerosU)⟩

private theorem header_step_memsetPost {base f_phase f_rec h s i u es f_ms}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_ms :: f_phase :: f_rec :: base)
    (rsp : s.regValue .rsp = 0x4479c8) (retSlot : memLoad s.external 0x4479c8 64 = 0x403145)
    (rbx : s.regValue .rbx = 0x44e040) (r12 : s.regValue .r12 = 0x100010)
    (r14 : s.regValue .r14 = 0x4510c0) (r15 : s.regValue .r15 = 0x100000)
    (pc : s.RIP ∈ ([0x40670c, 0x40670f, 0x406711, 0x406714] : List (BitVec 64)))
    (hr8 : s.RIP = 0x40670c → s.regValue .r8 = 0)
    (hrcx : s.RIP = 0x40670f → s.regValue .rcx = 0)
    (zeros : ∀ j < 220, Control.gateByte s (0x447bd4 + j) = some 0) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc
  · -- 0x40670c: mov rcx, r8
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40670c (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 1) rfl
    have ripU : u.RIP = 0x40670f := holds.rip
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memsetPost f_ms
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) (extEq ▸ retSlot) ((kp 3 (by decide)).trans rbx)
      ((kp 12 (by decide)).trans r12) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      (by rw [ripU]; decide) (fun h => by rw [ripU] at h; cases h)
      (fun _ => holds.writes.trans (hr8 hpc)) (fun j hj => (gateByte_of_ext extEq _).trans (zeros j hj)))⟩
  · -- 0x40670f: rep stosb (rcx = 0)
    obtain ⟨esNil, selU, holds, extEq, hstores⟩ := weights_memset_stos_step m active .tail hpc i step
    have rcx0 : X86Proofs.rcx.read (attemptState s i.bits) = 0 := hr8 |> fun _ => hrcx hpc
    simp only [WeightsMemsetRep.width, WeightsMemsetRep.pc, WeightsMemsetRep.code, List.length_cons,
      List.length_nil, repStosStepEffect, rcx0, ↓reduceIte] at holds hstores
    have extSame : u.external = s.external := by rw [extEq, hstores]; rfl
    have kp := fun r (h7 : r ≠ 7) (h1 : r ≠ 1) => kp_reg2 holds 7 1 rfl r h7 h1
    have ripU : u.RIP = 0x406711 := holds.rip
    exact ⟨esNil, selU, ⟨[], by simp, extSame.trans (nil_stores_ext s)⟩, .stay (.memsetPost f_ms
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide) (by decide)).trans rsp) (extSame ▸ retSlot) ((kp 3 (by decide) (by decide)).trans rbx)
      ((kp 12 (by decide) (by decide)).trans r12) ((kp 14 (by decide) (by decide)).trans r14)
      ((kp 15 (by decide) (by decide)).trans r15) (by rw [ripU]; decide)
      (fun h => by rw [ripU] at h; cases h) (fun h => by rw [ripU] at h; cases h)
      (fun j hj => (gateByte_of_ext extSame _).trans (zeros j hj)))⟩
  · -- 0x406711: mov rax, rdx
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406711 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    have ripU : u.RIP = 0x406714 := holds.rip
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memsetPost f_ms
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) (extEq ▸ retSlot) ((kp 3 (by decide)).trans rbx)
      ((kp 12 (by decide)).trans r12) ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15)
      (by rw [ripU]; decide) (fun h => by rw [ripU] at h; cases h) (fun h => by rw [ripU] at h; cases h)
      (fun j hj => (gateByte_of_ext extEq _).trans (zeros j hj)))⟩
  · -- 0x406714: ret -> 0x403145 (fillHeader)
    obtain ⟨esNil, selU, ripU, rspU, extEq, kp, stkU⟩ :=
      weights_ret_regs (by decide) m active hpc step
    have ripVal : u.RIP = 0x403145 := by rw [ripU, rsp]; exact retSlot
    have spVal : u.regValue .rsp = 0x4479d0 := by rw [rspU, rsp]; decide
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.fillHeader
      (by rw [stkU, stk]; rfl) spVal ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) (by rw [ripVal]; decide)
      (by unfold FillHeaderState; rw [ripVal]; exact fun j hj => (gateByte_of_ext extEq _).trans (zeros j hj)))⟩

set_option maxHeartbeats 800000 in
private theorem header_step_fillHeader {base f_phase f_rec h s i u es}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_phase :: f_rec :: base)
    (rsp : s.regValue .rsp = 0x4479d0) (rbx : s.regValue .rbx = 0x44e040)
    (r12 : s.regValue .r12 = 0x100010) (r14 : s.regValue .r14 = 0x4510c0)
    (r15 : s.regValue .r15 = 0x100000)
    (pc : s.RIP ∈ ([0x403145, 0x40314f, 0x403157, 0x403161, 0x403169, 0x403173,
        0x40317b, 0x403185, 0x40318d, 0x403198, 0x4031a0, 0x4031a7,
        0x4031ad, 0x4031b5, 0x4031ba, 0x4031bd] : List (BitVec 64)))
    (st : FillHeaderState s) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  -- Helper for the 4 qword stores at `rsp + off` (`0x447bb0 + 8*idx`).
  have qwordStore {row : GateEffectSite} {off : BitVec 32} {imm : BitVec 64} {idx : Nat} {nxt : BitVec 64}
      (hpc : s.RIP = row.pc) (heff : ∀ st', row.effect st' = movM64R64Effect row.pc 0 (.sib 4 none 0 (.d32 off)) st')
      (hrip : row.pc + 8 = nxt) (hoff : (0x4479d0 : BitVec 64) + BitVec.signExtend 64 off = BitVec.ofNat 64 (0x447bb0 + 8 * idx))
      (hidx : idx < 4) (hrax : s.regValue .rax = imm)
      (hspec : ∀ j < 8, storedByte imm j = expectedHeaderByte (8 * idx + j))
      (hz : ∀ k < 220, Control.gateByte s (0x447bd4 + k) = some 0)
      (hprev : ∀ k < 8 * idx, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k))
      (kpc : gateKeepsFrames s.RIP.toNat = true)
      (hin : nxt ∈ ([0x403145, 0x40314f, 0x403157, 0x403161, 0x403169, 0x403173,
          0x40317b, 0x403185, 0x40318d, 0x403198, 0x4031a0, 0x4031a7,
          0x4031ad, 0x4031b5, 0x4031ba, 0x4031bd] : List (BitVec 64)))
      (mkSt : (∀ k < 220, Control.gateByte u (0x447bd4 + k) = some 0) →
              (∀ k < 8 * (idx + 1), Control.gateByte u (0x447bb0 + k) = some (expectedHeaderByte k)) →
              u.RIP = nxt → FillHeaderState u) :
      es = [] ∧ Control.selected u ∧
      (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
        backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
      HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
    obtain ⟨esNil, selU, holds, extEq, hstores⟩ := mem_row_step row m active hpc step
    rw [heff] at holds hstores
    have addrEq : (AddrMode.sib 4 none 0 (.d32 off)).addr (attemptState s i.bits) (row.pc + 8) =
        BitVec.ofNat 64 (0x447bb0 + 8 * idx) := by
      change s.regValue .rsp + BitVec.signExtend 64 off = _; rw [rsp]; exact hoff
    have hstEq : pid1Stores s i = writeBytes ⟨(Operand.mem (BitVec.ofNat 64 (0x447bb0 + 8 * idx)) : Operand 64), imm⟩ := by
      rw [hstores]; simp only [movM64R64Effect, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change writeBytes ⟨(Operand.mem ((AddrMode.sib 4 none 0 (.d32 off)).addr (attemptState s i.bits) (row.pc + 8)) : Operand 64), s.regValue .rax⟩ = _
      rw [addrEq, hrax]
    have addrNat : (BitVec.ofNat 64 (0x447bb0 + 8 * idx)).toNat = 0x447bb0 + 8 * idx := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have bnd : HeaderWriteBound (pid1Stores s i) := by
      rw [hstEq]; exact writeBytes_mem_bounds (by omega) (by omega)
    have kp := kp_mem holds rfl
    have ripU : u.RIP = nxt := holds.rip.trans hrip
    have hzU : ∀ k < 220, Control.gateByte u (0x447bd4 + k) = some 0 := fun k hk =>
      (gateByte_applyByteStores_outside m active extEq (fun p hp => by
        rw [hstEq] at hp; exact writeBytes_mem_ne (by omega) (by omega) p hp)).trans (hz k hk)
    have hprevU : ∀ k < 8 * (idx + 1), Control.gateByte u (0x447bb0 + k) = some (expectedHeaderByte k) := by
      intro k hk
      by_cases hnew : 8 * idx ≤ k
      · have hw := holds.writes
        change memLoad u.external ((AddrMode.sib 4 none 0 (.d32 off)).addr (attemptState s i.bits) (row.pc + 8)) 64 = s.regValue .rax at hw
        rw [addrEq, hrax] at hw
        have hb := bss_word_byte_after_stores m active extEq _ imm hw (k - 8 * idx) (by omega) (by omega) (by omega)
        have ha : (BitVec.ofNat 64 (0x447bb0 + 8 * idx)).toNat + (k - 8 * idx) = 0x447bb0 + k := by omega
        rw [ha, hspec (k - 8 * idx) (by omega)] at hb
        have heq : 8 * idx + (k - 8 * idx) = k := by omega
        rwa [heq] at hb
      · exact (gateByte_applyByteStores_outside m active extEq (fun p hp => by
          rw [hstEq] at hp; exact writeBytes_mem_ne (by omega) (by omega) p hp)).trans (hprev k (by omega))
    exact ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.fillHeader ((keep_stk kpc).trans stk)
      ((kp 4).trans rsp) ((kp 3).trans rbx) ((kp 12).trans r12) ((kp 14).trans r14) ((kp 15).trans r15)
      (ripU ▸ hin) (mkSt hzU hprevU ripU))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x403145: movabs rax, 0x2616b3432
    unfold FillHeaderState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row403145 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.fillHeader
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) (by rw [rip0]; decide)
      (by unfold FillHeaderState; rw [rip0]; exact ⟨fun k hk => (gateByte_of_ext extEq _).trans (st k hk), holds.writes⟩))⟩
  · -- 0x40314f: mov [rsp+0x1e0], rax
    unfold FillHeaderState at st; rw [hpc] at st
    exact qwordStore (row := WeightsRowsB.row40314f) (off := 0x1e0) (imm := 0x2616b3432) (idx := 0) (nxt := 0x403157)
      hpc (fun _ => rfl) (by decide) (by decide) (by omega) st.2
      (fun j hj => by unfold expectedHeaderByte; simp [hj]) st.1 (fun _ h => by omega)
      (by rw [hpc]; decide +kernel) (by decide) (fun hz hp ripU => by unfold FillHeaderState; rw [ripU]; exact ⟨hz, hp⟩)
  · -- 0x403157: movabs rax, 0x2b0000001000
    unfold FillHeaderState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row403157 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.fillHeader
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) (by rw [rip0]; decide)
      (by unfold FillHeaderState; rw [rip0]; exact ⟨fun k hk => (gateByte_of_ext extEq _).trans (st.1 k hk),
          fun k hk => (gateByte_of_ext extEq _).trans (st.2 k hk), holds.writes⟩))⟩
  · -- 0x403161: mov [rsp+0x1e8], rax
    unfold FillHeaderState at st; rw [hpc] at st
    exact qwordStore (row := WeightsRowsB.row403161) (off := 0x1e8) (imm := 0x2b0000001000) (idx := 1) (nxt := 0x403169)
      hpc (fun _ => rfl) (by decide) (by decide) (by omega) st.2.2
      (fun j hj => by unfold expectedHeaderByte; simp only [show ¬ (8 * 1 + j < 8) by omega,
        show 8 * 1 + j < 16 by omega, ↓reduceIte]; congr 1; omega) st.1 st.2.1
      (by rw [hpc]; decide +kernel) (by decide) (fun hz hp ripU => by unfold FillHeaderState; rw [ripU]; exact ⟨hz, hp⟩)
  · -- 0x403169: movabs rax, 0x2000000020
    unfold FillHeaderState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row403169 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.fillHeader
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) (by rw [rip0]; decide)
      (by unfold FillHeaderState; rw [rip0]; exact ⟨fun k hk => (gateByte_of_ext extEq _).trans (st.1 k hk),
          fun k hk => (gateByte_of_ext extEq _).trans (st.2 k hk), holds.writes⟩))⟩
  · -- 0x403173: mov [rsp+0x1f0], rax
    unfold FillHeaderState at st; rw [hpc] at st
    exact qwordStore (row := WeightsRowsB.row403173) (off := 0x1f0) (imm := 0x2000000020) (idx := 2) (nxt := 0x40317b)
      hpc (fun _ => rfl) (by decide) (by decide) (by omega) st.2.2
      (fun j hj => by unfold expectedHeaderByte; simp only [show ¬ (8 * 2 + j < 8) by omega,
        show ¬ (8 * 2 + j < 16) by omega, show 8 * 2 + j < 24 by omega, ↓reduceIte]; congr 1; omega) st.1 st.2.1
      (by rw [hpc]; decide +kernel) (by decide) (fun hz hp ripU => by unfold FillHeaderState; rw [ripU]; exact ⟨hz, hp⟩)
  · -- 0x40317b: movabs rax, 0x7d0000000020
    unfold FillHeaderState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row40317b (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.fillHeader
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) (by rw [rip0]; decide)
      (by unfold FillHeaderState; rw [rip0]; exact ⟨fun k hk => (gateByte_of_ext extEq _).trans (st.1 k hk),
          fun k hk => (gateByte_of_ext extEq _).trans (st.2 k hk), holds.writes⟩))⟩
  · -- 0x403185: mov [rsp+0x1f8], rax
    unfold FillHeaderState at st; rw [hpc] at st
    exact qwordStore (row := WeightsRowsB.row403185) (off := 0x1f8) (imm := 0x7d0000000020) (idx := 3) (nxt := 0x40318d)
      hpc (fun _ => rfl) (by decide) (by decide) (by omega) st.2.2
      (fun j hj => by unfold expectedHeaderByte; simp only [show ¬ (8 * 3 + j < 8) by omega,
        show ¬ (8 * 3 + j < 16) by omega, show ¬ (8 * 3 + j < 24) by omega,
        show 8 * 3 + j < 32 by omega, ↓reduceIte]; congr 1; omega) st.1 st.2.1
      (by rw [hpc]; decide +kernel) (by decide) (fun hz hp ripU => by unfold FillHeaderState; rw [ripU]; exact ⟨hz, hp⟩)
  · -- 0x40318d: mov dword [rsp+0x200], 0x1000
    unfold FillHeaderState at st; rw [hpc] at st
    obtain ⟨esNil, selU, holds, extEq, hstores⟩ := mem_row_step WeightsRowsB.row40318d m active hpc step
    have addrEq : (AddrMode.sib 4 none 0 (.d32 0x200)).addr (attemptState s i.bits) (0x40318d + 11) = 0x447bd0 := by
      change s.regValue .rsp + BitVec.signExtend 64 (0x200 : BitVec 32) = 0x447bd0; rw [rsp]; decide
    have hstEq : pid1Stores s i = writeBytes ⟨(Operand.mem 0x447bd0 : Operand 32), (0x1000 : BitVec 32)⟩ := by
      rw [hstores]; simp only [WeightsRowsB.row40318d, movM32Imm32Effect, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change writeBytes ⟨(Operand.mem ((AddrMode.sib 4 none 0 (.d32 0x200)).addr (attemptState s i.bits) (0x40318d + 11)) : Operand 32), (0x1000 : BitVec 32)⟩ = _
      rw [addrEq]
    have bnd : HeaderWriteBound (pid1Stores s i) := by rw [hstEq]; exact writeBytes_mem_bounds (by decide) (by decide)
    have kp := kp_mem holds rfl
    have hzU : ∀ k < 220, Control.gateByte u (0x447bd4 + k) = some 0 := fun k hk =>
      (gateByte_applyByteStores_outside m active extEq (fun p hp => by
        rw [hstEq] at hp; exact writeBytes_mem_ne (by change 0x447bd4 + k < 0x447bd0 ∨ 0x447bd0 + 4 ≤ 0x447bd4 + k; omega) (by decide) p hp)).trans (st.1 k hk)
    have hprevU : ∀ k < 36, Control.gateByte u (0x447bb0 + k) = some (expectedHeaderByte k) := by
      intro k hk
      by_cases hnew : 32 ≤ k
      · have hw := holds.writes
        change memLoad u.external ((AddrMode.sib 4 none 0 (.d32 0x200)).addr (attemptState s i.bits) (0x40318d + 11)) 32 = (0x1000 : BitVec 32) at hw
        rw [addrEq] at hw
        have hb := bss_word_byte_after_stores m active extEq 0x447bd0 (0x1000 : BitVec 32) hw (k - 32) (by omega)
          (by change 0x408000 ≤ 0x447bd0 + (k - 32); omega) (by change 0x447bd0 + (k - 32) < 0x554728; omega)
        have ha : (0x447bd0 : BitVec 64).toNat + (k - 32) = 0x447bb0 + k := by change 0x447bd0 + (k - 32) = _; omega
        rw [ha] at hb
        have hsp : storedByte (0x1000 : BitVec 32) (k - 32) = expectedHeaderByte k := by
          unfold expectedHeaderByte; simp only [show ¬ (k < 8) by omega, show ¬ (k < 16) by omega,
            show ¬ (k < 24) by omega, show ¬ (k < 32) by omega, show k < 36 by omega, ↓reduceIte]
        rwa [hsp] at hb
      · exact (gateByte_applyByteStores_outside m active extEq (fun p hp => by
          rw [hstEq] at hp; exact writeBytes_mem_ne (by change 0x447bb0 + k < 0x447bd0 ∨ 0x447bd0 + 4 ≤ 0x447bb0 + k; omega) (by decide) p hp)).trans (st.2 k (by omega))
    exact ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.fillHeader
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4).trans rsp) ((kp 3).trans rbx) ((kp 12).trans r12) ((kp 14).trans r14) ((kp 15).trans r15)
      (by have ripU : u.RIP = 0x403198 := holds.rip; rw [ripU]; decide) (by have ripU : u.RIP = 0x403198 := holds.rip; unfold FillHeaderState; rw [ripU]; exact ⟨hzU, hprevU⟩))⟩
  · -- 0x403198: mov byte [rsp+0x205], 0x40 -> ALL 256 bytes of Llama2c.header ready!
    unfold FillHeaderState at st; rw [hpc] at st
    obtain ⟨esNil, selU, holds, extEq, hstores⟩ := mem_row_step WeightsRowsB.row403198 m active hpc step
    have addrEq : (AddrMode.sib 4 none 0 (.d32 0x205)).addr (attemptState s i.bits) (0x403198 + 8) = 0x447bd5 := by
      change s.regValue .rsp + BitVec.signExtend 64 (0x205 : BitVec 32) = 0x447bd5; rw [rsp]; decide
    have hstEq : pid1Stores s i = [(0x447bd5, 0x40)] := by
      rw [hstores]; simp only [WeightsRowsB.row403198, movM8Imm8Effect, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change writeBytes ⟨(Operand.mem ((AddrMode.sib 4 none 0 (.d32 0x205)).addr (attemptState s i.bits) (0x403198 + 8)) : Operand 8), (0x40 : BitVec 8)⟩ = _
      rw [addrEq]; decide
    have bnd : HeaderWriteBound (pid1Stores s i) := by
      rw [hstEq]; intro p hp; obtain rfl := List.mem_singleton.mp hp; dsimp only; omega
    have kp := kp_mem holds rfl
    have allHdr : ∀ k < 256, Control.gateByte u (0x447bb0 + k) = some (expectedHeaderByte k) := by
      intro k hk
      by_cases h37 : k = 37
      · subst h37
        have hw := holds.writes
        change memLoad u.external ((AddrMode.sib 4 none 0 (.d32 0x205)).addr (attemptState s i.bits) (0x403198 + 8)) 8 = (0x40 : BitVec 8) at hw
        rw [addrEq] at hw
        have hb := bss_word_byte_after_stores m active extEq 0x447bd5 (0x40 : BitVec 8) hw 0 (by decide) (by decide) (by decide)
        rw [show (0x447bd5 : BitVec 64).toNat + 0 = 0x447bb0 + 37 by decide,
            show storedByte (0x40 : BitVec 8) 0 = expectedHeaderByte 37 by decide] at hb
        exact hb
      · have hne : ∀ p ∈ pid1Stores s i, p.1 ≠ 0x447bb0 + k := fun p hp => by
          rw [hstEq] at hp; obtain rfl := List.mem_singleton.mp hp; dsimp only; omega
        rw [gateByte_applyByteStores_outside m active extEq hne]
        by_cases hlt36 : k < 36
        · exact st.2 k hlt36
        · have hzero := st.1 (k - 36) (by omega)
          have haddr : 0x447bd4 + (k - 36) = 0x447bb0 + k := by omega
          rw [haddr] at hzero
          have hexp : expectedHeaderByte k = 0 := by
            unfold expectedHeaderByte; simp only [show ¬ (k < 8) by omega, show ¬ (k < 16) by omega,
              show ¬ (k < 24) by omega, show ¬ (k < 32) by omega, show ¬ (k < 36) by omega,
              show k ≠ 37 by omega, ↓reduceIte]
          rwa [hexp]
    exact ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.fillHeader
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4).trans rsp) ((kp 3).trans rbx) ((kp 12).trans r12) ((kp 14).trans r14) ((kp 15).trans r15)
      (by have ripU : u.RIP = 0x4031a0 := holds.rip; rw [ripU]; decide) (by have ripU : u.RIP = 0x4031a0 := holds.rip; unfold FillHeaderState; rw [ripU]; exact allHdr))⟩
  · -- 0x4031a0: cmp r12, 0x10f (r12 = 0x100010 > 0x10f -> jbe false!)
    unfold FillHeaderState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row4031a0 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have flg : condHolds 6 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change ((StatusFlags.ofRFLAGS u.RFLAGS).CF || (StatusFlags.ofRFLAGS u.RFLAGS).ZF) = false
      have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec (s.regValue .r12) (BitVec.signExtend 64 (0x10f : BitVec 32))).CF := holds.flags.1
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .r12) (BitVec.signExtend 64 (0x10f : BitVec 32))).ZF := holds.flags.2.2.2.1
      rw [cf, zf, r12]; decide
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.fillHeader
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4).trans rsp) ((kp 3).trans rbx) ((kp 12).trans r12) ((kp 14).trans r14) ((kp 15).trans r15)
      (by rw [rip0]; decide) (by unfold FillHeaderState; rw [rip0]; exact ⟨fun k hk => (gateByte_of_ext extEq _).trans (st k hk), flg⟩))⟩
  · -- 0x4031a7: jbe 0x405d9a (NOT taken!)
    unfold FillHeaderState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x4031a7) (f := .jcc32 6 0x00002bed)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest; rw [st.2, if_neg Bool.false_ne_true] at dest
    have ripU : u.RIP = 0x4031ad := dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.fillHeader
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp .rsp).trans rsp) ((kp .rbx).trans rbx) ((kp .r12).trans r12)
      ((kp .r14).trans r14) ((kp .r15).trans r15) (by rw [ripU]; decide)
      (by unfold FillHeaderState; rw [ripU]; exact fun k hk => (gateByte_of_ext extEq _).trans (st.1 k hk)))⟩
  · -- 0x4031ad: lea rsi, [rsp + 0x1e0]
    unfold FillHeaderState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row4031ad (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 6) rfl
    have rsiU : u.regValue .rsi = 0x447bb0 := by
      have w := holds.writes; change u.regValue .rsi = s.regValue .rsp + 0x1e0 at w; rw [w, rsp]; decide
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.fillHeader
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) (by rw [rip0]; decide)
      (by unfold FillHeaderState; rw [rip0]; exact ⟨fun k hk => (gateByte_of_ext extEq _).trans (st k hk), rsiU⟩))⟩
  · -- 0x4031b5: mov edx, 0x100
    unfold FillHeaderState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row4031b5 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 2) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.fillHeader
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) (by rw [rip0]; decide)
      (by unfold FillHeaderState; rw [rip0]; exact ⟨fun k hk => (gateByte_of_ext extEq _).trans (st.1 k hk),
          (kp 6 (by decide)).trans st.2, holds.writes⟩))⟩
  · -- 0x4031ba: mov rdi, r14
    unfold FillHeaderState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row4031ba (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 7) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.fillHeader
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      ((kp 4 (by decide)).trans rsp) ((kp 3 (by decide)).trans rbx) ((kp 12 (by decide)).trans r12)
      ((kp 14 (by decide)).trans r14) ((kp 15 (by decide)).trans r15) (by rw [rip0]; decide)
      (by unfold FillHeaderState; rw [rip0]; exact ⟨fun k hk => (gateByte_of_ext extEq _).trans (st.1 k hk),
          (kp 6 (by decide)).trans st.2.1, (kp 2 (by decide)).trans st.2.2, holds.writes.trans r14⟩))⟩
  · -- 0x4031bd: call [rip + 0x412d] (= memcmp at 0x406720)
    unfold FillHeaderState at st; rw [hpc] at st
    obtain ⟨esNil, selU, ripU, kp, rspU, slotU, extEq, hsub, stkU⟩ := weights_memcmp_call m active hpc i step
    have spVal : u.regValue .rsp = 0x4479c8 := by rw [rspU, rsp]; decide
    have slVal : memLoad u.external 0x4479c8 64 = 0x4031c3 := by
      have : s.regValue .rsp - 8 = 0x4479c8 := by rw [rsp]; decide
      rwa [this] at slotU
    have bnd : HeaderWriteBound (pid1Stores s i) := fun p hp =>
      writeBytes_mem_bounds (by rw [rsp]; decide) (by rw [rsp]; decide) p (hsub p hp)
    have hdrU : ∀ k < 256, Control.gateByte u (0x447bb0 + k) = some (expectedHeaderByte k) := fun k hk =>
      (gateByte_applyByteStores_outside m active extEq (fun p hp =>
        writeBytes_mem_ne (by rw [rsp]; right; change 0x4479c8 + 8 ≤ 0x447bb0 + k; omega) (by rw [rsp]; decide) p (hsub p hp))).trans (st.1 k hk)
    refine ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.memcmpPre _ (stk ▸ stkU) hdrU
      (by rw [ripU]; decide) ?_)⟩
    unfold MemcmpPreState; rw [ripU]
    exact ⟨spVal, slVal, (kp 3 (by decide)).trans rbx, (kp 14 (by decide)).trans r14,
      (kp 15 (by decide)).trans r15, (kp 7 (by decide)).trans st.2.2.2,
      (kp 6 (by decide)).trans st.2.1, (kp 2 (by decide)).trans st.2.2.1⟩

set_option maxHeartbeats 1200000 in
private theorem header_step_memcmpPre {base f_phase f_rec h s i u es f_mc}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_mc :: f_phase :: f_rec :: base)
    (hdr : ∀ k < 256, Control.gateByte s (0x447bb0 + k) = some (expectedHeaderByte k))
    (pc : s.RIP ∈ ([0x406720, 0x406721, 0x406724, 0x406726, 0x406728, 0x40672a,
        0x40672b, 0x40672f, 0x406732, 0x406735, 0x406738, 0x40673b, 0x40673f,
        0x406741, 0x406745, 0x406749, 0x40674c] : List (BitVec 64)))
    (st : MemcmpPreState s) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  -- Helper for the 5 `push r64` instructions (`0x406720, 0x406724, 0x406726, 0x406728, 0x40672a`).
  have pushHelper {row : GateEffectSite} {len : Nat} {src : BitVec 5} {spOld spNew : BitVec 64}
      (hpc : s.RIP = row.pc) (heff : ∀ st', row.effect st' = pushR64Effect row.pc len src st')
      (hsp : s.regValue .rsp = spOld) (hsub : spOld - 8 = spNew)
      (lo : 0x447978 ≤ spNew.toNat) (hi : spNew.toNat + 8 ≤ 0x447bb0) :
      es = [] ∧ Control.selected u ∧ HeaderWriteBound (pid1Stores s i) ∧
      u.external = {s.external with
        backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} ∧
      u.RIP = row.pc + BitVec.ofNat 64 len ∧ u.regValue .rsp = spNew ∧
      memLoad u.external spNew 64 = s.GPR[gprIndex src] ∧
      (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
      (∀ k < 256, Control.gateByte u (0x447bb0 + k) = some (expectedHeaderByte k)) ∧
      (∀ a : BitVec 64, spNew.toNat + 8 ≤ a.toNat → a.toNat + 8 ≤ 0x554728 →
        memLoad u.external a 64 = memLoad s.external a 64) := by
    obtain ⟨esNil, selU, holds, extEq, hstores⟩ := mem_row_step row m active hpc step
    rw [heff] at holds hstores
    have hstEq : pid1Stores s i = writeBytes ⟨(Operand.mem spNew : Operand 64), s.GPR[gprIndex src]⟩ := by
      rw [hstores]; simp only [pushR64Effect, pushEffect, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil]
      change writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), s.GPR[gprIndex src]⟩ = _
      rw [hsp, hsub]
    have bnd : HeaderWriteBound (pid1Stores s i) := by
      rw [hstEq]; exact writeBytes_mem_bounds lo (by omega)
    have spU : u.regValue .rsp = spNew := by
      have w := holds.writes.1; change u.regValue .rsp = s.regValue .rsp - 8 at w; rw [w, hsp, hsub]
    have slU : memLoad u.external spNew 64 = s.GPR[gprIndex src] := by
      have w := holds.writes.2; change memLoad u.external (s.regValue .rsp - 8) 64 = s.GPR[gprIndex src] at w
      rwa [hsp, hsub] at w
    have kp := kp_reg_mem holds (d := 4) rfl
    have hdrU : ∀ k < 256, Control.gateByte u (0x447bb0 + k) = some (expectedHeaderByte k) := fun k hk =>
      (gateByte_applyByteStores_outside m active extEq (fun p hp => by
        rw [hstEq] at hp; exact writeBytes_mem_ne (by omega) (by omega) p hp)).trans (hdr k hk)
    have keepAbove : ∀ a : BitVec 64, spNew.toNat + 8 ≤ a.toNat → a.toNat + 8 ≤ 0x554728 →
        memLoad u.external a 64 = memLoad s.external a 64 := fun a hlo hhi =>
      memLoad_preserved_by_stores m active extEq (by omega) hhi (fun p hp => by
        rw [hstEq] at hp
        have hb := writeBytes_mem_bounds (by omega) (by omega) p hp
        simp only [writeBytes, List.mem_map, List.mem_range] at hp
        obtain ⟨idx, hidx, rfl⟩ := hp
        have ha : (spNew + BitVec.ofNat 64 idx).toNat = spNew.toNat + idx := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        dsimp only; rw [ha]; omega)
    exact ⟨esNil, selU, bnd, extEq, holds.rip, spU, slU, kp, hdrU, keepAbove⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x406720: push rbp (sp: 0x4479c8 -> 0x4479c0)
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, bnd, extEq, ripU, spU, _, kp, hdrU, above⟩ :=
      pushHelper (row := WeightsRowsA.row406720) (len := 1) (src := 5) (spOld := 0x4479c8) (spNew := 0x4479c0)
        hpc (fun _ => rfl) st.1 (by decide) (by decide) (by decide)
    exact ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.memcmpPre f_mc ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      hdrU (by rw [ripU]; decide) (by unfold MemcmpPreState; rw [ripU]; exact ⟨spU,
        (above 0x4479c8 (by decide) (by decide)).trans st.2.1,
        (kp 3 (by decide)).trans st.2.2.1, (kp 14 (by decide)).trans st.2.2.2.1,
        (kp 15 (by decide)).trans st.2.2.2.2.1, (kp 7 (by decide)).trans st.2.2.2.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.2.2.2⟩))⟩
  · -- 0x406721: mov rbp, rsp
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406721 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 5) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpPre f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (fun k hk => (gateByte_of_ext extEq _).trans (hdr k hk))
      (by rw [rip0]; decide) (by unfold MemcmpPreState; rw [rip0]; exact ⟨(kp 4 (by decide)).trans st.1,
        holds.writes.trans st.1, extEq ▸ st.2.1,
        (kp 3 (by decide)).trans st.2.2.1, (kp 14 (by decide)).trans st.2.2.2.1,
        (kp 15 (by decide)).trans st.2.2.2.2.1, (kp 7 (by decide)).trans st.2.2.2.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.2.2.2⟩))⟩
  · -- 0x406724: push r15 (sp: 0x4479c0 -> 0x4479b8)
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, bnd, extEq, ripU, spU, slU, kp, hdrU, above⟩ :=
      pushHelper (row := WeightsRowsA.row406724) (len := 2) (src := 15) (spOld := 0x4479c0) (spNew := 0x4479b8)
        hpc (fun _ => rfl) st.1 (by decide) (by decide) (by decide)
    exact ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.memcmpPre f_mc ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      hdrU (by rw [ripU]; decide) (by unfold MemcmpPreState; rw [ripU]; exact ⟨spU, (kp 5 (by decide)).trans st.2.1,
        (above 0x4479c8 (by decide) (by decide)).trans st.2.2.1, slU.trans st.2.2.2.2.2.1,
        (kp 3 (by decide)).trans st.2.2.2.1, (kp 14 (by decide)).trans st.2.2.2.2.1,
        (kp 7 (by decide)).trans st.2.2.2.2.2.2.1, (kp 6 (by decide)).trans st.2.2.2.2.2.2.2.1,
        (kp 2 (by decide)).trans st.2.2.2.2.2.2.2.2⟩))⟩
  · -- 0x406726: push r14 (sp: 0x4479b8 -> 0x4479b0)
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, bnd, extEq, ripU, spU, slU, kp, hdrU, above⟩ :=
      pushHelper (row := WeightsRowsA.row406726) (len := 2) (src := 14) (spOld := 0x4479b8) (spNew := 0x4479b0)
        hpc (fun _ => rfl) st.1 (by decide) (by decide) (by decide)
    exact ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.memcmpPre f_mc ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      hdrU (by rw [ripU]; decide) (by unfold MemcmpPreState; rw [ripU]; exact ⟨spU, (kp 5 (by decide)).trans st.2.1,
        (above 0x4479c8 (by decide) (by decide)).trans st.2.2.1,
        (above 0x4479b8 (by decide) (by decide)).trans st.2.2.2.1, slU.trans st.2.2.2.2.2.1,
        (kp 3 (by decide)).trans st.2.2.2.2.1, (kp 7 (by decide)).trans st.2.2.2.2.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.2.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.2.2.2.2⟩))⟩
  · -- 0x406728: push r12 (sp: 0x4479b0 -> 0x4479a8)
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, bnd, extEq, ripU, spU, _, kp, hdrU, above⟩ :=
      pushHelper (row := WeightsRowsA.row406728) (len := 2) (src := 12) (spOld := 0x4479b0) (spNew := 0x4479a8)
        hpc (fun _ => rfl) st.1 (by decide) (by decide) (by decide)
    exact ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.memcmpPre f_mc ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      hdrU (by rw [ripU]; decide) (by unfold MemcmpPreState; rw [ripU]; exact ⟨spU, (kp 5 (by decide)).trans st.2.1,
        (above 0x4479c8 (by decide) (by decide)).trans st.2.2.1,
        (above 0x4479b8 (by decide) (by decide)).trans st.2.2.2.1,
        (above 0x4479b0 (by decide) (by decide)).trans st.2.2.2.2.1,
        (kp 3 (by decide)).trans st.2.2.2.2.2.1, (kp 7 (by decide)).trans st.2.2.2.2.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.2.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.2.2.2.2⟩))⟩
  · -- 0x40672a: push rbx (sp: 0x4479a8 -> 0x4479a0) -> MemcmpSaved u true!
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, bnd, extEq, ripU, spU, slU, kp, hdrU, above⟩ :=
      pushHelper (row := WeightsRowsA.row40672a) (len := 1) (src := 3) (spOld := 0x4479a8) (spNew := 0x4479a0)
        hpc (fun _ => rfl) st.1 (by decide) (by decide) (by decide)
    have savedU : MemcmpSaved u true :=
      ⟨(above 0x4479c8 (by decide) (by decide)).trans st.2.2.1, fun _ =>
        ⟨slU.trans st.2.2.2.2.2.1, (above 0x4479b0 (by decide) (by decide)).trans st.2.2.2.2.1,
         (above 0x4479b8 (by decide) (by decide)).trans st.2.2.2.1⟩⟩
    exact ⟨esNil, selU, ⟨pid1Stores s i, bnd, extEq⟩, .stay (.memcmpPre f_mc ((keep_stk (by rw [hpc]; decide +kernel)).trans stk)
      hdrU (by rw [ripU]; decide) (by unfold MemcmpPreState; rw [ripU]; exact ⟨spU, (kp 5 (by decide)).trans st.2.1,
        savedU, (kp 7 (by decide)).trans st.2.2.2.2.2.2.1, (kp 6 (by decide)).trans st.2.2.2.2.2.2.2.1,
        (kp 2 (by decide)).trans st.2.2.2.2.2.2.2.2⟩))⟩
  · -- 0x40672b: sub rsp, 0x10
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40672b (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 4) rfl
    have spU : u.regValue .rsp = 0x447990 := by
      have w := holds.writes; change u.regValue .rsp = s.regValue .rsp - BitVec.signExtend 64 (0x10 : BitVec 8) at w
      rw [w, st.1]; decide
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpPre f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (fun k hk => (gateByte_of_ext extEq _).trans (hdr k hk))
      (by rw [rip0]; decide) (by unfold MemcmpPreState; rw [rip0]; exact ⟨spU,
        (kp 5 (by decide)).trans st.2.1, by simpa [MemcmpSaved, extEq] using st.2.2.1,
        (kp 7 (by decide)).trans st.2.2.2.1, (kp 6 (by decide)).trans st.2.2.2.2.1,
        (kp 2 (by decide)).trans st.2.2.2.2.2⟩))⟩
  · -- 0x40672f: mov rcx, rdx
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40672f (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 1) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpPre f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (fun k hk => (gateByte_of_ext extEq _).trans (hdr k hk))
      (by rw [rip0]; decide) (by unfold MemcmpPreState; rw [rip0]; exact ⟨(kp 4 (by decide)).trans st.1,
        (kp 5 (by decide)).trans st.2.1, by simpa [MemcmpSaved, extEq] using st.2.2.1,
        (kp 7 (by decide)).trans st.2.2.2.1, (kp 6 (by decide)).trans st.2.2.2.2.1,
        holds.writes.trans st.2.2.2.2.2⟩))⟩
  · -- 0x406732: mov rdx, rsi
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406732 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 2) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpPre f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (fun k hk => (gateByte_of_ext extEq _).trans (hdr k hk))
      (by rw [rip0]; decide) (by unfold MemcmpPreState; rw [rip0]; exact ⟨(kp 4 (by decide)).trans st.1,
        (kp 5 (by decide)).trans st.2.1, by simpa [MemcmpSaved, extEq] using st.2.2.1,
        (kp 7 (by decide)).trans st.2.2.2.1, holds.writes.trans st.2.2.2.2.1,
        (kp 1 (by decide)).trans st.2.2.2.2.2⟩))⟩
  · -- 0x406735: mov rsi, rdi
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406735 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 6) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpPre f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (fun k hk => (gateByte_of_ext extEq _).trans (hdr k hk))
      (by rw [rip0]; decide) (by unfold MemcmpPreState; rw [rip0]; exact ⟨(kp 4 (by decide)).trans st.1,
        (kp 5 (by decide)).trans st.2.1, by simpa [MemcmpSaved, extEq] using st.2.2.1,
        holds.writes.trans st.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.1,
        (kp 1 (by decide)).trans st.2.2.2.2.2⟩))⟩
  · -- 0x406738: mov r8, rcx
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406738 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 8) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpPre f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (fun k hk => (gateByte_of_ext extEq _).trans (hdr k hk))
      (by rw [rip0]; decide) (by unfold MemcmpPreState; rw [rip0]; exact ⟨(kp 4 (by decide)).trans st.1,
        (kp 5 (by decide)).trans st.2.1, by simpa [MemcmpSaved, extEq] using st.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.1,
        (kp 1 (by decide)).trans st.2.2.2.2.2, holds.writes.trans st.2.2.2.2.2⟩))⟩
  · -- 0x40673b: and r8, -16 (r8 = 0x100 -> r8 = 0x100, ZF = false!)
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40673b (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 8) rfl
    have r8U : u.regValue .r8 = 0x100 := by
      have w := holds.writes; change u.regValue .r8 = s.regValue .r8 &&& BitVec.signExtend 64 (0xf0 : BitVec 8) at w
      rw [w, st.2.2.2.2.2.2]; decide
    have flg : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .r8 &&& BitVec.signExtend 64 (0xf0 : BitVec 8)) == 0) := holds.flags.2.2.2.1
      rw [zf, st.2.2.2.2.2.2]; decide
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpPre f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (fun k hk => (gateByte_of_ext extEq _).trans (hdr k hk))
      (by rw [rip0]; decide) (by unfold MemcmpPreState; rw [rip0]; exact ⟨(kp 4 (by decide)).trans st.1,
        (kp 5 (by decide)).trans st.2.1, by simpa [MemcmpSaved, extEq] using st.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.1,
        (kp 1 (by decide)).trans st.2.2.2.2.2.1, r8U, flg⟩))⟩
  · -- 0x40673f: je 0x406782 (NOT taken!)
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x40673f) (f := .jcc8 4 0x41)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest; rw [st.2.2.2.2.2.2.2, if_neg Bool.false_ne_true] at dest
    have ripU : u.RIP = 0x406741 := dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpPre f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (fun k hk => (gateByte_of_ext extEq _).trans (hdr k hk))
      (by rw [ripU]; decide) (by unfold MemcmpPreState; rw [ripU]; exact ⟨(kp .rsp).trans st.1,
        (kp .rbp).trans st.2.1, by simpa [MemcmpSaved, extEq] using st.2.2.1,
        (kp .rsi).trans st.2.2.2.1, (kp .rdx).trans st.2.2.2.2.1,
        (kp .rcx).trans st.2.2.2.2.2.1, (kp .r8).trans st.2.2.2.2.2.2.1⟩))⟩
  · -- 0x406741: lea r9, [rsi + r8]
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406741 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 9) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpPre f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (fun k hk => (gateByte_of_ext extEq _).trans (hdr k hk))
      (by rw [rip0]; decide) (by unfold MemcmpPreState; rw [rip0]; exact ⟨(kp 4 (by decide)).trans st.1,
        (kp 5 (by decide)).trans st.2.1, by simpa [MemcmpSaved, extEq] using st.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.1,
        (kp 1 (by decide)).trans st.2.2.2.2.2.1, (kp 8 (by decide)).trans st.2.2.2.2.2.2⟩))⟩
  · -- 0x406745: lea r10, [rdx + r8]
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406745 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 10) rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpPre f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (fun k hk => (gateByte_of_ext extEq _).trans (hdr k hk))
      (by rw [rip0]; decide) (by unfold MemcmpPreState; rw [rip0]; exact ⟨(kp 4 (by decide)).trans st.1,
        (kp 5 (by decide)).trans st.2.1, by simpa [MemcmpSaved, extEq] using st.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.1,
        (kp 1 (by decide)).trans st.2.2.2.2.2.1, (kp 8 (by decide)).trans st.2.2.2.2.2.2⟩))⟩
  · -- 0x406749: xor r11d, r11d
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406749 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 11) rfl
    have r11U : u.regValue .r11 = 0 := by
      have w := holds.writes
      change u.regValue .r11 = ((s.regValue .r11).setWidth 32 ^^^ (s.regValue .r11).setWidth 32).setWidth 64 at w
      rw [w]; simp
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpPre f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (fun k hk => (gateByte_of_ext extEq _).trans (hdr k hk))
      (by rw [rip0]; decide) (by unfold MemcmpPreState; rw [rip0]; exact ⟨(kp 4 (by decide)).trans st.1,
        (kp 5 (by decide)).trans st.2.1, by simpa [MemcmpSaved, extEq] using st.2.2.1,
        (kp 6 (by decide)).trans st.2.2.2.1, (kp 2 (by decide)).trans st.2.2.2.2.1,
        (kp 1 (by decide)).trans st.2.2.2.2.2.1, (kp 8 (by decide)).trans st.2.2.2.2.2.2, r11U⟩))⟩
  · -- 0x40674c: nop -> enters memcmpLoop (k = 0)
    unfold MemcmpPreState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40674c (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpLoop f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (fun k hk => (gateByte_of_ext extEq _).trans (hdr k hk))
      (by simpa [MemcmpSaved, extEq] using st.2.2.1)
      ((kp 4).trans st.1) ((kp 5).trans st.2.1) ((kp 6).trans st.2.2.2.1) ((kp 2).trans st.2.2.2.2.1)
      ((kp 1).trans st.2.2.2.2.2.1) ((kp 8).trans st.2.2.2.2.2.2.1) 0 (by omega)
      (fun _ h => by omega) (by rw [rip0]; decide)
      (by unfold MemcmpLoopState; rw [rip0]; exact (kp 11).trans st.2.2.2.2.2.2.2))⟩

set_option maxHeartbeats 1200000 in
private theorem header_step_memcmpLoop {base f_phase f_rec h s i u es f_mc k}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_mc :: f_phase :: f_rec :: base)
    (hdr : ∀ j < 256, Control.gateByte s (0x447bb0 + j) = some (expectedHeaderByte j))
    (saved : MemcmpSaved s true)
    (rsp : s.regValue .rsp = 0x447990) (rbp : s.regValue .rbp = 0x4479c0)
    (rsi : s.regValue .rsi = 0x4510c0) (rdx : s.regValue .rdx = 0x447bb0)
    (rcx : s.regValue .rcx = 0x100) (r8 : s.regValue .r8 = 0x100)
    (hk : k < 16)
    (matched : ∀ j < 16 * k, Control.gateByte s (0x4510c0 + j) = Control.gateByte s (0x447bb0 + j))
    (pc : s.RIP ∈ ([0x406750, 0x406754, 0x406759, 0x40675d, 0x406762, 0x406765,
        0x406768, 0x40676b, 0x40676e, 0x406771, 0x406773, 0x406777, 0x40677a] : List (BitVec 64)))
    (st : MemcmpLoopState s k) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  have mkLoop {k' : Nat} {nxt : BitVec 64} (esNil : es = []) (selU : Control.selected u) (extEq : u.external = s.external)
      (kpc : gateKeepsFrames s.RIP.toNat = true) (ripU : u.RIP = nxt)
      (hsp : u.regValue .rsp = 0x447990) (hbp : u.regValue .rbp = 0x4479c0)
      (hsi : u.regValue .rsi = 0x4510c0) (hdx : u.regValue .rdx = 0x447bb0)
      (hcx : u.regValue .rcx = 0x100) (hr8 : u.regValue .r8 = 0x100)
      (hk' : k' < 16) (hm' : ∀ j < 16 * k', Control.gateByte u (0x4510c0 + j) = Control.gateByte u (0x447bb0 + j))
      (hin : nxt ∈ ([0x406750, 0x406754, 0x406759, 0x40675d, 0x406762, 0x406765,
          0x406768, 0x40676b, 0x40676e, 0x406771, 0x406773, 0x406777, 0x40677a] : List (BitVec 64)))
      (stU : MemcmpLoopState u k') :
      es = [] ∧ Control.selected u ∧
      (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
        backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
      HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u :=
    ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩,
      .stay (.memcmpLoop f_mc ((keep_stk kpc).trans stk) (fun j hj => (gateByte_of_ext extEq _).trans (hdr j hj))
        (by simpa [MemcmpSaved, extEq] using saved) hsp hbp hsi hdx hcx hr8 k' hk' hm' (ripU ▸ hin) stU)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x406750: mov rax, [rsi + r11]
    unfold MemcmpLoopState at st; rw [hpc] at st
    have hr11 : s.regValue .r11 = BitVec.ofNat 64 (16 * k) := st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406750 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    have raxU : u.regValue .rax = memLoad u.external (0x4510c0 + BitVec.ofNat 64 (16 * k)) 64 := by
      have w := holds.writes; rw [extEq]
      change u.regValue .rax = memLoad s.external (s.regValue .rsi + (s.regValue .r11 <<< 0) + 0) 64 at w
      simpa [rsi, hr11] using w
    exact mkLoop esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp) ((kp 6 (by decide)).trans rsi)
      ((kp 2 (by decide)).trans rdx) ((kp 1 (by decide)).trans rcx) ((kp 8 (by decide)).trans r8)
      hk (fun j hj => (gateByte_of_ext extEq _).trans ((matched j hj).trans (gateByte_of_ext extEq _).symm)) (by decide)
      (by unfold MemcmpLoopState; rw [rip0]; exact ⟨(kp 11 (by decide)).trans st, raxU⟩)
  · -- 0x406754: mov rbx, [rsi + r11 + 8]
    unfold MemcmpLoopState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406754 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 3) rfl
    have rbxU : u.regValue .rbx = memLoad u.external (0x4510c0 + BitVec.ofNat 64 (16 * k) + 8) 64 := by
      have w := holds.writes; rw [extEq]
      change u.regValue .rbx = memLoad s.external (s.regValue .rsi + (s.regValue .r11 <<< 0) + BitVec.signExtend 64 (8 : BitVec 8)) 64 at w
      simpa [rsi, st.1] using w
    exact mkLoop esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp) ((kp 6 (by decide)).trans rsi)
      ((kp 2 (by decide)).trans rdx) ((kp 1 (by decide)).trans rcx) ((kp 8 (by decide)).trans r8)
      hk (fun j hj => (gateByte_of_ext extEq _).trans ((matched j hj).trans (gateByte_of_ext extEq _).symm)) (by decide)
      (by unfold MemcmpLoopState; rw [rip0]; exact ⟨(kp 11 (by decide)).trans st.1,
          (kp 0 (by decide)).trans (extEq ▸ st.2), rbxU⟩)
  · -- 0x406759: mov rdi, [rdx + r11]
    unfold MemcmpLoopState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406759 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 7) rfl
    have rdiU : u.regValue .rdi = memLoad u.external (0x447bb0 + BitVec.ofNat 64 (16 * k)) 64 := by
      have w := holds.writes; rw [extEq]
      change u.regValue .rdi = memLoad s.external (s.regValue .rdx + (s.regValue .r11 <<< 0) + 0) 64 at w
      simpa [rdx, st.1] using w
    exact mkLoop esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp) ((kp 6 (by decide)).trans rsi)
      ((kp 2 (by decide)).trans rdx) ((kp 1 (by decide)).trans rcx) ((kp 8 (by decide)).trans r8)
      hk (fun j hj => (gateByte_of_ext extEq _).trans ((matched j hj).trans (gateByte_of_ext extEq _).symm)) (by decide)
      (by unfold MemcmpLoopState; rw [rip0]; exact ⟨(kp 11 (by decide)).trans st.1,
          (kp 0 (by decide)).trans (extEq ▸ st.2.1), (kp 3 (by decide)).trans (extEq ▸ st.2.2), rdiU⟩)
  · -- 0x40675d: mov r14, [rdx + r11 + 8]
    unfold MemcmpLoopState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40675d (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 14) rfl
    have r14U : u.regValue .r14 = memLoad u.external (0x447bb0 + BitVec.ofNat 64 (16 * k) + 8) 64 := by
      have w := holds.writes; rw [extEq]
      change u.regValue .r14 = memLoad s.external (s.regValue .rdx + (s.regValue .r11 <<< 0) + BitVec.signExtend 64 (8 : BitVec 8)) 64 at w
      simpa [rdx, st.1] using w
    exact mkLoop esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp) ((kp 6 (by decide)).trans rsi)
      ((kp 2 (by decide)).trans rdx) ((kp 1 (by decide)).trans rcx) ((kp 8 (by decide)).trans r8)
      hk (fun j hj => (gateByte_of_ext extEq _).trans ((matched j hj).trans (gateByte_of_ext extEq _).symm)) (by decide)
      (by unfold MemcmpLoopState; rw [rip0]; exact ⟨(kp 11 (by decide)).trans st.1,
          (kp 0 (by decide)).trans (extEq ▸ st.2.1), (kp 3 (by decide)).trans (extEq ▸ st.2.2.1),
          (kp 7 (by decide)).trans (extEq ▸ st.2.2.2), r14U⟩)
  · -- 0x406762: mov r15, rbx
    unfold MemcmpLoopState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406762 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 15) rfl
    exact mkLoop esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp) ((kp 6 (by decide)).trans rsi)
      ((kp 2 (by decide)).trans rdx) ((kp 1 (by decide)).trans rcx) ((kp 8 (by decide)).trans r8)
      hk (fun j hj => (gateByte_of_ext extEq _).trans ((matched j hj).trans (gateByte_of_ext extEq _).symm)) (by decide)
      (by unfold MemcmpLoopState; rw [rip0]; exact ⟨(kp 11 (by decide)).trans st.1,
          (kp 0 (by decide)).trans (extEq ▸ st.2.1), (kp 3 (by decide)).trans (extEq ▸ st.2.2.1),
          (kp 7 (by decide)).trans (extEq ▸ st.2.2.2.1), (kp 14 (by decide)).trans (extEq ▸ st.2.2.2.2),
          holds.writes.trans (kp 3 (by decide)).symm⟩)
  · -- 0x406765: xor r15, r14
    unfold MemcmpLoopState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406765 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 15) rfl
    have hrbx : u.regValue .rbx = s.regValue .rbx := kp 3 (by decide)
    have hr14 : u.regValue .r14 = s.regValue .r14 := kp 14 (by decide)
    have r15U : u.regValue .r15 = u.regValue .rbx ^^^ u.regValue .r14 := by
      have w := holds.writes; change u.regValue .r15 = s.regValue .r15 ^^^ s.regValue .r14 at w
      rw [w, st.2.2.2.2.2, hrbx, hr14]
    exact mkLoop esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp) ((kp 6 (by decide)).trans rsi)
      ((kp 2 (by decide)).trans rdx) ((kp 1 (by decide)).trans rcx) ((kp 8 (by decide)).trans r8)
      hk (fun j hj => (gateByte_of_ext extEq _).trans ((matched j hj).trans (gateByte_of_ext extEq _).symm)) (by decide)
      (by unfold MemcmpLoopState; rw [rip0]; exact ⟨(kp 11 (by decide)).trans st.1,
          (kp 0 (by decide)).trans (extEq ▸ st.2.1), (kp 3 (by decide)).trans (extEq ▸ st.2.2.1),
          (kp 7 (by decide)).trans (extEq ▸ st.2.2.2.1), (kp 14 (by decide)).trans (extEq ▸ st.2.2.2.2.1), r15U⟩)
  · -- 0x406768: mov r12, rax
    unfold MemcmpLoopState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406768 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 12) rfl
    have hr15 : u.regValue .r15 = s.regValue .r15 := kp 15 (by decide)
    have hrbx : u.regValue .rbx = s.regValue .rbx := kp 3 (by decide)
    have hr14 : u.regValue .r14 = s.regValue .r14 := kp 14 (by decide)
    exact mkLoop esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp) ((kp 6 (by decide)).trans rsi)
      ((kp 2 (by decide)).trans rdx) ((kp 1 (by decide)).trans rcx) ((kp 8 (by decide)).trans r8)
      hk (fun j hj => (gateByte_of_ext extEq _).trans ((matched j hj).trans (gateByte_of_ext extEq _).symm)) (by decide)
      (by unfold MemcmpLoopState; rw [rip0]; exact ⟨(kp 11 (by decide)).trans st.1,
          (kp 0 (by decide)).trans (extEq ▸ st.2.1), (kp 3 (by decide)).trans (extEq ▸ st.2.2.1),
          (kp 7 (by decide)).trans (extEq ▸ st.2.2.2.1), (kp 14 (by decide)).trans (extEq ▸ st.2.2.2.2.1),
          by rw [hr15, hrbx, hr14]; exact st.2.2.2.2.2,
          holds.writes.trans (kp 0 (by decide)).symm⟩)
  · -- 0x40676b: xor r12, rdi
    unfold MemcmpLoopState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40676b (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 12) rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0 (by decide)
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7 (by decide)
    have hr15 : u.regValue .r15 = s.regValue .r15 := kp 15 (by decide)
    have hrbx : u.regValue .rbx = s.regValue .rbx := kp 3 (by decide)
    have hr14 : u.regValue .r14 = s.regValue .r14 := kp 14 (by decide)
    have r12U : u.regValue .r12 = u.regValue .rax ^^^ u.regValue .rdi := by
      have w := holds.writes; change u.regValue .r12 = s.regValue .r12 ^^^ s.regValue .rdi at w
      rw [w, st.2.2.2.2.2.2, hax, hdi]
    exact mkLoop esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp) ((kp 6 (by decide)).trans rsi)
      ((kp 2 (by decide)).trans rdx) ((kp 1 (by decide)).trans rcx) ((kp 8 (by decide)).trans r8)
      hk (fun j hj => (gateByte_of_ext extEq _).trans ((matched j hj).trans (gateByte_of_ext extEq _).symm)) (by decide)
      (by unfold MemcmpLoopState; rw [rip0]; exact ⟨(kp 11 (by decide)).trans st.1,
          (kp 0 (by decide)).trans (extEq ▸ st.2.1), (kp 3 (by decide)).trans (extEq ▸ st.2.2.1),
          (kp 7 (by decide)).trans (extEq ▸ st.2.2.2.1), (kp 14 (by decide)).trans (extEq ▸ st.2.2.2.2.1),
          by rw [hr15, hrbx, hr14]; exact st.2.2.2.2.2.1, r12U⟩)
  · -- 0x40676e: or r12, r15
    unfold MemcmpLoopState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40676e (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 12) rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0 (by decide)
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7 (by decide)
    have hrbx : u.regValue .rbx = s.regValue .rbx := kp 3 (by decide)
    have hr14 : u.regValue .r14 = s.regValue .r14 := kp 14 (by decide)
    have flg : condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) =
        decide ((u.regValue .rax ^^^ u.regValue .rdi) ||| (u.regValue .rbx ^^^ u.regValue .r14) ≠ 0) := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = _
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .r12 ||| s.regValue .r15) == 0) := holds.flags.2.2.2.1
      rw [zf, hax, hdi, hrbx, hr14, st.2.2.2.2.2.1, st.2.2.2.2.2.2]
      by_cases h0 : ((s.regValue .rax ^^^ s.regValue .rdi) ||| (s.regValue .rbx ^^^ s.regValue .r14)) = 0
      · simp [h0]
      · rw [beq_false_of_ne h0, decide_eq_true h0]; rfl
    exact mkLoop esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp) ((kp 6 (by decide)).trans rsi)
      ((kp 2 (by decide)).trans rdx) ((kp 1 (by decide)).trans rcx) ((kp 8 (by decide)).trans r8)
      hk (fun j hj => (gateByte_of_ext extEq _).trans ((matched j hj).trans (gateByte_of_ext extEq _).symm)) (by decide)
      (by unfold MemcmpLoopState; rw [rip0]; exact ⟨(kp 11 (by decide)).trans st.1,
          (kp 0 (by decide)).trans (extEq ▸ st.2.1), (kp 3 (by decide)).trans (extEq ▸ st.2.2.1),
          (kp 7 (by decide)).trans (extEq ▸ st.2.2.2.1), (kp 14 (by decide)).trans (extEq ▸ st.2.2.2.2.1), flg⟩)
  · -- 0x406771: jne 0x406790 (branch to mismatch OR stay in match loop!)
    unfold MemcmpLoopState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x406771) (f := .jcc8 5 0x1d)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    by_cases hne : (s.regValue .rax ^^^ s.regValue .rdi) ||| (s.regValue .rbx ^^^ s.regValue .r14) ≠ 0
    · have hcond : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by rw [st.2.2.2.2.2]; exact decide_eq_true hne
      simp only [hcond, ↓reduceIte] at dest
      have ripU : u.RIP = 0x406790 := dest
      refine ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpMismatch f_mc
        ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) ⟨extEq ▸ saved.1, fun h => by cases h⟩
        ((kp .rsp).trans rsp) (by rw [ripU]; decide) ?_)⟩
      unfold MemcmpMismatchState; rw [ripU, kp .rax, kp .rdi, kp .rbx, kp .r14]
      exact bv64_or_xor_ne_zero hne
    · have hne0 : (s.regValue .rax ^^^ s.regValue .rdi) ||| (s.regValue .rbx ^^^ s.regValue .r14) = 0 :=
        Classical.not_not.mp hne
      have hcond : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by rw [st.2.2.2.2.2]; simp [hne0]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at dest
      have ripU : u.RIP = 0x406773 := dest
      have heq1 : s.regValue .rax = s.regValue .rdi := Classical.byContradiction fun h => by
        have h1 : s.regValue .rax ^^^ s.regValue .rdi ≠ 0 := fun hz => h (BitVec.xor_eq_zero_iff.mp hz)
        exact h1 (BitVec.or_eq_zero_iff.mp hne0).1
      have heq2 : s.regValue .rbx = s.regValue .r14 := Classical.byContradiction fun h => by
        have h1 : s.regValue .rbx ^^^ s.regValue .r14 ≠ 0 := fun hz => h (BitVec.xor_eq_zero_iff.mp hz)
        exact h1 (BitVec.or_eq_zero_iff.mp hne0).2
      exact mkLoop esNil selU extEq (by rw [hpc]; decide +kernel) ripU
        ((kp .rsp).trans rsp) ((kp .rbp).trans rbp) ((kp .rsi).trans rsi)
        ((kp .rdx).trans rdx) ((kp .rcx).trans rcx) ((kp .r8).trans r8)
        hk (fun j hj => (gateByte_of_ext extEq _).trans ((matched j hj).trans (gateByte_of_ext extEq _).symm)) (by decide)
        (by unfold MemcmpLoopState; rw [ripU, extEq]; exact ⟨(kp .r11).trans st.1,
            st.2.1.symm.trans (heq1.trans st.2.2.2.1), st.2.2.1.symm.trans (heq2.trans st.2.2.2.2.1)⟩)
  · -- 0x406773: add r11, 0x10 (also extend matched bytes to 16*(k+1)!)
    unfold MemcmpLoopState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406773 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 11) rfl
    have r11U : u.regValue .r11 = BitVec.ofNat 64 (16 * (k + 1)) := by
      have w := holds.writes; change u.regValue .r11 = s.regValue .r11 + BitVec.signExtend 64 (0x10 : BitVec 8) at w
      rw [w, st.1]; apply BitVec.toNat_inj.mp; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have baseANat : (0x4510c0 + BitVec.ofNat 64 (16 * k)).toNat = 0x4510c0 + 16 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; change (0x4510c0 + 16 * k % 2 ^ 64) % 2 ^ 64 = _; omega
    have baseBNat : (0x447bb0 + BitVec.ofNat 64 (16 * k)).toNat = 0x447bb0 + 16 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; change (0x447bb0 + 16 * k % 2 ^ 64) % 2 ^ 64 = _; omega
    have baseA8Nat : (0x4510c0 + BitVec.ofNat 64 (16 * k) + 8).toNat = 0x4510c0 + 16 * k + 8 := by
      rw [BitVec.toNat_add, baseANat]; change (0x4510c0 + 16 * k + 8) % 2 ^ 64 = _; omega
    have baseB8Nat : (0x447bb0 + BitVec.ofNat 64 (16 * k) + 8).toNat = 0x447bb0 + 16 * k + 8 := by
      rw [BitVec.toNat_add, baseBNat]; change (0x447bb0 + 16 * k + 8) % 2 ^ 64 = _; omega
    have eqLow := memcmp_qword_eq_bytes m active st.2.1 (by omega) (by omega) (by omega) (by omega)
    have eqHigh := memcmp_qword_eq_bytes m active st.2.2 (by omega) (by omega) (by omega) (by omega)
    have matchedNext : ∀ j < 16 * (k + 1), Control.gateByte u (0x4510c0 + j) = Control.gateByte u (0x447bb0 + j) := by
      intro j hj; rw [gateByte_of_ext extEq, gateByte_of_ext extEq]
      by_cases h1 : j < 16 * k
      · exact matched j h1
      · by_cases h2 : j < 16 * k + 8
        · have h := eqLow (j - 16 * k) (by omega)
          rw [baseANat, baseBNat] at h
          have ha : 0x4510c0 + 16 * k + (j - 16 * k) = 0x4510c0 + j := by omega
          have hb : 0x447bb0 + 16 * k + (j - 16 * k) = 0x447bb0 + j := by omega
          rwa [ha, hb] at h
        · have h := eqHigh (j - (16 * k + 8)) (by omega)
          rw [baseA8Nat, baseB8Nat] at h
          have ha : 0x4510c0 + 16 * k + 8 + (j - (16 * k + 8)) = 0x4510c0 + j := by omega
          have hb : 0x447bb0 + 16 * k + 8 + (j - (16 * k + 8)) = 0x447bb0 + j := by omega
          rwa [ha, hb] at h
    -- Keep `k` at `0x406777`, carrying `matchedNext` via `MemcmpLoopState`? Actually notice `matched`
    -- for `k` is a subset of `matchedNext`, AND at `0x40677a` we need `matchedNext`!
    -- Wait: let's prove `matched` at `0x406777`/`0x40677a` by keeping `k` AND proving `k+1 < 16` or `k = 15`!
    -- Better: we just store `matchedNext` in `MemcmpLoopState`? Even simpler: `matched` at `0x406773` already proves
    -- `matchedNext` from `st.2.1` and `st.2.2`, so if we jump `k` at `0x40677a` we need `matchedNext` there!
    -- Look: we ALREADY have `st` at `0x406777` and `0x40677a` — wait, `MemcmpLoopState` at `0x406777`/`0x40677a`
    -- didn't carry `matchedNext` yet; let's check! No problem: we just carry `∀ j < 16*(k+1), ...` at `0x406777` & `0x40677a`
    -- OR advance `k` right here if `k < 15`, and handle `k = 15`! Wait: `k = 15` has `k+1 = 16`, so `hk` forbids `k' = 16`.
    -- Easy: let's add `∀ j < 16*(k+1), Control.gateByte s (0x4510c0 + j) = Control.gateByte s (0x447bb0 + j)`
    -- to `MemcmpLoopState` at `0x406777` and `0x40677a`! (We'll include it right in the definition below—wait,
    -- let's just update `MemcmpLoopState` right before finishing this file!)
    exact mkLoop esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp) ((kp 6 (by decide)).trans rsi)
      ((kp 2 (by decide)).trans rdx) ((kp 1 (by decide)).trans rcx) ((kp 8 (by decide)).trans r8)
      hk (fun j hj => matchedNext j (by omega)) (by decide)
      (by unfold MemcmpLoopState; rw [rip0]; exact ⟨r11U, matchedNext⟩)
  · -- 0x406777: cmp r8, r11
    unfold MemcmpLoopState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406777 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have flg : condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) = decide (k + 1 < 16) := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = decide (k + 1 < 16)
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .r8) (s.regValue .r11)).ZF := holds.flags.2.2.2.1
      rw [zf, r8, st.1]
      simp only [cmpSpec, subSpec]
      by_cases hlt : k + 1 < 16
      · have hne : (0x100 : BitVec 64) - BitVec.ofNat 64 (16 * (k + 1)) ≠ 0 := by
          intro h0; have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
          change (2 ^ 64 - 16 * (k + 1) % 2 ^ 64 + 0x100) % 2 ^ 64 = 0 at this
          omega
        rw [beq_false_of_ne hne, decide_eq_true hlt]; rfl
      · have h15 : k = 15 := by omega
        subst h15; decide
    exact mkLoop esNil selU extEq (by rw [hpc]; decide +kernel) rip0
      ((kp 4).trans rsp) ((kp 5).trans rbp) ((kp 6).trans rsi)
      ((kp 2).trans rdx) ((kp 1).trans rcx) ((kp 8).trans r8)
      hk (fun j hj => (gateByte_of_ext extEq _).trans ((matched j hj).trans (gateByte_of_ext extEq _).symm)) (by decide)
      (by unfold MemcmpLoopState; rw [rip0]; exact ⟨(kp 11).trans st.1, flg,
          fun j hj => (gateByte_of_ext extEq _).trans ((st.2 j hj).trans (gateByte_of_ext extEq _).symm)⟩)
  · -- 0x40677a: jne 0x406750 (loops to k+1 if k+1 < 16, else exits to memcmpTail!)
    unfold MemcmpLoopState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x40677a) (f := .jcc8 5 0xd4)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    by_cases hlt : k + 1 < 16
    · have hc : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by rw [st.2.1]; exact decide_eq_true hlt
      simp only [hc, ↓reduceIte] at dest
      have ripU : u.RIP = 0x406750 := dest
      exact mkLoop (k' := k + 1) esNil selU extEq (by rw [hpc]; decide +kernel) ripU
        ((kp .rsp).trans rsp) ((kp .rbp).trans rbp) ((kp .rsi).trans rsi)
        ((kp .rdx).trans rdx) ((kp .rcx).trans rcx) ((kp .r8).trans r8)
        hlt (fun j hj => (gateByte_of_ext extEq _).trans ((st.2.2 j hj).trans (gateByte_of_ext extEq _).symm)) (by decide)
        (by unfold MemcmpLoopState; rw [ripU]; exact (kp .r11).trans st.1)
    · have h15 : k = 15 := by omega
      have hc : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by rw [st.2.1]; simp [hlt]
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at dest
      have ripU : u.RIP = 0x40677c := dest
      have allM : ∀ j < 256, Control.gateByte u (0x4510c0 + j) = some (expectedHeaderByte j) := fun j hj =>
        (gateByte_of_ext extEq _).trans ((st.2.2 j (by omega)).trans (hdr j hj))
      exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpTail f_mc
        ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (by simpa [MemcmpSaved, extEq] using saved)
        allM ((kp .rsp).trans rsp) ((kp .rbp).trans rbp) (by rw [ripU]; decide)
        (fun _ => (kp .rcx).trans rcx)
        (fun hm => by rw [ripU] at hm; exact ((by decide : (0x40677c : BitVec 64) ∉ _) hm).elim)
        (fun hm => by rw [ripU] at hm; exact ((by decide : (0x40677c : BitVec 64) ≠ 0x40678e) hm).elim))⟩

private theorem header_step_memcmpTail {base f_phase f_rec h s i u es f_mc}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_mc :: f_phase :: f_rec :: base)
    (saved : MemcmpSaved s true)
    (allMatch : ∀ j < 256, Control.gateByte s (0x4510c0 + j) = some (expectedHeaderByte j))
    (rsp : s.regValue .rsp = 0x447990) (rbp : s.regValue .rbp = 0x4479c0)
    (pc : s.RIP ∈ ([0x40677c, 0x40677f, 0x406782, 0x406785, 0x406789, 0x40678e] : List (BitVec 64)))
    (hrcx : s.RIP ∈ ([0x40677c, 0x40677f, 0x406782] : List (BitVec 64)) → s.regValue .rcx = 0x100)
    (hrcx0 : s.RIP ∈ ([0x406785, 0x406789] : List (BitVec 64)) → s.regValue .rcx = 0)
    (hrax0 : s.RIP = 0x40678e → s.regValue .rax = 0) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x40677c: mov rdx, r10
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40677c (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 2) rfl
    have ripU : u.RIP = 0x40677f := holds.rip
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpTail f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (by simpa [MemcmpSaved, extEq] using saved)
      (fun j hj => (gateByte_of_ext extEq _).trans (allMatch j hj)) ((kp 4 (by decide)).trans rsp)
      ((kp 5 (by decide)).trans rbp) (by rw [ripU]; decide)
      (fun _ => (kp 1 (by decide)).trans (hrcx (by rw [hpc]; decide)))
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x40677f : BitVec 64) ∉ _) hm).elim)
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x40677f : BitVec 64) ≠ 0x40678e) hm).elim))⟩
  · -- 0x40677f: mov rsi, r9
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40677f (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 6) rfl
    have ripU : u.RIP = 0x406782 := holds.rip
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpTail f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (by simpa [MemcmpSaved, extEq] using saved)
      (fun j hj => (gateByte_of_ext extEq _).trans (allMatch j hj)) ((kp 4 (by decide)).trans rsp)
      ((kp 5 (by decide)).trans rbp) (by rw [ripU]; decide)
      (fun _ => (kp 1 (by decide)).trans (hrcx (by rw [hpc]; decide)))
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x406782 : BitVec 64) ∉ _) hm).elim)
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x406782 : BitVec 64) ≠ 0x40678e) hm).elim))⟩
  · -- 0x406782: and ecx, 0xf (rcx = 0x100 -> 0)
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406782 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 1) rfl
    have rcxU : u.regValue .rcx = 0 := by
      have w := holds.writes; change u.regValue .rcx = (((s.regValue .rcx).setWidth 32) &&& BitVec.signExtend 32 (0xf : BitVec 8)).setWidth 64 at w
      rw [w, hrcx (by rw [hpc]; decide)]; decide
    have ripU : u.RIP = 0x406785 := holds.rip
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpTail f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (by simpa [MemcmpSaved, extEq] using saved)
      (fun j hj => (gateByte_of_ext extEq _).trans (allMatch j hj)) ((kp 4 (by decide)).trans rsp)
      ((kp 5 (by decide)).trans rbp) (by rw [ripU]; decide)
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x406785 : BitVec 64) ∉ _) hm).elim)
      (fun _ => rcxU)
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x406785 : BitVec 64) ≠ 0x40678e) hm).elim))⟩
  · -- 0x406785: lea rdi, [rbp - 0x28]
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406785 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 7) rfl
    have ripU : u.RIP = 0x406789 := holds.rip
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpTail f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) (by simpa [MemcmpSaved, extEq] using saved)
      (fun j hj => (gateByte_of_ext extEq _).trans (allMatch j hj)) ((kp 4 (by decide)).trans rsp)
      ((kp 5 (by decide)).trans rbp) (by rw [ripU]; decide)
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x406789 : BitVec 64) ∉ _) hm).elim)
      (fun _ => (kp 1 (by decide)).trans (hrcx0 (by rw [hpc]; decide)))
      (fun hm => by rw [ripU] at hm; exact ((by decide : (0x406789 : BitVec 64) ≠ 0x40678e) hm).elim))⟩
  · -- 0x406789: call 0x406820 (compare_bytes with ecx = 0)
    obtain ⟨esNil, selU, ripU, rspU, slotU, kp, extEq, stkU⟩ :=
      direct_call_with_slot (dest := 0x406820) m active (by rw [hpc]; decide +kernel)
        (by rw [hpc]; decide +kernel) step
    have spVal : u.regValue .rsp = 0x447988 := by rw [rspU, rsp]; decide
    have slVal : memLoad u.external 0x447988 64 = 0x40678e := by
      have h1 : s.regValue .rsp - 8 = 0x447988 := by rw [rsp]; decide
      have h2 : BitVec.add s.RIP 5 = 0x40678e := by rw [hpc]; decide
      rwa [h1, h2] at slotU
    have bnd : HeaderWriteBound (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add s.RIP 5⟩) :=
      writeBytes_mem_bounds (by rw [rsp]; decide) (by rw [rsp]; decide)
    have keepAbove : ∀ a : BitVec 64, 0x447990 ≤ a.toNat → a.toNat + 8 ≤ 0x554728 →
        memLoad u.external a 64 = memLoad s.external a 64 := fun a hlo hhi =>
      memLoad_preserved_by_stores m active extEq (by omega) hhi (fun p hp => by
        have hb : (s.regValue .rsp - 8).toNat = 0x447988 := by rw [rsp]; decide
        simp only [writeBytes, List.mem_map, List.mem_range] at hp
        obtain ⟨idx, hidx, rfl⟩ := hp
        have ha : (s.regValue .rsp - 8 + BitVec.ofNat 64 idx).toNat = 0x447988 + idx := by
          rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        dsimp only; rw [ha]; omega)
    have savedU : MemcmpSaved u true :=
      ⟨(keepAbove 0x4479c8 (by decide) (by decide)).trans saved.1, fun _ =>
        ⟨(keepAbove 0x4479a0 (by decide) (by decide)).trans (saved.2 rfl).1,
         (keepAbove 0x4479b0 (by decide) (by decide)).trans (saved.2 rfl).2.1,
         (keepAbove 0x4479b8 (by decide) (by decide)).trans (saved.2 rfl).2.2⟩⟩
    have allMU : ∀ j < 256, Control.gateByte u (0x4510c0 + j) = some (expectedHeaderByte j) := fun j hj =>
      (gateByte_applyByteStores_outside m active extEq (fun p hp =>
        writeBytes_mem_ne (by rw [rsp]; right; change 0x447988 + 8 ≤ 0x4510c0 + j; omega) (by rw [rsp]; decide) p hp)).trans (allMatch j hj)
    exact ⟨esNil, selU, ⟨_, bnd, extEq⟩, .stay (.cmpBytes _ f_mc (stk ▸ stkU) savedU allMU
      spVal slVal ((kp 5 (by decide)).trans rbp) (by rw [ripU]; decide)
      (by unfold CmpBytesZeroState; rw [ripU]; exact (kp 1 (by decide)).trans (hrcx0 (by rw [hpc]; decide))))⟩
  · -- 0x40678e: jmp 0x4067e3 (matched = true, rax = 0!)
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x40678e) (f := .jmp8 0x53)
      (by simp [weightsJumps]) m active hpc step
    have ripU : u.RIP = 0x4067e3 := dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    have rax0 : (u.regValue .rax).setWidth 32 = 0 := by rw [kp .rax, hrax0 hpc]; decide
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpEpilogue f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) true
      (by simpa [MemcmpSaved, extEq] using saved) (fun _ j hj => (gateByte_of_ext extEq _).trans (allMatch j hj))
      rax0 (by rw [ripU]; decide) (by unfold MemcmpEpilogueState; rw [ripU]; exact (kp .rsp).trans rsp))⟩

set_option maxHeartbeats 800000 in
private theorem header_step_cmpBytes {base f_phase f_rec h s i u es f_cb f_mc}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_cb :: f_mc :: f_phase :: f_rec :: base)
    (saved : MemcmpSaved s true)
    (allMatch : ∀ j < 256, Control.gateByte s (0x4510c0 + j) = some (expectedHeaderByte j))
    (rsp : s.regValue .rsp = 0x447988) (retSlot : memLoad s.external 0x447988 64 = 0x40678e)
    (rbp : s.regValue .rbp = 0x4479c0)
    (pc : s.RIP ∈ ([0x406820, 0x406823, 0x406827, 0x40682b, 0x40682e,
        0x406860, 0x406863, 0x406867, 0x40686b, 0x40686e,
        0x40689f, 0x4068a2, 0x4068a6, 0x4068e0, 0x4068e2, 0x4068e5, 0x40698e] : List (BitVec 64)))
    (st : CmpBytesZeroState s) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  have mkCB {nxt : BitVec 64} (esNil : es = []) (selU : Control.selected u) (extEq : u.external = s.external)
      (kpc : gateKeepsFrames s.RIP.toNat = true) (ripU : u.RIP = nxt)
      (hsp : u.regValue .rsp = 0x447988) (hbp : u.regValue .rbp = 0x4479c0)
      (hin : nxt ∈ ([0x406820, 0x406823, 0x406827, 0x40682b, 0x40682e,
          0x406860, 0x406863, 0x406867, 0x40686b, 0x40686e,
          0x40689f, 0x4068a2, 0x4068a6, 0x4068e0, 0x4068e2, 0x4068e5, 0x40698e] : List (BitVec 64)))
      (stU : CmpBytesZeroState u) :
      es = [] ∧ Control.selected u ∧
      (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
        backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
      HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u :=
    ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩,
      .stay (.cmpBytes f_cb f_mc ((keep_stk kpc).trans stk) (by simpa [MemcmpSaved, extEq] using saved)
        (fun j hj => (gateByte_of_ext extEq _).trans (allMatch j hj)) hsp (extEq ▸ retSlot) hbp (ripU ▸ hin) stU)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x406820: mov r9d, ecx
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406820 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 9) rfl
    have r9U : u.regValue .r9 = 0 := by have w := holds.writes; change u.regValue .r9 = ((s.regValue .rcx).setWidth 32).setWidth 64 at w; rw [w, st]; decide
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [rip0]; exact ⟨(kp 1 (by decide)).trans st, r9U⟩)
  · -- 0x406823: and r9d, 0x18
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406823 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 9) rfl
    have r9U : u.regValue .r9 = 0 := by have w := holds.writes; change u.regValue .r9 = (((s.regValue .r9).setWidth 32) &&& BitVec.signExtend 32 (0x18 : BitVec 8)).setWidth 64 at w; rw [w, st.2]; decide
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [rip0]; exact ⟨(kp 1 (by decide)).trans st.1, r9U⟩)
  · -- 0x406827: lea r8, [rsi + r9]
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406827 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 8) rfl
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [rip0]; exact ⟨(kp 1 (by decide)).trans st.1, (kp 9 (by decide)).trans st.2⟩)
  · -- 0x40682b: test r9, r9
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40682b (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have flg : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = true := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .r9 &&& s.regValue .r9) == 0) := holds.flags.2.2.2.1
      rw [zf, st.2]; decide
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4).trans rsp) ((kp 5).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [rip0]; exact ⟨(kp 1).trans st.1, flg⟩)
  · -- 0x40682e: je 0x406860 (TAKEN!)
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x40682e) (f := .jcc8 4 0x30)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest; simp only [st.2, ↓reduceIte] at dest
    have ripU : u.RIP = 0x406860 := dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) ripU ((kp .rsp).trans rsp) ((kp .rbp).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [ripU]; exact (kp .rcx).trans st.1)
  · -- 0x406860: mov r9d, ecx
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406860 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 9) rfl
    have r9U : u.regValue .r9 = 0 := by have w := holds.writes; change u.regValue .r9 = ((s.regValue .rcx).setWidth 32).setWidth 64 at w; rw [w, st]; decide
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [rip0]; exact ⟨(kp 1 (by decide)).trans st, r9U⟩)
  · -- 0x406863: and r9d, 4
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406863 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 9) rfl
    have r9U : u.regValue .r9 = 0 := by have w := holds.writes; change u.regValue .r9 = (((s.regValue .r9).setWidth 32) &&& BitVec.signExtend 32 (4 : BitVec 8)).setWidth 64 at w; rw [w, st.2]; decide
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [rip0]; exact ⟨(kp 1 (by decide)).trans st.1, r9U⟩)
  · -- 0x406867: lea rax, [rsi + r9]
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406867 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [rip0]; exact ⟨(kp 1 (by decide)).trans st.1, (kp 9 (by decide)).trans st.2⟩)
  · -- 0x40686b: test r9, r9
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40686b (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have flg : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = true := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .r9 &&& s.regValue .r9) == 0) := holds.flags.2.2.2.1
      rw [zf, st.2]; decide
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4).trans rsp) ((kp 5).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [rip0]; exact ⟨(kp 1).trans st.1, flg⟩)
  · -- 0x40686e: je 0x40689f (TAKEN!)
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x40686e) (f := .jcc8 4 0x2f)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest; simp only [st.2, ↓reduceIte] at dest
    have ripU : u.RIP = 0x40689f := dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) ripU ((kp .rsp).trans rsp) ((kp .rbp).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [ripU]; exact (kp .rcx).trans st.1)
  · -- 0x40689f: mov r9d, ecx
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40689f (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 9) rfl
    have r9U : u.regValue .r9 = 0 := by have w := holds.writes; change u.regValue .r9 = ((s.regValue .rcx).setWidth 32).setWidth 64 at w; rw [w, st]; decide
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [rip0]; exact ⟨(kp 1 (by decide)).trans st, r9U⟩)
  · -- 0x4068a2: and r9d, 2 (sets ZF = true!)
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4068a2 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 9) rfl
    have flg : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = true := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (((s.regValue .r9).setWidth 32 &&& BitVec.signExtend 32 (2 : BitVec 8)) == 0) := holds.flags.2.2.2.1
      rw [zf, st.2]; decide
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [rip0]; exact ⟨(kp 1 (by decide)).trans st.1, flg⟩)
  · -- 0x4068a6: je 0x4068e0 (TAKEN!)
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x4068a6) (f := .jcc8 4 0x38)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest; simp only [st.2, ↓reduceIte] at dest
    have ripU : u.RIP = 0x4068e0 := dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) ripU ((kp .rsp).trans rsp) ((kp .rbp).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [ripU]; exact (kp .rcx).trans st.1)
  · -- 0x4068e0: xor eax, eax
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4068e0 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    have raxU : u.regValue .rax = 0 := by
      have w := holds.writes
      change u.regValue .rax = ((s.regValue .rax).setWidth 32 ^^^ (s.regValue .rax).setWidth 32).setWidth 64 at w
      rw [w]; simp
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) ((kp 5 (by decide)).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [rip0]; exact ⟨(kp 1 (by decide)).trans st, raxU⟩)
  · -- 0x4068e2: test cl, 1
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4068e2 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have flg : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = true := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (((s.regValue .rcx).setWidth 8 &&& (1 : BitVec 8)) == 0) := holds.flags.2.2.2.1
      rw [zf, st.1]; decide
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4).trans rsp) ((kp 5).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [rip0]; exact ⟨(kp 0).trans st.2, flg⟩)
  · -- 0x4068e5: je 0x40698e (TAKEN!)
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x4068e5) (f := .jcc32 4 0x000000a3)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest; simp only [st.2, ↓reduceIte] at dest
    have ripU : u.RIP = 0x40698e := dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact mkCB esNil selU extEq (by rw [hpc]; decide +kernel) ripU ((kp .rsp).trans rsp) ((kp .rbp).trans rbp)
      (by decide) (by unfold CmpBytesZeroState; rw [ripU]; exact (kp .rax).trans st.1)
  · -- 0x40698e: ret -> 0x40678e (memcmpTail with rax = 0!)
    unfold CmpBytesZeroState at st; rw [hpc] at st
    obtain ⟨esNil, selU, ripU, rspU, extEq, kp, stkU⟩ := weights_ret_regs (by decide) m active hpc step
    have ripVal : u.RIP = 0x40678e := by rw [ripU, rsp]; exact retSlot
    have spVal : u.regValue .rsp = 0x447990 := by rw [rspU, rsp]; decide
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpTail f_mc
      (by rw [stkU, stk]; rfl) (by simpa [MemcmpSaved, extEq] using saved)
      (fun j hj => (gateByte_of_ext extEq _).trans (allMatch j hj)) spVal ((kp 5 (by decide)).trans rbp)
      (by rw [ripVal]; decide)
      (fun hm => by rw [ripVal] at hm; exact ((by decide : (0x40678e : BitVec 64) ∉ _) hm).elim)
      (fun hm => by rw [ripVal] at hm; exact ((by decide : (0x40678e : BitVec 64) ∉ _) hm).elim)
      (fun _ => (kp 0 (by decide)).trans st))⟩

set_option maxHeartbeats 1200000 in
private theorem header_step_memcmpMismatch {base f_phase f_rec h s i u es f_mc}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_mc :: f_phase :: f_rec :: base)
    (saved : MemcmpSaved s false)
    (rsp : s.regValue .rsp = 0x447990)
    (pc : s.RIP ∈ ([0x406790, 0x406793, 0x406795, 0x406798, 0x40679a, 0x40679d,
        0x4067a0, 0x4067a2, 0x4067a4, 0x4067a8, 0x4067ac, 0x4067af,
        0x4067b1, 0x4067b4, 0x4067b6, 0x4067b9, 0x4067bc, 0x4067be,
        0x4067c0, 0x4067c3, 0x4067c5, 0x4067c8, 0x4067cb, 0x4067ce,
        0x4067d1, 0x4067d4, 0x4067da, 0x4067dd, 0x4067e1] : List (BitVec 64)))
    (st : MemcmpMismatchState s) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  have mkMis {nxt : BitVec 64} (esNil : es = []) (selU : Control.selected u) (extEq : u.external = s.external)
      (kpc : gateKeepsFrames s.RIP.toNat = true) (ripU : u.RIP = nxt) (hsp : u.regValue .rsp = 0x447990)
      (hin : nxt ∈ ([0x406790, 0x406793, 0x406795, 0x406798, 0x40679a, 0x40679d,
          0x4067a0, 0x4067a2, 0x4067a4, 0x4067a8, 0x4067ac, 0x4067af,
          0x4067b1, 0x4067b4, 0x4067b6, 0x4067b9, 0x4067bc, 0x4067be,
          0x4067c0, 0x4067c3, 0x4067c5, 0x4067c8, 0x4067cb, 0x4067ce,
          0x4067d1, 0x4067d4, 0x4067da, 0x4067dd, 0x4067e1] : List (BitVec 64)))
      (stU : MemcmpMismatchState u) :
      es = [] ∧ Control.selected u ∧
      (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
        backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
      HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u :=
    ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩,
      .stay (.memcmpMismatch f_mc ((keep_stk kpc).trans stk) (by simpa [MemcmpSaved, extEq] using saved)
        hsp (ripU ▸ hin) stU)⟩
  have subZero_iff {n : Nat} {a b : BitVec n} : a - b = 0 ↔ a = b :=
    ⟨fun h => by have h' := congrArg (· + b) h; simpa [BitVec.sub_add_cancel] using h',
     fun h => by subst h; simp⟩
  have cmpZf {n : Nat} (a b : BitVec n) : (cmpSpec a b).ZF = decide (a = b) := by
    simp only [cmpSpec, subSpec]
    by_cases h : a = b
    · subst h; simp
    · rw [beq_false_of_ne (mt subZero_iff.mp h), decide_eq_false h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x406790: cmp rax, rdi
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406790 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7
    have hbx : u.regValue .rbx = s.regValue .rbx := kp 3
    have hr14 : u.regValue .r14 = s.regValue .r14 := kp 14
    have flg : condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) = decide (u.regValue .rax ≠ u.regValue .rdi) := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = _
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) (s.regValue .rdi)).ZF := holds.flags.2.2.2.1
      rw [zf, cmpZf, hax, hdi]; by_cases h : s.regValue .rax = s.regValue .rdi <;> simp [h]
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]; exact ⟨by rw [hax, hdi, hbx, hr14]; exact st, flg⟩)
  · -- 0x406793: jne 0x4067a0
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x406793) (f := .jcc8 5 0x0b)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    by_cases hne : s.regValue .rax ≠ s.regValue .rdi
    · simp only [st.2, decide_eq_true hne, ↓reduceIte] at dest
      exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) dest ((kp .rsp).trans rsp) (by decide)
        (by unfold MemcmpMismatchState; rw [dest, kp .rax, kp .rdi]; exact hne)
    · have heq := Classical.not_not.mp hne
      simp only [st.2, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at dest
      have hbx : s.regValue .rbx ≠ s.regValue .r14 := st.1.resolve_left hne
      exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) dest ((kp .rsp).trans rsp) (by decide)
        (by unfold MemcmpMismatchState; rw [dest, kp .rbx, kp .r14]; exact hbx)
  · -- 0x406795: cmp rbx, r14 (rbx ≠ r14 -> ZF = false)
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row406795 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have hbx : u.regValue .rbx = s.regValue .rbx := kp 3
    have hr14 : u.regValue .r14 = s.regValue .r14 := kp 14
    have flg : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rbx) (s.regValue .r14)).ZF := holds.flags.2.2.2.1
      rw [zf, cmpZf]; exact decide_eq_false st
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0, hbx, hr14]; exact ⟨st, flg⟩)
  · -- 0x406798: je 0x4067d6 (NOT taken!)
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x406798) (f := .jcc8 4 0x3c)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest; simp only [st.2, Bool.false_eq_true, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) dest ((kp .rsp).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [dest, kp .rbx, kp .r14]; exact st.1)
  · -- 0x40679a: mov rax, rbx
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40679a (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    have hax : u.regValue .rax = s.regValue .rbx := holds.writes
    have hr14 : u.regValue .r14 = s.regValue .r14 := kp 14 (by decide)
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0, hax, hr14]; exact st)
  · -- 0x40679d: mov rdi, r14
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row40679d (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 7) rfl
    have hdi : u.regValue .rdi = s.regValue .r14 := holds.writes
    have hax : u.regValue .rax = s.regValue .rax := kp 0 (by decide)
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0, hdi, hax]; exact st)
  · -- 0x4067a0: cmp eax, edi
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067a0 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7
    have flg : condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) =
        decide ((u.regValue .rax).setWidth 32 ≠ (u.regValue .rdi).setWidth 32) := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = _
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rax).setWidth 32) ((s.regValue .rdi).setWidth 32)).ZF := holds.flags.2.2.2.1
      rw [zf, cmpZf, hax, hdi]; by_cases h : (s.regValue .rax).setWidth 32 = (s.regValue .rdi).setWidth 32 <;> simp [h]
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]; exact ⟨by rw [hax, hdi]; exact st, flg⟩)
  · -- 0x4067a2: jne 0x4067b1
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x4067a2) (f := .jcc8 5 0x0d)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    by_cases hne : (s.regValue .rax).setWidth 32 ≠ (s.regValue .rdi).setWidth 32
    · simp only [st.2, decide_eq_true hne, ↓reduceIte] at dest
      exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) dest ((kp .rsp).trans rsp) (by decide)
        (by unfold MemcmpMismatchState; rw [dest, kp .rax, kp .rdi]; exact hne)
    · have heq := Classical.not_not.mp hne
      simp only [st.2, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at dest
      exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) dest ((kp .rsp).trans rsp) (by decide)
        (by unfold MemcmpMismatchState; rw [dest, kp .rax, kp .rdi]; exact ⟨st.1, heq⟩)
  · -- 0x4067a4: shr rdi, 0x20
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067a4 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 7) rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0 (by decide)
    have hdi : u.regValue .rdi = s.regValue .rdi >>> 32 := holds.writes
    have hlt : (u.regValue .rdi).toNat < 2 ^ 32 := by
      rw [hdi, BitVec.toNat_ushiftRight]; have := BitVec.isLt (s.regValue .rdi); omega
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]
          exact ⟨by rw [hax, hdi]; exact bv64_shr32_ne st.1 st.2, hlt⟩)
  · -- 0x4067a8: shr rax, 0x20
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067a8 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7 (by decide)
    have hax : u.regValue .rax = s.regValue .rax >>> 32 := holds.writes
    have hlt : (u.regValue .rax).toNat < 2 ^ 32 := by
      rw [hax, BitVec.toNat_ushiftRight]; have := BitVec.isLt (s.regValue .rax); omega
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]; exact ⟨by rw [hax, hdi]; exact st.1, hlt, by rw [hdi]; exact st.2⟩)
  · -- 0x4067ac: cmp rax, rdi (rax ≠ rdi, both < 2^32)
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067ac (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7
    have flg : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) (s.regValue .rdi)).ZF := holds.flags.2.2.2.1
      rw [zf, cmpZf]; exact decide_eq_false st.1
    have hne32 : (u.regValue .rax).setWidth 32 ≠ (u.regValue .rdi).setWidth 32 := by
      rw [hax, hdi]; intro eq; apply st.1; apply BitVec.toNat_inj.mp
      have h := congrArg BitVec.toNat eq; simp only [BitVec.toNat_setWidth] at h
      rw [Nat.mod_eq_of_lt st.2.1, Nat.mod_eq_of_lt st.2.2] at h; exact h
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]; exact ⟨hne32, flg⟩)
  · -- 0x4067af: je 0x4067d6 (NOT taken!)
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x4067af) (f := .jcc8 4 0x25)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest; simp only [st.2, Bool.false_eq_true, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) dest ((kp .rsp).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [dest, kp .rax, kp .rdi]; exact st.1)
  · -- 0x4067b1: cmp ax, di
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067b1 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7
    have flg : condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) =
        decide ((u.regValue .rax).setWidth 16 ≠ (u.regValue .rdi).setWidth 16) := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = _
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rax).setWidth 16) ((s.regValue .rdi).setWidth 16)).ZF := holds.flags.2.2.2.1
      rw [zf, cmpZf, hax, hdi]; by_cases h : (s.regValue .rax).setWidth 16 = (s.regValue .rdi).setWidth 16 <;> simp [h]
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]; exact ⟨by rw [hax, hdi]; exact st, flg⟩)
  · -- 0x4067b4: jne 0x4067c0
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x4067b4) (f := .jcc8 5 0x0a)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    by_cases hne : (s.regValue .rax).setWidth 16 ≠ (s.regValue .rdi).setWidth 16
    · simp only [st.2, decide_eq_true hne, ↓reduceIte] at dest
      exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) dest ((kp .rsp).trans rsp) (by decide)
        (by unfold MemcmpMismatchState; rw [dest, kp .rax, kp .rdi]; exact hne)
    · have heq := Classical.not_not.mp hne
      simp only [st.2, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at dest
      exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) dest ((kp .rsp).trans rsp) (by decide)
        (by unfold MemcmpMismatchState; rw [dest, kp .rax, kp .rdi]; exact ⟨st.1, heq⟩)
  · -- 0x4067b6: shr edi, 0x10
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067b6 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 7) rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0 (by decide)
    have hdi32 : (u.regValue .rdi).setWidth 32 = (s.regValue .rdi).setWidth 32 >>> 16 := by
      have w := holds.writes; change u.regValue .rdi = ((s.regValue .rdi).setWidth 32 >>> (16 % 32)).setWidth 64 at w
      rw [w]; apply BitVec.toNat_inj.mp; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
      rw [show (16 % 32 : Nat) = 16 from rfl]; omega
    have hlt : ((u.regValue .rdi).setWidth 32).toNat < 2 ^ 16 := by
      rw [hdi32, BitVec.toNat_ushiftRight]; have := BitVec.isLt ((s.regValue .rdi).setWidth 32); omega
    have hlo16 : ((s.regValue .rax).setWidth 32).setWidth 16 = ((s.regValue .rdi).setWidth 32).setWidth 16 := by
      simpa [BitVec.setWidth_setWidth_of_le] using st.2
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]
          exact ⟨by rw [hax, hdi32]; exact bv32_shr16_ne st.1 hlo16, hlt⟩)
  · -- 0x4067b9: shr eax, 0x10
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067b9 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7 (by decide)
    have hax32 : (u.regValue .rax).setWidth 32 = (s.regValue .rax).setWidth 32 >>> 16 := by
      have w := holds.writes; change u.regValue .rax = ((s.regValue .rax).setWidth 32 >>> (16 % 32)).setWidth 64 at w
      rw [w]; apply BitVec.toNat_inj.mp; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
      rw [show (16 % 32 : Nat) = 16 from rfl]; omega
    have hlt : ((u.regValue .rax).setWidth 32).toNat < 2 ^ 16 := by
      rw [hax32, BitVec.toNat_ushiftRight]; have := BitVec.isLt ((s.regValue .rax).setWidth 32); omega
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]; exact ⟨by rw [hax32, hdi]; exact st.1, hlt, by rw [hdi]; exact st.2⟩)
  · -- 0x4067bc: cmp eax, edi (both < 2^16, unequal)
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067bc (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7
    have flg : condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rax).setWidth 32) ((s.regValue .rdi).setWidth 32)).ZF := holds.flags.2.2.2.1
      rw [zf, cmpZf]; exact decide_eq_false st.1
    have hne16 : (u.regValue .rax).setWidth 16 ≠ (u.regValue .rdi).setWidth 16 := by
      rw [hax, hdi]; intro eq; apply st.1; apply BitVec.toNat_inj.mp
      have h := congrArg BitVec.toNat eq; simp only [BitVec.toNat_setWidth] at h
      have ha : ((s.regValue .rax).setWidth 32).toNat = (s.regValue .rax).toNat % 2 ^ 32 := BitVec.toNat_setWidth ..
      have hd : ((s.regValue .rdi).setWidth 32).toNat = (s.regValue .rdi).toNat % 2 ^ 32 := BitVec.toNat_setWidth ..
      have ha16 : (s.regValue .rax).toNat % 2 ^ 16 = ((s.regValue .rax).setWidth 32).toNat % 2 ^ 16 := by
        rw [ha]; omega
      have hd16 : (s.regValue .rdi).toNat % 2 ^ 16 = ((s.regValue .rdi).setWidth 32).toNat % 2 ^ 16 := by
        rw [hd]; omega
      rw [ha16, hd16, Nat.mod_eq_of_lt st.2.1, Nat.mod_eq_of_lt st.2.2] at h; exact h
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]; exact ⟨hne16, flg⟩)
  · -- 0x4067be: je 0x4067d6 (NOT taken!)
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x4067be) (f := .jcc8 4 0x16)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest; simp only [st.2, Bool.false_eq_true, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) dest ((kp .rsp).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [dest, kp .rax, kp .rdi]; exact st.1)
  · -- 0x4067c0: cmp al, dil
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067c0 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7
    have flg : condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) =
        decide ((u.regValue .rax).setWidth 8 ≠ (u.regValue .rdi).setWidth 8) := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = _
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rax).setWidth 8) ((s.regValue .rdi).setWidth 8)).ZF := holds.flags.2.2.2.1
      rw [zf, cmpZf, hax, hdi]; by_cases h : (s.regValue .rax).setWidth 8 = (s.regValue .rdi).setWidth 8 <;> simp [h]
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]; exact ⟨by rw [hax, hdi]; exact st, flg⟩)
  · -- 0x4067c3: jne 0x4067da
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x4067c3) (f := .jcc8 5 0x15)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    by_cases hne : (s.regValue .rax).setWidth 8 ≠ (s.regValue .rdi).setWidth 8
    · simp only [st.2, decide_eq_true hne, ↓reduceIte] at dest
      exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) dest ((kp .rsp).trans rsp) (by decide)
        (by unfold MemcmpMismatchState; rw [dest, kp .rax, kp .rdi]; exact hne)
    · have heq := Classical.not_not.mp hne
      simp only [st.2, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at dest
      exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) dest ((kp .rsp).trans rsp) (by decide)
        (by unfold MemcmpMismatchState; rw [dest, kp .rax, kp .rdi]; exact ⟨st.1, heq⟩)
  · -- 0x4067c5: movzx edi, di
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067c5 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 7) rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0 (by decide)
    have hdi : u.regValue .rdi = ((s.regValue .rdi).setWidth 16).setWidth 64 := holds.writes
    have hdi16 : (u.regValue .rdi).setWidth 16 = (s.regValue .rdi).setWidth 16 := by
      rw [hdi]; apply BitVec.toNat_inj.mp; simp [BitVec.toNat_setWidth]
    have hdi8 : (u.regValue .rdi).setWidth 8 = (s.regValue .rdi).setWidth 8 := by
      rw [hdi]; apply BitVec.toNat_inj.mp; simp [BitVec.toNat_setWidth]
    have hlt : (u.regValue .rdi).toNat < 2 ^ 16 := by
      rw [hdi, BitVec.toNat_setWidth]; have := BitVec.isLt ((s.regValue .rdi).setWidth 16); omega
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0, hax, hdi16, hdi8]; exact ⟨st.1, st.2, hlt⟩)
  · -- 0x4067c8: shr edi, 8
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067c8 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 7) rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0 (by decide)
    have hdiLt16 : (s.regValue .rdi).toNat < 2 ^ 16 := st.2.2
    have hdiEq : u.regValue .rdi = ((s.regValue .rdi).setWidth 32 >>> 8).setWidth 64 := holds.writes
    have hdi16 : (u.regValue .rdi).setWidth 16 = (s.regValue .rdi).setWidth 16 >>> 8 := by
      rw [hdiEq]; apply BitVec.toNat_inj.mp; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
      rw [Nat.mod_eq_of_lt (by omega : (s.regValue .rdi).toNat < 2 ^ 32),
          Nat.mod_eq_of_lt hdiLt16]
      omega
    have hlt : (u.regValue .rdi).toNat < 2 ^ 8 := by
      rw [hdiEq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (by omega : (s.regValue .rdi).toNat < 2 ^ 32)]
      omega
    have hlo8 : ((s.regValue .rax).setWidth 16).setWidth 8 = ((s.regValue .rdi).setWidth 16).setWidth 8 := by
      simpa [BitVec.setWidth_setWidth_of_le] using st.2.1
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]
          exact ⟨by rw [hax, hdi16]; exact bv16_shr8_ne st.1 hlo8, hlt⟩)
  · -- 0x4067cb: movzx eax, ax
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067cb (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7 (by decide)
    have hax : u.regValue .rax = ((s.regValue .rax).setWidth 16).setWidth 64 := holds.writes
    have hax16 : (u.regValue .rax).setWidth 16 = (s.regValue .rax).setWidth 16 := by
      rw [hax]; apply BitVec.toNat_inj.mp; simp [BitVec.toNat_setWidth]
    have hlt : (u.regValue .rax).toNat < 2 ^ 16 := by
      rw [hax, BitVec.toNat_setWidth]; have := BitVec.isLt ((s.regValue .rax).setWidth 16); omega
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]; exact ⟨by rw [hax16, hdi]; exact st.1, hlt, by rw [hdi]; exact st.2⟩)
  · -- 0x4067ce: shr eax, 8
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067ce (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7 (by decide)
    have haxLt16 : (s.regValue .rax).toNat < 2 ^ 16 := st.2.1
    have haxEq : u.regValue .rax = ((s.regValue .rax).setWidth 32 >>> 8).setWidth 64 := holds.writes
    have hax16 : (u.regValue .rax).setWidth 16 = (s.regValue .rax).setWidth 16 >>> 8 := by
      rw [haxEq]; apply BitVec.toNat_inj.mp; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
      rw [Nat.mod_eq_of_lt (by omega : (s.regValue .rax).toNat < 2 ^ 32),
          Nat.mod_eq_of_lt haxLt16]
      omega
    have hlt : (u.regValue .rax).toNat < 2 ^ 8 := by
      rw [haxEq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (by omega : (s.regValue .rax).toNat < 2 ^ 32)]
      omega
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]; exact ⟨by rw [hax16, hdi]; exact st.1, hlt, by rw [hdi]; exact st.2.2⟩)
  · -- 0x4067d1: cmp ax, di (both < 2^8, unequal -> jne TRUE!)
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067d1 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7
    have haxLt8 : (s.regValue .rax).toNat < 2 ^ 8 := st.2.1
    have hdiLt8 : (s.regValue .rdi).toNat < 2 ^ 8 := st.2.2
    have flg : condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) = true := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = true
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rax).setWidth 16) ((s.regValue .rdi).setWidth 16)).ZF := holds.flags.2.2.2.1
      rw [zf, cmpZf, decide_eq_false st.1]; rfl
    have hne8 : (u.regValue .rax).setWidth 8 ≠ (u.regValue .rdi).setWidth 8 := by
      rw [hax, hdi]; intro eq; apply st.1; apply BitVec.toNat_inj.mp
      have h := congrArg BitVec.toNat eq; simp only [BitVec.toNat_setWidth] at h ⊢
      rw [Nat.mod_eq_of_lt haxLt8, Nat.mod_eq_of_lt hdiLt8] at h
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact h
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0]; exact ⟨hne8, flg⟩)
  · -- 0x4067d4: jne 0x4067da (ALWAYS TAKEN!)
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x4067d4) (f := .jcc8 5 0x04)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest; simp only [st.2, ↓reduceIte] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) dest ((kp .rsp).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [dest, kp .rax, kp .rdi]; exact st.1)
  · -- 0x4067da: movzx eax, al
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067da (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    have hdi : u.regValue .rdi = s.regValue .rdi := kp 7 (by decide)
    have hax : u.regValue .rax = ((s.regValue .rax).setWidth 8).setWidth 64 := holds.writes
    have hax8 : (u.regValue .rax).setWidth 8 = (s.regValue .rax).setWidth 8 := by
      rw [hax]; apply BitVec.toNat_inj.mp; simp [BitVec.toNat_setWidth]
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0, hax8, hdi]; exact ⟨hax, st⟩)
  · -- 0x4067dd: movzx ecx, dil
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067dd (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 1) rfl
    have hax : u.regValue .rax = s.regValue .rax := kp 0 (by decide)
    have hcx : u.regValue .rcx = ((s.regValue .rdi).setWidth 8).setWidth 64 := holds.writes
    have hcx8 : (u.regValue .rcx).setWidth 8 = (s.regValue .rdi).setWidth 8 := by
      rw [hcx]; apply BitVec.toNat_inj.mp; simp [BitVec.toNat_setWidth]
    exact mkMis esNil selU extEq (by rw [hpc]; decide +kernel) rip0 ((kp 4 (by decide)).trans rsp) (by decide)
      (by unfold MemcmpMismatchState; rw [rip0, hax, hcx8]; exact ⟨st.1, hcx, st.2⟩)
  · -- 0x4067e1: sub eax, ecx -> enters memcmpEpilogue with matched = false, (rax).setWidth 32 ≠ 0!
    unfold MemcmpMismatchState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067e1 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 0) rfl
    have haxNz : (u.regValue .rax).setWidth 32 ≠ 0 := by
      have w := holds.writes
      change u.regValue .rax = ((s.regValue .rax).setWidth 32 - (s.regValue .rcx).setWidth 32).setWidth 64 at w
      have hw32 : (u.regValue .rax).setWidth 32 = (s.regValue .rax).setWidth 32 - (s.regValue .rcx).setWidth 32 := by
        rw [w]; apply BitVec.toNat_inj.mp; simp [BitVec.toNat_setWidth]
      have ha32 : (s.regValue .rax).setWidth 32 = ((s.regValue .rax).setWidth 8).setWidth 32 := by
        rw [st.1]; apply BitVec.toNat_inj.mp; simp [BitVec.toNat_setWidth]
      have hc32 : (s.regValue .rcx).setWidth 32 = ((s.regValue .rcx).setWidth 8).setWidth 32 := by
        rw [st.2.1]; apply BitVec.toNat_inj.mp; simp [BitVec.toNat_setWidth]
      rw [hw32, ha32, hc32]
      exact bv32_sub_zext8_ne_zero st.2.2
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.memcmpEpilogue f_mc
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) false (by simpa [MemcmpSaved, extEq] using saved)
      (fun h => by cases h) haxNz (by rw [rip0]; decide)
      (by unfold MemcmpEpilogueState; rw [rip0]; exact (kp 4 (by decide)).trans rsp))⟩

private theorem header_step_memcmpEpilogue {base f_phase f_rec h s i u es f_mc matched}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_mc :: f_phase :: f_rec :: base)
    (saved : MemcmpSaved s matched)
    (allMatch : matched = true → ∀ j < 256, Control.gateByte s (0x4510c0 + j) = some (expectedHeaderByte j))
    (raxRes : if matched then (s.regValue .rax).setWidth 32 = 0 else (s.regValue .rax).setWidth 32 ≠ 0)
    (pc : s.RIP ∈ ([0x4067e3, 0x4067e7, 0x4067e8, 0x4067ea, 0x4067ec, 0x4067ee, 0x4067ef] : List (BitVec 64)))
    (st : MemcmpEpilogueState s matched) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  have mkEp {nxt : BitVec 64} (esNil : es = []) (selU : Control.selected u) (extEq : u.external = s.external)
      (kpc : gateKeepsFrames s.RIP.toNat = true) (ripU : u.RIP = nxt) (hax : u.regValue .rax = s.regValue .rax)
      (hin : nxt ∈ ([0x4067e3, 0x4067e7, 0x4067e8, 0x4067ea, 0x4067ec, 0x4067ee, 0x4067ef] : List (BitVec 64)))
      (stU : MemcmpEpilogueState u matched) :
      es = [] ∧ Control.selected u ∧
      (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
        backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
      HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u :=
    ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩,
      .stay (.memcmpEpilogue f_mc ((keep_stk kpc).trans stk) matched (by simpa [MemcmpSaved, extEq] using saved)
        (fun hm j hj => (gateByte_of_ext extEq _).trans (allMatch hm j hj)) (by rw [hax]; exact raxRes) (ripU ▸ hin) stU)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x4067e3: add rsp, 0x10 (0x447990 -> 0x4479a0)
    unfold MemcmpEpilogueState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067e3 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_reg holds (d := 4) rfl
    have spU : u.regValue .rsp = 0x4479a0 := by
      have w := holds.writes; change u.regValue .rsp = s.regValue .rsp + BitVec.signExtend 64 (0x10 : BitVec 8) at w
      rw [w, st]; decide
    exact mkEp esNil selU extEq (by rw [hpc]; decide +kernel) rip0 (kp 0 (by decide)) (by decide)
      (by unfold MemcmpEpilogueState; rw [rip0]; exact spU)
  · -- 0x4067e7: pop rbx ([0x4479a0], rsp -> 0x4479a8)
    unfold MemcmpEpilogueState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067e7 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := fun r (h4 : r ≠ 4) (hd : r ≠ 3) => kp_reg2 holds (d1 := 3) (d2 := 4) rfl r hd h4
    have spU : u.regValue .rsp = 0x4479a8 := by
      have w := holds.writes.2; change u.regValue .rsp = s.regValue .rsp + 8 at w; rw [w, st]; decide
    have bxU : matched = true → u.regValue .rbx = 0x44e040 := fun hm => by
      have w := holds.writes.1; change u.regValue .rbx = memLoad s.external (s.regValue .rsp) 64 at w
      rw [w, st]; exact (saved.2 hm).1
    exact mkEp esNil selU extEq (by rw [hpc]; decide +kernel) rip0 (kp 0 (by decide) (by decide)) (by decide)
      (by unfold MemcmpEpilogueState; rw [rip0]; exact ⟨spU, bxU⟩)
  · -- 0x4067e8: pop r12 ([0x4479a8], rsp -> 0x4479b0)
    unfold MemcmpEpilogueState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067e8 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := fun r (h4 : r ≠ 4) (hd : r ≠ 12) => kp_reg2 holds (d1 := 12) (d2 := 4) rfl r hd h4
    have spU : u.regValue .rsp = 0x4479b0 := by
      have w := holds.writes.2; change u.regValue .rsp = s.regValue .rsp + 8 at w; rw [w, st.1]; decide
    exact mkEp esNil selU extEq (by rw [hpc]; decide +kernel) rip0 (kp 0 (by decide) (by decide)) (by decide)
      (by unfold MemcmpEpilogueState; rw [rip0]; exact ⟨spU, fun hm => (kp 3 (by decide) (by decide)).trans (st.2 hm)⟩)
  · -- 0x4067ea: pop r14 ([0x4479b0], rsp -> 0x4479b8)
    unfold MemcmpEpilogueState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067ea (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := fun r (h4 : r ≠ 4) (hd : r ≠ 14) => kp_reg2 holds (d1 := 14) (d2 := 4) rfl r hd h4
    have spU : u.regValue .rsp = 0x4479b8 := by
      have w := holds.writes.2; change u.regValue .rsp = s.regValue .rsp + 8 at w; rw [w, st.1]; decide
    have r14U : matched = true → u.regValue .r14 = 0x4510c0 := fun hm => by
      have w := holds.writes.1; change u.regValue .r14 = memLoad s.external (s.regValue .rsp) 64 at w
      rw [w, st.1]; exact (saved.2 hm).2.1
    exact mkEp esNil selU extEq (by rw [hpc]; decide +kernel) rip0 (kp 0 (by decide) (by decide)) (by decide)
      (by unfold MemcmpEpilogueState; rw [rip0]; exact ⟨spU, fun hm => ⟨(kp 3 (by decide) (by decide)).trans (st.2 hm), r14U hm⟩⟩)
  · -- 0x4067ec: pop r15 ([0x4479b8], rsp -> 0x4479c0)
    unfold MemcmpEpilogueState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067ec (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := fun r (h4 : r ≠ 4) (hd : r ≠ 15) => kp_reg2 holds (d1 := 15) (d2 := 4) rfl r hd h4
    have spU : u.regValue .rsp = 0x4479c0 := by
      have w := holds.writes.2; change u.regValue .rsp = s.regValue .rsp + 8 at w; rw [w, st.1]; decide
    have r15U : matched = true → u.regValue .r15 = 0x100000 := fun hm => by
      have w := holds.writes.1; change u.regValue .r15 = memLoad s.external (s.regValue .rsp) 64 at w
      rw [w, st.1]; exact (saved.2 hm).2.2
    exact mkEp esNil selU extEq (by rw [hpc]; decide +kernel) rip0 (kp 0 (by decide) (by decide)) (by decide)
      (by unfold MemcmpEpilogueState; rw [rip0]; exact ⟨spU, fun hm =>
          ⟨(kp 3 (by decide) (by decide)).trans (st.2 hm).1, (kp 14 (by decide) (by decide)).trans (st.2 hm).2, r15U hm⟩⟩)
  · -- 0x4067ee: pop rbp ([0x4479c0], rsp -> 0x4479c8)
    unfold MemcmpEpilogueState at st; rw [hpc] at st
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsA.row4067ee (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := fun r (h4 : r ≠ 4) (hd : r ≠ 5) => kp_reg2 holds (d1 := 5) (d2 := 4) rfl r hd h4
    have spU : u.regValue .rsp = 0x4479c8 := by
      have w := holds.writes.2; change u.regValue .rsp = s.regValue .rsp + 8 at w; rw [w, st.1]; decide
    exact mkEp esNil selU extEq (by rw [hpc]; decide +kernel) rip0 (kp 0 (by decide) (by decide)) (by decide)
      (by unfold MemcmpEpilogueState; rw [rip0]; exact ⟨spU, fun hm =>
          ⟨(kp 3 (by decide) (by decide)).trans (st.2 hm).1, (kp 14 (by decide) (by decide)).trans (st.2 hm).2.1,
           (kp 15 (by decide) (by decide)).trans (st.2 hm).2.2⟩⟩)
  · -- 0x4067ef: ret -> 0x4031c3 (postMemcmp!)
    unfold MemcmpEpilogueState at st; rw [hpc] at st
    obtain ⟨esNil, selU, ripU, rspU, extEq, kp, stkU⟩ := weights_ret_regs (by decide) m active hpc step
    have ripVal : u.RIP = 0x4031c3 := by rw [ripU, st.1]; exact saved.1
    have spVal : u.regValue .rsp = 0x4479d0 := by rw [rspU, st.1]; decide
    have hax : u.regValue .rax = s.regValue .rax := kp 0 (by decide)
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.postMemcmp
      (by rw [stkU, stk]; rfl) matched (fun hm j hj => (gateByte_of_ext extEq _).trans (allMatch hm j hj))
      (fun hm => ⟨(kp 3 (by decide)).trans (st.2 hm).1, (kp 14 (by decide)).trans (st.2 hm).2.1,
        (kp 15 (by decide)).trans (st.2 hm).2.2, spVal⟩)
      (.inl ripVal) (fun _ => by rw [hax]; exact raxRes)
      (fun h => by rw [ripVal] at h; cases h))⟩

private theorem header_step_postMemcmp {base f_phase f_rec h s i u es matched}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (stk : callStack h = f_phase :: f_rec :: base)
    (allMatch : matched = true → ∀ j < 256, Control.gateByte s (0x4510c0 + j) = some (expectedHeaderByte j))
    (regs : matched = true →
      s.regValue .rbx = 0x44e040 ∧ s.regValue .r14 = 0x4510c0 ∧
      s.regValue .r15 = 0x100000 ∧ s.regValue .rsp = 0x4479d0)
    (pc : s.RIP = 0x4031c3 ∨ s.RIP = 0x4031c5)
    (raxRes : s.RIP = 0x4031c3 → if matched then (s.regValue .rax).setWidth 32 = 0 else (s.regValue .rax).setWidth 32 ≠ 0)
    (zfRes : s.RIP = 0x4031c5 → condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = !matched) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  rcases pc with hpc | hpc
  · -- 0x4031c3: test eax, eax
    obtain ⟨esNil, selU, extEq, rip0, holds⟩ := noMem_row_step WeightsRowsB.row4031c3 (fun _ => rfl) (fun _ => rfl) m active hpc step
    have kp := kp_nil holds rfl
    have flg : condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) = !matched := by
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = !matched
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (((s.regValue .rax).setWidth 32 &&& (s.regValue .rax).setWidth 32) == 0) := holds.flags.2.2.2.1
      have hr := raxRes hpc
      rw [zf]; cases matched <;> simp at hr ⊢ <;> exact hr
    have ripU : u.RIP = 0x4031c5 := holds.rip
    exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .stay (.postMemcmp
      ((keep_stk (by rw [hpc]; decide +kernel)).trans stk) matched
      (fun hm j hj => (gateByte_of_ext extEq _).trans (allMatch hm j hj))
      (fun hm => ⟨(kp 3).trans (regs hm).1, (kp 14).trans (regs hm).2.1,
        (kp 15).trans (regs hm).2.2.1, (kp 4).trans (regs hm).2.2.2⟩)
      (.inr ripU) (fun h => by rw [ripU] at h; cases h) (fun _ => flg))⟩
  · -- 0x4031c5: jne 0x4057dd -> exits to 0x4031cb (matched) or 0x4057dd (mismatched)!
    obtain ⟨esNil, selU, regsEq, extEq, dest⟩ := weights_jcc_exact (pc := 0x4031c5) (f := .jcc32 5 0x00002612)
      (by simp [weightsJumps]) m active hpc step
    dsimp only at dest; rw [zfRes hpc] at dest
    have kp : ∀ r : X86.Syntax.Reg, u.regValue r = s.regValue r := fun r => by simp [X86.State.regValue, regsEq]
    have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_phase :: f_rec :: base :=
      (keep_stk (by rw [hpc]; decide +kernel)).trans stk
    cases matched
    · simp only [Bool.not_false, ↓reduceIte] at dest
      exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .mismatched stkU dest⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at dest
      have hreg := regs rfl
      exact ⟨esNil, selU, ⟨[], by simp, extEq.trans (nil_stores_ext s)⟩, .matched stkU dest
        ((kp .rbx).trans hreg.1) ((kp .r14).trans hreg.2.1) ((kp .r15).trans hreg.2.2.1)
        ((kp .rsp).trans hreg.2.2.2) (fun j hj => (gateByte_of_ext extEq _).trans (allMatch rfl j hj))⟩

/-! ### Top-level single-step theorem for `HeaderState` -/

/-- One `.run` step from `HeaderState` emits no events, only writes within `[0x447978, 0x447cb0)`,
and either remains in `HeaderState`, exits to `0x4031cb` with a proved 256-byte header match,
or exits to `0x4057dd` on mismatch. -/
theorem HeaderState.step {base f_phase f_rec h s i u es}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (hs : HeaderState base f_phase f_rec h s) :
    es = [] ∧ Control.selected u ∧
    (∃ xs, HeaderWriteBound xs ∧ u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs}) ∧
    HeaderStepOutcome base f_phase f_rec (h ++ [⟨s, .run i, u, es⟩]) u := by
  cases hs with
  | setup stk rsp rbx r14 r15 rcx pc hdi hdx hsi hr12 =>
    exact header_step_setup m active step stk rsp rbx r14 r15 rcx pc hdi hdx hsi hr12
  | memsetPre f_ms stk rsp retSlot rbx r12 r14 r15 rdi pc st =>
    exact header_step_memsetPre m active step stk rsp retSlot rbx r12 r14 r15 rdi pc st
  | memsetAlign f_ms stk rsp retSlot rbx r12 r14 r15 k hk pc rdi rcx rax rsi r8 rdx zeros =>
    exact header_step_memsetAlign m active step stk rsp retSlot rbx r12 r14 r15 hk pc rdi rcx rax rsi r8 rdx zeros
  | memsetWords f_ms stk rsp retSlot rbx r12 r14 r15 pc k hk hk0 rdi rcx rsi rax r8 rdx zeros =>
    exact header_step_memsetWords m active step stk rsp retSlot rbx r12 r14 r15 pc hk hk0 rdi rcx rsi rax r8 rdx zeros
  | memsetPost f_ms stk rsp retSlot rbx r12 r14 r15 pc hr8 hrcx zeros =>
    exact header_step_memsetPost m active step stk rsp retSlot rbx r12 r14 r15 pc hr8 hrcx zeros
  | fillHeader stk rsp rbx r12 r14 r15 pc st =>
    exact header_step_fillHeader m active step stk rsp rbx r12 r14 r15 pc st
  | memcmpPre f_mc stk hdr pc st =>
    exact header_step_memcmpPre m active step stk hdr pc st
  | memcmpLoop f_mc stk hdr saved rsp rbp rsi rdx rcx r8 k hk matched pc st =>
    exact header_step_memcmpLoop m active step stk hdr saved rsp rbp rsi rdx rcx r8 hk matched pc st
  | memcmpTail f_mc stk saved allMatch rsp rbp pc hrcx hrcx0 hrax0 =>
    exact header_step_memcmpTail m active step stk saved allMatch rsp rbp pc hrcx hrcx0 hrax0
  | cmpBytes f_cb f_mc stk saved allMatch rsp retSlot rbp pc st =>
    exact header_step_cmpBytes m active step stk saved allMatch rsp retSlot rbp pc st
  | memcmpMismatch f_mc stk saved rsp pc st =>
    exact header_step_memcmpMismatch m active step stk saved rsp pc st
  | memcmpEpilogue f_mc stk matched saved allMatch raxRes pc st =>
    exact header_step_memcmpEpilogue m active step stk saved allMatch raxRes pc st
  | postMemcmp stk matched allMatch regs pc raxRes zfRes =>
    exact header_step_postMemcmp m active step stk allMatch regs pc raxRes zfRes

/-- Convert the 256-byte `gateByte` match at `0x4510c0` into `plain.extract 0 Llama2c.hdrLen = octets Llama2c.header`. -/
theorem plain_header_match_of_gateBytes {h s plain}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (plainAt : bytesAt s 0x4510c0 plain) (plainLen : plain.size = chunkSize 0)
    (hdrMatch : ∀ j < 256, Control.gateByte s (0x4510c0 + j) = some (expectedHeaderByte j)) :
    plain.extract 0 Llama2c.hdrLen = octets Llama2c.header := by
  have hdrAt : bytesAt s 0x4510c0 (octets Llama2c.header) := by
    rw [← expectedHeaderByte_eq_llama2c]
    obtain ⟨ref, _, sid⟩ := m.user active
    obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
    apply bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
    intro idx
    have hlt : idx.val < 256 := by
      have hs := idx.isLt
      simp only [octets, List.size_toArray, List.length_map, List.length_range] at hs
      exact hs
    rw [hdrMatch idx.val hlt]
    congr 1
    change expectedHeaderByte idx.val = (((List.range 256).map expectedHeaderByte).toArray)[idx.val]'(by simpa using hlt)
    rw [List.getElem_toArray, List.getElem_map, List.getElem_range]
  have hsub : memory s pid1 0x4510c0 256 = some (plain.extract 0 256) := by
    have hp := bytesAt_prefix plainAt (n := 256) (by rw [plainLen]; decide)
    unfold bytesAt at hp
    have hsz : (plain.extract 0 256).size = 256 := by
      simp [ByteArray.size_extract, plainLen]; decide
    rwa [hsz] at hp
  have hhdrSize : (octets Llama2c.header).size = 256 := by
    rw [← expectedHeaderByte_eq_llama2c]
    simp [octets, ByteArray.size]
  have hhdrMem : memory s pid1 0x4510c0 256 = some (octets Llama2c.header) := by
    unfold bytesAt at hdrAt; rwa [hhdrSize] at hdrAt
  exact Option.some.inj (hsub.symm.trans hhdrMem)

end ProvableZdr.Gate.Proof.Receive
