import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr
import ProvableZdr.Gate.Proof.Sub.Port.JumpExact
import ProvableZdr.Gate.Census.Rows.F4066d0
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Contracts.Wire.AttestTextCopy
import ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory

/-! # Forward byte-exact execution of the ATTEST CBOR encoder `0x402d7e → 0x402eb8` (AT4, M2 part 3)

Proves `exec_encoder_payload`: from `0x402d7e` (`Solo pid1`, `rsp = 0x4479d0`, `rbx = 0x44e040`,
`nonce` at `0x4510c0..+32`, `pk` at `0x447ac8..+65`), forward execution up to the first run of
`0x402eb8` produces at `0x402eb8`:
- `Solo pid1`, `rsp = 0x4479d0`, `rbx = 0x44e040`,
- `memLoad external 0x447a60 64 = 143`,
- `0x447bb0..+33 = attestPrefix`,
- `0x447bd1..+32 = nonce`,
- `0x447bf1..+13 = attestKeyHeader`,
- `0x447bfe..+65 = pk`.
-/

namespace ProvableZdr.Gate.Proof.AttestEnc
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserPrelude LinuxUser.Loader CryptoBridge CallSetup
open Census Receive Contracts.Wire X86 X86Proofs X86.UserProcess X86.Helpers X86Proofs.Lift

/-! ## Shared `FastEffectSite` and store-list helpers -/

theorem fast_step_mem (row : FastEffectSite) {h s i u es}
    (m : Control.MachineControl h s) (active : Control.selected s) (atPC : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ (row.effect (attemptState s i.bits)).Holds s u ∧
      (∀ x, (∀ w ∈ (row.effect (attemptState s i.bits)).writes.flatMap writeBytes, w.1 ≠ x) →
        Control.gateByte u x = Control.gateByte s x) ∧
      u.external = {s.external with
        backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
          ((row.effect (attemptState s i.bits)).writes.flatMap writeBytes)} := by
  obtain ⟨ref, existsRef, _⟩ := m.user active
  have region := row.range
  rw [← atPC] at region
  have gate := m.gateAt active region.1 region.2.1
  have text := m.fetch active row.text
  have ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP row.bytes) s from atPC ▸ text)
    (refusalFree_ne_nil row.free) row.short
  obtain ⟨v, one, _, holds, mem⟩ := engineStep_of_stepExact s pid1 ref i existsRef (gate.ready region.2.2 i)
    (row.model _ _) (row.exactModel _ _) text (row.guard m active atPC i)
    (refusal_of_codeAt s row.bytes row.free encoded low)
  cases (Step.Result.next.inj (one.symm.trans run)).1
  have ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        ((row.effect (attemptState s i.bits)).writes.flatMap writeBytes)} :=
    mem.trans (applyWrites_byteStores _ _)
  exact ⟨by unfold KernelTables; rw [ext], holds,
    fun x hx => gateByte_of_store_list m active ext hx, ext⟩

theorem fast_step_quiet (row : FastEffectSite) {h s i u es}
    (m : Control.MachineControl h s) (active : Control.selected s) (atPC : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es)
    (noWrite : (row.effect (attemptState s i.bits)).writes.flatMap writeBytes = []) :
    KernelTables s u ∧ (row.effect (attemptState s i.bits)).Holds s u ∧
      (∀ x, Control.gateByte u x = Control.gateByte s x) := by
  obtain ⟨tbl, holds, frame, _⟩ := fast_step_mem row m active atPC run
  exact ⟨tbl, holds, fun x => frame x (by rw [noWrite]; intro w hw; cases hw)⟩

private theorem byte_after_suffix' (sp : AddressSpace) (sep : CryptoBridge.SeparateBacking sp)
    (xs : List (Nat × UInt8)) (back : BackingStore) (addr : Nat)
    (apart : ∀ x ∈ xs, x.1 ≠ addr) :
    LinuxUserProofs.Memory.byte sp (Cleanup.applyByteStores sp back xs) addr =
      LinuxUserProofs.Memory.byte sp back addr := by
  induction xs generalizing back with
  | nil => rfl
  | cons x xs ih =>
    change LinuxUserProofs.Memory.byte sp (Cleanup.applyByteStores sp
      (LinuxUserProofs.Memory.writeByte sp back x.1 x.2) xs) addr = _
    rw [ih _ (fun y mem => apart y (List.mem_cons_of_mem _ mem))]
    exact LinuxUserProofs.Memory.byte_writeByte_of_location_ne sp back x.1 x.2 addr
      (fun _ w r => apart x List.mem_cons_self (sep _ _ _ w r))

theorem gateByte_of_store_hit {h s u addr value earlier suffix} {xs : List (Nat × UInt8)}
    (machine : Control.MachineControl h s) (active : Control.selected s)
    (store : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    (writes : xs = earlier ++ (addr, value) :: suffix)
    (apart : ∀ x ∈ suffix, x.1 ≠ addr)
    (lo : 0x408000 ≤ addr) (hi : addr < 0x408000 + 0x14c728) :
    Control.gateByte u addr = some value := by
  obtain ⟨ref, _, sid⟩ := machine.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  let bss : LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have off : addr - 0x408000 < bss.memsz := by change _ < 0x14c728; omega
  obtain ⟨sp, m, p, vm, mapped, back, perms, _, _⟩ := machine.images.segment member off
  have eq : bss.vaddr + (addr - 0x408000) = addr := by change 0x408000 + _ = _; omega
  rw [eq] at mapped
  have chosen : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, active.1, task, sid, vm]
  have located := LinuxUserProofs.Memory.location_of_mapping sp addr m p mapped back
  have inside : addr % BackingStore.pageSize < BackingStore.pageSize := Nat.mod_lt _ (by decide)
  have user : AddressSpace.isUserAddress addr = true := by
    change decide (addr < 2 ^ 47 - 4096) = true
    exact decide_eq_true (by omega)
  rw [chosen, writes] at store
  let prior := Cleanup.applyByteStores sp s.external.backing earlier
  have read := byte_after_suffix' sp (machine.separateBacking _ vm) suffix
    (LinuxUserProofs.Memory.writeByte sp prior addr value) addr apart
  simp only [LinuxUserProofs.Memory.byte, LinuxUserProofs.Memory.writeByte, located,
    LinuxUserProofs.Memory.read_write _ _ _ _ _ _ inside inside] at read
  unfold Control.gateByte
  rw [store]
  let k := s.external
  change ((k.task? pid1).bind fun t => (k.space? t.space).bind fun sp' =>
    if AddressSpace.isUserAddress addr then sp'.readByte?
      (Cleanup.applyByteStores sp k.backing (earlier ++ (addr, value) :: suffix)) .read addr else none) = some value
  change k.task? pid1 = some ref.task at task
  change k.space? _ = some sp at vm
  simp only [task, Option.bind_some, sid, vm, user, ite_true]
  simp [AddressSpace.readByte?, AddressSpace.resolve, mapped, back, perms, bss,
    LoadSegment.permissions, AddressSpace.Permissions.allows, PF_R, PF_W, PF_X,
    Cleanup.applyByteStores, List.foldl_append, prior, LinuxUserProofs.Memory.writeByte, located] at read ⊢
  exact read

private def lastWriteByte (a : Nat) : List (Nat × UInt8) → Option UInt8
  | [] => none
  | (k, v) :: rest =>
    match lastWriteByte a rest with
    | some b => some b
    | none => if k = a then some v else none

private theorem lastWriteByte_none_apart (a : Nat) (xs : List (Nat × UInt8))
    (h : lastWriteByte a xs = none) : ∀ x ∈ xs, x.1 ≠ a := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [lastWriteByte] at h
    cases hr : lastWriteByte a rest with
    | some b => simp [hr] at h
    | none =>
      simp only [hr] at h
      by_cases eq : k = a
      · simp [eq] at h
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | mem
        · exact eq
        · exact ih hr x mem

private theorem lastWriteByte_split (a : Nat) (xs : List (Nat × UInt8)) {b : UInt8}
    (h : lastWriteByte a xs = some b) :
    ∃ pre suf, xs = pre ++ (a, b) :: suf ∧ ∀ x ∈ suf, x.1 ≠ a := by
  induction xs with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [lastWriteByte] at h
    cases hr : lastWriteByte a rest with
    | some b' =>
      simp only [hr, Option.some.injEq] at h
      subst h
      obtain ⟨pre, suf, eq, ap⟩ := ih hr
      exact ⟨(k, v) :: pre, suf, by simp [eq], ap⟩
    | none =>
      simp only [hr] at h
      by_cases eq : k = a
      · simp only [eq, ↓reduceIte, Option.some.injEq] at h
        subst k; subst h
        exact ⟨[], rest, rfl, lastWriteByte_none_apart a rest hr⟩
      · simp [eq] at h

private theorem gateByte_of_lastWriteByte {h s u} {xs : List (Nat × UInt8)}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (store : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    {a : Nat} {b : UInt8} (hit : lastWriteByte a xs = some b)
    (lo : 0x408000 ≤ a) (hi : a < 0x408000 + 0x14c728) :
    Control.gateByte u a = some b := by
  obtain ⟨pre, suf, eq, ap⟩ := lastWriteByte_split a xs hit
  exact gateByte_of_store_hit m active store eq ap lo hi

private theorem writeBytes_in {w : Nat} {addr : BitVec 64} {v : BitVec w} {n : Nat}
    (eq : addr.toNat = n) (room : n + w / 8 ≤ 2 ^ 64)
    (x : Nat × UInt8) (hx : x ∈ writeBytes ⟨(Operand.mem addr : Operand w), v⟩) :
    n ≤ x.1 ∧ x.1 < n + w / 8 := by
  simp only [writeBytes, List.mem_map, List.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  have hadd : (addr + BitVec.ofNat 64 k).toNat = n + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, eq, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega⟩

private theorem fin5_cases {motive : Fin 5 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3) (h4 : motive 4)
    (k : Fin 5) : motive k :=
  match k with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4

private theorem fin6_cases {motive : Fin 6 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3) (h4 : motive 4) (h5 : motive 5)
    (k : Fin 6) : motive k :=
  match k with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5

private theorem fin12_cases {motive : Fin 12 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3) (h4 : motive 4) (h5 : motive 5)
    (h6 : motive 6) (h7 : motive 7) (h8 : motive 8) (h9 : motive 9) (h10 : motive 10) (h11 : motive 11)
    (k : Fin 12) : motive k :=
  match k with
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5
  | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7 | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9 | ⟨10, _⟩ => h10 | ⟨11, _⟩ => h11

private theorem fin14_cases {motive : Fin 14 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3) (h4 : motive 4) (h5 : motive 5)
    (h6 : motive 6) (h7 : motive 7) (h8 : motive 8) (h9 : motive 9) (h10 : motive 10) (h11 : motive 11)
    (h12 : motive 12) (h13 : motive 13) (k : Fin 14) : motive k :=
  match k with
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5
  | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7 | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9 | ⟨10, _⟩ => h10 | ⟨11, _⟩ => h11
  | ⟨12, _⟩ => h12 | ⟨13, _⟩ => h13

/-! ## Step 1: `0x402d7e → 0x402d96` (`memset(0x447bb0, 0, 0xa0)`) with byte-level frame -/

private inductive AttestMemsetRep where
  | align | words | tail

private def AttestMemsetRep.pc : AttestMemsetRep → BitVec 64
  | .align => 0x406704 | .words => 0x406709 | .tail => 0x40670f
private def AttestMemsetRep.width : AttestMemsetRep → Nat
  | .words => 8 | _ => 1
private def AttestMemsetRep.code : AttestMemsetRep → List UInt8
  | .words => [0xf3, 0x48, 0xab] | _ => [0xf3, 0xaa]

local macro "a_stos_site " offset:num "," count:num "," block:num "," idx:num "," body:ident "," s:ident "," pc:ident "," i:ident "," gate:ident : tactic =>
  `(tactic|
    (have loc : Control.locate (Img.place_f_4066d0.pc Img.Fn.f_4066d0.code $idx) = some
        ⟨⟨Img.Fn.f_4066d0.fn, Img.place_f_4066d0⟩, $block, $idx, $body Img.place_f_4066d0⟩ := by kernel_rfl
     refine ⟨?_, ?_, ?_⟩
     · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
         (by simp [Img.sections]) $offset $count <;> decide +kernel
     · have ip : ($s).RIP = Img.place_f_4066d0.pc Img.Fn.f_4066d0.code $idx := $pc
       exact ((($gate).pre (ip.symm ▸ loc) $i).2.2.1 ip).1
     · unfold pid1Stores
       have ip : ($s).RIP = Img.place_f_4066d0.pc Img.Fn.f_4066d0.code $idx := $pc
       rw [ip, loc]; rfl))

private theorem a_stos_site_facts (p : AttestMemsetRep) {s : KernelState} (i : StepInputs)
    (gate : Control.GateInstruction s) (pc : s.RIP = p.pc) :
    (∀ x ∈ codeRange p.pc p.code, x ∈ Img.code) ∧
    ForAllInputs (RepStosStepPre p.pc p.width) (attemptState s i.bits) ∧
    pid1Stores s i = ((repStosStepEffect (8 * p.width) p.pc p.code.length (attemptState s i.bits)).writes).flatMap writeBytes := by
  cases p with
  | align => a_stos_site 0x6704, 2, 1, 14, Img.Fn.f_4066d0.b1, s, pc, i, gate
  | words => a_stos_site 0x6709, 3, 3, 16, Img.Fn.f_4066d0.b3, s, pc, i, gate
  | tail => a_stos_site 0x670f, 2, 5, 18, Img.Fn.f_4066d0.b5, s, pc, i, gate

private theorem attest_memset_stos_step {h s u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (p : AttestMemsetRep) (pc : s.RIP = p.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧
    (repStosStepEffect (8 * p.width) p.pc p.code.length (attemptState s i.bits)).Holds (clearRep s) (clearRep u) ∧
    u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} ∧
    pid1Stores s i = ((repStosStepEffect (8 * p.width) p.pc p.code.length (attemptState s i.bits)).writes).flatMap writeBytes := by
  have gate := m.gateAt active (by rw [pc]; cases p <;> decide) (by rw [pc]; cases p <;> decide)
  obtain ⟨task, exec, _⟩ := m.user active
  obtain ⟨text, guard, stores⟩ := a_stos_site_facts p i gate pc
  have fetch := m.fetch active text
  have free : refusalFree p.code = true := by cases p <;> decide
  obtain ⟨placed, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP p.code) s by rw [pc]; exact fetch)
    (refusalFree_ne_nil free) (by cases p <;> decide)
  have allow := refusal_of_codeAt s p.code free placed low
  have effect : StepEffectRepAt i.tsc i.pageFaultPresent (ForAllInputs (RepStosStepPre p.pc p.width))
      (codeRange p.pc p.code) (repStosStepEffect (8 * p.width) p.pc p.code.length) repStepFlag := by
    cases p <;> first
      | exact StepEffectRepAt.of_stringModel (fun hs => StepEffectRep.repStosStep
          (rep_stosb_zero_effect_step_data _) (rep_stosb_iter_effect_step_data hs _) fun _ h => h.rcx) _ _
      | exact StepEffectRepAt.of_stringModel (fun hs => StepEffectRep.repStosStep
          (rep_stosq_zero_effect_step_data _ 0x48 (by decide))
          (rep_stosq_iter_effect_step_data hs _ 0x48 (by decide)) fun _ h => h.rcx) _ _
  have exactStep : StepExactRepAt i.tsc i.pageFaultPresent (ForAllInputs (RepStosStepPre p.pc p.width))
      (codeRange p.pc p.code) (repStosStepEffect (8 * p.width) p.pc p.code.length) := by
    cases p <;> first
      | exact StepExactRepAt.of_stringModel (fun hs => StepExactRep.repStosStep
          (rep_stosb_zero_effect_exact_data _) (rep_stosb_iter_effect_exact_data hs _) fun _ h => h.rcx) _ _
      | exact StepExactRepAt.of_stringModel (fun hs => StepExactRep.repStosStep
          (rep_stosq_zero_effect_exact_data _ 0x48 (by decide))
          (rep_stosq_iter_effect_exact_data hs _ 0x48 (by decide)) fun _ h => h.rcx) _ _
  obtain ⟨v, step, _, _, holds, back⟩ := engineStep_of_stepEffectRep s pid1 task i exec (gate.mid i)
    effect exactStep fetch guard allow
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans step)
  have extEq := back.trans ((applyWrites_byteStores ..).trans (by rw [← stores]))
  exact ⟨rfl, ⟨by rw [extEq]; exact active.1, by simp only [KernelData.task?, extEq]; exact active.2⟩,
    holds, extEq, stores⟩

private inductive MemsetPos where
  | d6d0 | d6d3 | d6d6 | d6da | d6e4 | d6e8 | d6ea | d6ec | d6ef | d6f2 | d6f6 | d6f9 | d6fc | d700
  | d704 | d706 | loop (k : Fin 20) | d70c | d70f | d711 | d714

private def MemsetPos.pc : MemsetPos → BitVec 64
  | .d6d0 => 0x4066d0 | .d6d3 => 0x4066d3 | .d6d6 => 0x4066d6 | .d6da => 0x4066da
  | .d6e4 => 0x4066e4 | .d6e8 => 0x4066e8 | .d6ea => 0x4066ea | .d6ec => 0x4066ec
  | .d6ef => 0x4066ef | .d6f2 => 0x4066f2 | .d6f6 => 0x4066f6 | .d6f9 => 0x4066f9
  | .d6fc => 0x4066fc | .d700 => 0x406700 | .d704 => 0x406704 | .d706 => 0x406706
  | .loop _ => 0x406709 | .d70c => 0x40670c | .d70f => 0x40670f | .d711 => 0x406711
  | .d714 => 0x406714

private theorem memset_loop_facts (k : Fin 20) :
    (BitVec.ofNat 64 (0x447bb0 + 8 * k.val)).toNat = 0x447bb0 + 8 * k.val ∧
    (BitVec.ofNat 64 (20 - k.val) ≠ 0) ∧
    (BitVec.ofNat 64 (20 - k.val) - 1 = 0 ↔ k.val = 19) ∧
    (BitVec.ofNat 64 (0x447bb0 + 8 * k.val) + 8 = BitVec.ofNat 64 (0x447bb0 + 8 * (k.val + 1))) ∧
    (BitVec.ofNat 64 (20 - k.val) - 1 = BitVec.ofNat 64 (20 - (k.val + 1))) := by
  have hk := k.isLt
  refine ⟨by simp [BitVec.toNat_ofNat]; omega, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  · constructor
    · intro h
      have h1 : (BitVec.ofNat 64 (20 - k.val) - 1).toNat = 0 := by rw [h]; rfl
      rw [BitVec.toNat_sub] at h1
      simp only [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl] at h1
      omega
    · intro h; rw [h]; decide
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp [BitVec.toNat_ofNat]; omega

private theorem exec_memset_body {a steps t h w}
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x4066d0) (hsp : a.regValue .rsp = 0x4479c8)
    (hdi : a.regValue .rdi = 0x447bb0) (hdx : a.regValue .rdx = 0xa0)
    (hsi : a.regValue .rsi = 0) (hr14 : a.regValue .r14 = 0x447bb0)
    (tOut : t.RIP.toNat < 0x4066d0 ∨ 0x406714 < t.RIP.toNat) :
    ∃ front ret tail c, steps = front ++ ret :: tail ∧
      Invariant installed (h ++ front) ret.before c ∧
      (∃ i, ret.decision = .run i) ∧ ret.before.RIP = 0x406714 ∧
      DispatcherPath ret.after tail t ∧ Solo pid1 ret.before ∧
      ret.before.regValue .rsp = 0x4479c8 ∧ ret.before.regValue .rbx = a.regValue .rbx ∧
      ret.before.regValue .r14 = 0x447bb0 ∧
      (∀ x, (x < 0x447bb0 ∨ 0x447c50 ≤ x) → Control.gateByte ret.before x = Control.gateByte a x) := by
  let Base (s : KernelState) : Prop :=
    s.regValue .rsp = 0x4479c8 ∧ s.regValue .rbx = a.regValue .rbx ∧ s.regValue .r14 = 0x447bb0 ∧
    ∀ x, (x < 0x447bb0 ∨ 0x447c50 ≤ x) → Control.gateByte s x = Control.gateByte a x
  let Extra : MemsetPos → KernelState → Prop
    | .d6d0 => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .rdx = 0xa0 ∧ s.regValue .rsi = 0
    | .d6d3 => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rsi = 0
    | .d6d6 => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rsi = 0 ∧ s.regValue .rdx = 0x447bb0
    | .d6da => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rdx = 0x447bb0 ∧ s.regValue .rcx = 0
    | .d6e4 => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rdx = 0x447bb0 ∧ s.regValue .rcx = 0
    | .d6e8 => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rdx = 0x447bb0
    | .d6ea => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rcx = 0x447bb0
    | .d6ec => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rcx = 0xffbb8450
    | .d6ef => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rcx = 0
    | .d6f2 => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rcx = 0 ∧
        (StatusFlags.ofRFLAGS s.RFLAGS).CF = false
    | .d6f6 => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rcx = 0
    | .d6f9 => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rcx = 0
    | .d6fc => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rcx = 0 ∧ s.regValue .rsi = 0xa0
    | .d700 => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0xa0 ∧ s.regValue .rcx = 0 ∧ s.regValue .rsi = 20
    | .d704 => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0 ∧ s.regValue .rcx = 0 ∧ s.regValue .rsi = 20
    | .d706 => fun s => s.regValue .rdi = 0x447bb0 ∧ s.regValue .r8 = 0 ∧ s.regValue .rsi = 20
    | .loop k => fun s => s.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + 8 * k.val) ∧
        s.regValue .rcx = BitVec.ofNat 64 (20 - k.val) ∧ s.regValue .r8 = 0
    | .d70c => fun s => s.regValue .r8 = 0
    | .d70f => fun s => s.regValue .rcx = 0
    | .d711 => fun _ => True
    | .d714 => fun _ => True
  let Inv (s : KernelState) : Prop := ∃ p : MemsetPos, s.RIP = p.pc ∧ Base s ∧ Extra p s
  have base_view {x y} (v : SameProcessView x y) (hb : Base x) : Base y :=
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    ⟨(rg .rsp).trans hb.1, (rg .rbx).trans hb.2.1, (rg .r14).trans hb.2.2.1,
     fun z hz => (gateByte_of_view v z).trans (hb.2.2.2 z hz)⟩
  have base_quiet {x y : KernelState} {cs : List Component} (ag : AgreesExcept cs x y)
      (same : ∀ z, Control.gateByte y z = Control.gateByte x z)
      (h4 : Component.reg 4 ∉ cs) (h3 : Component.reg 3 ∉ cs) (h14 : Component.reg 14 ∉ cs) (hb : Base x) : Base y :=
    ⟨(show y.regValue .rsp = x.regValue .rsp from ag.agree _ h4 rfl).trans hb.1,
     (show y.regValue .rbx = x.regValue .rbx from ag.agree _ h3 rfl).trans hb.2.1,
     (show y.regValue .r14 = x.regValue .r14 from ag.agree _ h14 rfl).trans hb.2.2.1,
     fun z hz => (same z).trans (hb.2.2.2 z hz)⟩
  have hIdle : ∀ {x y}, SameProcessView x y → Inv x → Inv y := by
    intro x y v ⟨p, pc, hb, ex⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    have fl : y.RFLAGS = x.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
    refine ⟨p, rp.trans pc, base_view v hb, ?_⟩
    cases p <;> simp only [Extra] at ex ⊢ <;>
      first
      | trivial
      | exact (rg _).trans ex
      | exact ⟨(rg _).trans ex.1, (rg _).trans ex.2.1, (rg _).trans ex.2.2⟩
      | exact ⟨(rg _).trans ex.1, (rg _).trans ex.2.1, (rg _).trans ex.2.2.1, (rg _).trans ex.2.2.2⟩
      | exact ⟨(rg _).trans ex.1, (rg _).trans ex.2.1, (rg _).trans ex.2.2.1, by rw [fl]; exact ex.2.2.2⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → Inv x → x.RIP ≠ 0x406714 →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ Inv y := by
    intro g x y i es g' m on _ ⟨p, pc, hb, ex⟩ hne step
    cases p with
    | d6d0 =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066d0 m on pc step rfl
      exact ⟨tbl, .d6d3, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        eff.writes.trans ex.2.1,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans ex.2.2⟩
    | d6d3 =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066d3 m on pc step rfl
      exact ⟨tbl, .d6d6, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans ex.2.2,
        eff.writes.trans ex.1⟩
    | d6d6 =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066d6 m on pc step rfl
      have hcx : y.regValue .rcx = 0 := by
        have w : y.regValue .rcx = ((x.regValue .rsi).setWidth 8).setWidth 64 := eff.writes
        rw [w, ex.2.2.1]; decide
      exact ⟨tbl, .d6da, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans ex.2.2.2, hcx⟩
    | d6da =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066da m on pc step rfl
      exact ⟨tbl, .d6e4, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans ex.2.2.1,
        (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans ex.2.2.2⟩
    | d6e4 =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066e4 m on pc step rfl
      exact ⟨tbl, .d6e8, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans ex.2.2.1⟩
    | d6e8 =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066e8 m on pc step rfl
      have hcx : y.regValue .rcx = 0x447bb0 := by
        have w : y.regValue .rcx = ((x.regValue .rdx).setWidth 32).setWidth 64 := eff.writes
        rw [w, ex.2.2]; decide
      exact ⟨tbl, .d6ea, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1, hcx⟩
    | d6ea =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066ea m on pc step rfl
      have hcx : y.regValue .rcx = 0xffbb8450 := by
        have w : y.regValue .rcx = (-(x.regValue .rcx).setWidth 32).setWidth 64 := eff.writes
        rw [w, ex.2.2]; decide
      exact ⟨tbl, .d6ec, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1, hcx⟩
    | d6ec =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066ec m on pc step rfl
      have hcx : y.regValue .rcx = 0 := by
        have w : y.regValue .rcx = (((x.regValue .rcx).setWidth 32) &&& (0x7 : BitVec 8).signExtend 32).setWidth 64 := eff.writes
        rw [w, ex.2.2]; decide
      exact ⟨tbl, .d6ef, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1, hcx⟩
    | d6ef =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066ef m on pc step rfl
      have hcf : (StatusFlags.ofRFLAGS y.RFLAGS).CF = false := by
        have c : (StatusFlags.ofRFLAGS y.RFLAGS).CF = (cmpSpec (x.regValue .r8) (x.regValue .rcx)).CF := eff.flags.1
        rw [c, ex.2.1, ex.2.2]; decide
      exact ⟨tbl, .d6f2, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1,
        (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans ex.2.2, hcf⟩
    | d6f2 =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066f2 m on pc step rfl
      have hcx : y.regValue .rcx = 0 := by
        have w : y.regValue .rcx = if condHolds 2 (StatusFlags.ofRFLAGS x.RFLAGS) then x.regValue .r8 else x.regValue .rcx := eff.writes
        rw [w, condHolds_2, ex.2.2.2]; exact ex.2.2.1
      exact ⟨tbl, .d6f6, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1, hcx⟩
    | d6f6 =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066f6 m on pc step rfl
      have hr8 : y.regValue .r8 = 0xa0 := by
        have w : y.regValue .r8 = x.regValue .r8 - x.regValue .rcx := eff.writes
        rw [w, ex.2.1, ex.2.2]; decide
      exact ⟨tbl, .d6f9, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1, hr8,
        (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans ex.2.2⟩
    | d6f9 =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066f9 m on pc step rfl
      exact ⟨tbl, .d6fc, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1,
        (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans ex.2.2,
        eff.writes.trans ex.2.1⟩
    | d6fc =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row4066fc m on pc step rfl
      have hsi' : y.regValue .rsi = 20 := by
        have w : y.regValue .rsi = x.regValue .rsi >>> shiftCount 64 (0x3 : UInt8).toBitVec := eff.writes
        rw [w, ex.2.2.2]; decide
      exact ⟨tbl, .d700, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1,
        (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans ex.2.2.1, hsi'⟩
    | d700 =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row406700 m on pc step rfl
      have hr8' : y.regValue .r8 = 0 := by
        have w : y.regValue .r8 = (((x.regValue .r8).setWidth 32) &&& (0x7 : BitVec 8).signExtend 32).setWidth 64 := eff.writes
        rw [w, ex.2.1]; decide
      exact ⟨tbl, .d704, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1, hr8',
        (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans ex.2.2.1,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans ex.2.2.2⟩
    | d704 =>
      obtain ⟨_, _, holds, ext, stores⟩ := attest_memset_stos_step m on .align pc i step
      have zero : rcx.read (attemptState x i.bits) = 0 := ex.2.2.1
      simp only [repStosStepEffect, zero, ↓reduceIte] at holds stores
      have empty : pid1Stores x i = [] := stores.trans rfl
      have same (z : Nat) : Control.gateByte y z = Control.gateByte x z :=
        gateByte_of_store_list m on ext (by rw [empty]; intro w hw; cases hw)
      exact ⟨by unfold KernelTables; rw [ext], .d706, holds.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from holds.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from holds.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         (show y.regValue .r14 = x.regValue .r14 from holds.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans hb.2.2.1,
         fun z hz => (same z).trans (hb.2.2.2 z hz)⟩,
        (show y.regValue .rdi = x.regValue .rdi from holds.writes.1).trans ex.1,
        (show y.regValue .r8 = x.regValue .r8 from holds.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1,
        (show y.regValue .rsi = x.regValue .rsi from holds.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans ex.2.2.2⟩
    | d706 =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row406706 m on pc step rfl
      exact ⟨tbl, .loop ⟨0, by decide⟩, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans ex.1,
        eff.writes.trans ex.2.2,
        (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.1⟩
    | loop k =>
      obtain ⟨_, _, holds, ext, stores⟩ := attest_memset_stos_step m on .words pc i step
      obtain ⟨addr, nz, last, nextDi, nextCx⟩ := memset_loop_facts k
      have count : rcx.read (attemptState x i.bits) ≠ 0 := by change x.regValue .rcx ≠ 0; rw [ex.2.1]; exact nz
      simp only [repStosStepEffect, count, ↓reduceIte] at holds stores
      have hk := k.isLt
      have fr (z : Nat) (hz : z < 0x447bb0 ∨ 0x447c50 ≤ z) : Control.gateByte y z = Control.gateByte a z := by
        refine (gateByte_of_store_list m on ext ?_).trans (hb.2.2.2 z hz)
        intro w hw
        rw [stores] at hw
        simp only [repStosIterEffect, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rdi) : Operand 64), _⟩ at hw
        rw [ex.1] at hw
        have hin := writeBytes_mem64_in (n := 0x447bb0 + 8 * k.val) addr (by omega) w hw
        omega
      have baseY : Base y :=
        ⟨(show y.regValue .rsp = x.regValue .rsp from holds.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from holds.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         (show y.regValue .r14 = x.regValue .r14 from holds.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans hb.2.2.1, fr⟩
      have hr8 : y.regValue .r8 = 0 :=
        (show y.regValue .r8 = x.regValue .r8 from holds.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans ex.2.2
      have hdi' : y.regValue .rdi = x.regValue .rdi + 8 := holds.writes.1
      have hcx' : y.regValue .rcx = x.regValue .rcx - 1 := holds.writes.2.1
      have hrip' : y.RIP = if x.regValue .rcx - 1 = 0 then (0x406709 : BitVec 64) + BitVec.ofNat 64 3 else 0x406709 := holds.rip
      by_cases fin : k.val = 19
      · have done : x.regValue .rcx - 1 = 0 := by rw [ex.2.1]; exact last.mpr fin
        simp only [done, ↓reduceIte] at hrip'
        exact ⟨by unfold KernelTables; rw [ext], .d70c, hrip', baseY, hr8⟩
      · have more : x.regValue .rcx - 1 ≠ 0 := by rw [ex.2.1]; exact fun e => fin (last.mp e)
        simp only [more, ↓reduceIte] at hrip'
        exact ⟨by unfold KernelTables; rw [ext], .loop ⟨k.val + 1, by omega⟩, hrip', baseY,
          hdi'.trans (by rw [ex.1]; exact nextDi), hcx'.trans (by rw [ex.2.1]; exact nextCx), hr8⟩
    | d70c =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row40670c m on pc step rfl
      exact ⟨tbl, .d70f, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        eff.writes.trans ex⟩
    | d70f =>
      obtain ⟨_, _, holds, ext, stores⟩ := attest_memset_stos_step m on .tail pc i step
      have zero : rcx.read (attemptState x i.bits) = 0 := ex
      simp only [repStosStepEffect, zero, ↓reduceIte] at holds stores
      have empty : pid1Stores x i = [] := stores.trans rfl
      have same (z : Nat) : Control.gateByte y z = Control.gateByte x z :=
        gateByte_of_store_list m on ext (by rw [empty]; intro w hw; cases hw)
      exact ⟨by unfold KernelTables; rw [ext], .d711, holds.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from holds.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from holds.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         (show y.regValue .r14 = x.regValue .r14 from holds.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans hb.2.2.1,
         fun z hz => (same z).trans (hb.2.2.2 z hz)⟩, trivial⟩
    | d711 =>
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4066d0.row406711 m on pc step rfl
      exact ⟨tbl, .d714, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, trivial⟩
    | d714 => exact (hne pc).elim
  have notEnd : ∀ s, Inv s → s.RIP ≠ t.RIP := by
    intro s ⟨p, pc, _, _⟩ eq
    rw [← eq, pc] at tOut
    cases p <;> first | exact absurd tOut (by decide) | (simp only [MemsetPos.pc] at tOut; exact absurd tOut (by decide))
  obtain ⟨front, ret, tail, c, hcut, atR, ran, pcR, _, _, pTail, ⟨_, _, hb, _⟩, soloR⟩ :=
    split_first_stop (stop := 0x406714) Inv hIdle hStep path inv solo
      ⟨.d6d0, hrip, ⟨hsp, rfl, hr14, fun _ _ => rfl⟩, hdi, hdx, hsi⟩ notEnd
  exact ⟨front, ret, tail, c, hcut, atR, ran, pcR, pTail, soloR, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩

/-- Forward execution of `0x402d7e → 0x402d96` (`memset(0x447bb0, 0, 0xa0)`), returning at `0x402d96`
with `rsp = 0x4479d0`, `r14 = 0x447bb0`, `rbx` preserved, and every byte outside `[0x4479c8, 0x4479d0) ∪ [0x447bb0, 0x447c50)` unchanged. -/
theorem exec_memset_attest {a steps t h w}
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x402d7e) (hsp : a.regValue .rsp = 0x4479d0)
    (tOut : t.RIP.toNat < 0x402d7e ∨ (0x402d90 < t.RIP.toNat ∧ t.RIP.toNat < 0x4066d0) ∨ 0x406714 < t.RIP.toNat) :
    ∃ front ret tail, steps = front ++ ret :: tail ∧
      ret.before.RIP = 0x406714 ∧ ret.after.RIP = 0x402d96 ∧
      DispatcherPath ret.after tail t ∧ Solo pid1 ret.after ∧
      ret.after.regValue .rsp = 0x4479d0 ∧ ret.after.regValue .rbx = a.regValue .rbx ∧
      ret.after.regValue .r14 = 0x447bb0 ∧
      (∀ x, 0x4479d0 ≤ x → (x < 0x447bb0 ∨ 0x447c50 ≤ x) → Control.gateByte ret.after x = Control.gateByte a x) := by
  let Base (s : KernelState) : Prop :=
    s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = a.regValue .rbx ∧
    ∀ x, Control.gateByte s x = Control.gateByte a x
  let P0 : Fin 5 → KernelState → Prop
    | 0 => fun s => s.RIP = 0x402d7e ∧ Base s
    | 1 => fun s => s.RIP = 0x402d83 ∧ Base s ∧ s.regValue .rdx = 0xa0
    | 2 => fun s => s.RIP = 0x402d8b ∧ Base s ∧ s.regValue .rdx = 0xa0 ∧ s.regValue .r14 = 0x447bb0
    | 3 => fun s => s.RIP = 0x402d8e ∧ Base s ∧ s.regValue .rdx = 0xa0 ∧ s.regValue .r14 = 0x447bb0 ∧ s.regValue .rdi = 0x447bb0
    | 4 => fun s => s.RIP = 0x402d90 ∧ Base s ∧ s.regValue .rdx = 0xa0 ∧ s.regValue .r14 = 0x447bb0 ∧
        s.regValue .rdi = 0x447bb0 ∧ s.regValue .rsi = 0
  have base_view {x y} (v : SameProcessView x y) (hb : Base x) : Base y :=
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    ⟨(rg .rsp).trans hb.1, (rg .rbx).trans hb.2.1, fun z => (gateByte_of_view v z).trans (hb.2.2 z)⟩
  have base_quiet {x y : KernelState} {cs : List Component} (ag : AgreesExcept cs x y)
      (same : ∀ z, Control.gateByte y z = Control.gateByte x z)
      (h4 : Component.reg 4 ∉ cs) (h3 : Component.reg 3 ∉ cs) (hb : Base x) : Base y :=
    ⟨(show y.regValue .rsp = x.regValue .rsp from ag.agree _ h4 rfl).trans hb.1,
     (show y.regValue .rbx = x.regValue .rbx from ag.agree _ h3 rfl).trans hb.2.1,
     fun z => (same z).trans (hb.2.2 z)⟩
  have hIdle : ∀ {x y}, SameProcessView x y → (∃ k, P0 k x) → ∃ k, P0 k y := by
    intro x y v ⟨k, hk⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    refine ⟨k, ?_⟩
    cases k using fin5_cases <;> simp only [P0] at hk ⊢
    · exact ⟨rp.trans hk.1, base_view v hk.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1, (rg _).trans hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
        (rg _).trans hk.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → (∃ k, P0 k x) → x.RIP ≠ 0x402d90 →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ ∃ k, P0 k y := by
    intro g x y i es g' m on _ ⟨k, hk⟩ hne step
    cases k using fin5_cases
    · obtain ⟨pc, hb⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402d7e m on pc step rfl
      exact ⟨tbl, 1, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, eff.writes.trans (by decide)⟩
    · obtain ⟨pc, hb, hdx⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402d83 m on pc step rfl
      have hr14 : y.regValue .r14 = 0x447bb0 := by
        have w : y.regValue .r14 = x.regValue .rsp + 0x1e0 := eff.writes
        rw [w, hb.1]; decide
      exact ⟨tbl, 2, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans hdx, hr14⟩
    · obtain ⟨pc, hb, hdx, hr14⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402d8b m on pc step rfl
      exact ⟨tbl, 3, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans hdx,
        (show y.regValue .r14 = x.regValue .r14 from eff.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans hr14,
        eff.writes.trans hr14⟩
    · obtain ⟨pc, hb, hdx, hr14, hdi⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402d8e m on pc step rfl
      have hsi : y.regValue .rsi = 0 := by
        have w : y.regValue .rsi = ((x.regValue .rsi).setWidth 32 ^^^ (x.regValue .rsi).setWidth 32).setWidth 64 := eff.writes
        rw [w, BitVec.xor_self]; decide
      exact ⟨tbl, 4, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans hdx,
        (show y.regValue .r14 = x.regValue .r14 from eff.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans hr14,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi, hsi⟩
    · exact (hne hk.1).elim
  have notEnd : ∀ s, (∃ k, P0 k s) → s.RIP ≠ t.RIP := by
    intro s ⟨k, hk⟩ eq
    rw [← eq] at tOut
    cases k using fin5_cases <;> (rw [hk.1] at tOut; exact absurd tOut (by decide))
  obtain ⟨f1, callM, tail1, _, hcut1, atC, ⟨i1, ran1⟩, pcC, _, _, pTail1, ⟨k, hk⟩, soloC⟩ :=
    split_first_stop (stop := 0x402d90) (fun s => ∃ k, P0 k s) hIdle hStep path inv solo
      ⟨0, hrip, hsp, rfl, fun _ => rfl⟩ notEnd
  have hk4 : k = 4 := by cases k using fin5_cases <;> first | rfl | exact absurd (hk.1.symm.trans pcC) (by decide)
  subst hk4
  obtain ⟨_, hbC, hdxC, hr14C, hdiC, hsiC⟩ := hk
  have inv1 : Invariant installed ((h ++ f1) ++ callM :: tail1) t w := by simpa [hcut1, List.append_assoc] using inv
  have stepC : Engine.step P callM.before (.run i1) = .next callM.after callM.events := by
    have := (last_segment (e := callM) inv1.reached).1; rwa [ran1] at this
  obtain ⟨tblC, rip0, sp0, word0, regs0, frC⟩ :=
    gate_call_rip_mem F4011a0P06.step402d90 atC (solo_selected soloC) pcC (by decide +kernel) stepC
      (by rw [hbC.1]; decide)
  rw [hbC.1] at sp0 word0 frC
  have solo0 := soloC.of_tables tblC
  obtain ⟨_, afterC⟩ := attest_after_edge inv1
  have ret0 : AttestWord callM.after 0x4479c8 0x402d96 :=
    AttestWord.of_memLoad afterC.endpoint.refined.machine (solo_selected solo0) word0 (by decide) (by decide)
  have invM : Invariant installed (((h ++ f1) ++ [callM]) ++ tail1) t w := by simpa [List.append_assoc] using inv1
  obtain ⟨f2, retM, tail2, _, hcut2, atR, ⟨i2, ran2⟩, pcR, pTail2, soloR, spR, bxR, r14R, frM⟩ :=
    exec_memset_body pTail1 invM solo0 rip0 (sp0.trans (by decide))
      ((regs0 .rdi (by decide)).trans hdiC) ((regs0 .rdx (by decide)).trans hdxC)
      ((regs0 .rsi (by decide)).trans hsiC) ((regs0 .r14 (by decide)).trans hr14C)
      (tOut.elim (fun h => .inl (by omega)) (fun h => h.elim (fun h => .inl (by omega)) (fun h => .inr (by omega))))
  have inv2 : Invariant installed ((((h ++ f1) ++ [callM]) ++ f2) ++ retM :: tail2) t w := by
    simpa [hcut2, List.append_assoc] using invM
  have stepR : Engine.step P retM.before (.run i2) = .next retM.after retM.events := by
    have := (last_segment (e := retM) inv2.reached).1; rwa [ran2] at this
  obtain ⟨ripFin, spFin, extR, regsR⟩ := gate_ret_all atR.endpoint.refined.machine (solo_selected soloR)
    (by rw [pcR]; decide) (by rw [pcR]; decide) (by rw [pcR]; decide +kernel) stepR
  have retAt : AttestWord retM.before 0x4479c8 0x402d96 := fun j hj => (frM _ (.inl (by omega))).trans (ret0 j hj)
  rw [spR, AttestWord.memLoad_eq atR.endpoint.refined.machine (solo_selected soloR) (a := 0x4479c8) retAt (by decide) (by decide)] at ripFin
  rw [spR] at spFin
  have soloFin : Solo pid1 retM.after := soloR.of_tables (by unfold KernelTables; rw [extR])
  refine ⟨f1 ++ callM :: f2, retM, tail2, by simp [hcut1, hcut2, List.append_assoc],
    pcR, ripFin, pTail2, soloFin, spFin.trans (by decide),
    (regsR .rbx (by decide)).trans (bxR.trans ((regs0 .rbx (by decide)).trans hbC.2.1)),
    (regsR .r14 (by decide)).trans r14R, ?_⟩
  intro x hlo hnb
  rw [gateByte_of_ext extR, frM x hnb, frC x (.inr (by change 0x4479c8 + 8 ≤ x; omega)), hbC.2.2 x]

/-! ## Step 2: `0x402d96 → 0x402df9` (descriptor init + 14-byte prefix + `call tstr`) -/

private theorem init_hdr_bytes_ok :
    (∀ j : Fin 2, lastWriteByte (0x447bb0 + j.val)
      (writeBytes ⟨(Operand.mem 0x447bb0 : Operand 16), (0x6ba1 : BitVec 16)⟩) =
        some (attestPrefix[j.val]'(by have := j.isLt; change j.val < 33; omega))) ∧
    (∀ j : Fin 8, lastWriteByte (0x447bb2 + j.val)
      (writeBytes ⟨(Operand.mem 0x447bb2 : Operand 64), (0x7461747365747441 : BitVec 64)⟩) =
        some (attestPrefix[2 + j.val]'(by have := j.isLt; change 2 + j.val < 33; omega))) ∧
    (∀ j : Fin 4, lastWriteByte (0x447bb9 + j.val)
      (writeBytes ⟨(Operand.mem 0x447bb9 : Operand 32), (0x6e6f6974 : BitVec 32)⟩) =
        some (attestPrefix[9 + j.val]'(by have := j.isLt; change 9 + j.val < 33; omega))) ∧
    lastWriteByte 0x447bbd
      (writeBytes ⟨(Operand.mem 0x447bbd : Operand 8), (0xa3 : BitVec 8)⟩) = some attestPrefix[13] := by
  decide +kernel

theorem exec_init_hdr_to_call1 {a steps t h w}
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x402d96) (hsp : a.regValue .rsp = 0x4479d0) (hr14 : a.regValue .r14 = 0x447bb0)
    (tOut : t.RIP.toNat < 0x402d96 ∨ 0x402df9 < t.RIP.toNat) :
    ∃ front call tail, steps = front ++ call :: tail ∧ (∃ i, call.decision = .run i) ∧ Control.selected call.before ∧
      call.before.RIP = 0x402df9 ∧ call.after.RIP = 0x4063b0 ∧
      DispatcherPath call.after tail t ∧ Solo pid1 call.after ∧
      call.after.regValue .rsp = 0x4479c8 ∧ call.after.regValue .rbx = a.regValue .rbx ∧
      call.after.regValue .rdi = 0x447a50 ∧ call.after.regValue .rsi = 0x40724f ∧
      call.after.regValue .rdx = 9 ∧
      AttestWord call.after 0x447a50 0x447bb0 ∧ AttestWord call.after 0x447a58 0xa0 ∧
      AttestWord call.after 0x447a60 14 ∧ AttestWord call.after 0x4479c8 0x402dfe ∧
      (∀ j : Fin 14, Control.gateByte call.after (0x447bb0 + j.val) = some attestPrefix[j.val]) ∧
      (∀ x, 0x4479d0 ≤ x → (x < 0x447a50 ∨ 0x447a68 ≤ x) → (x < 0x447bb0 ∨ 0x447bbe ≤ x) →
        Control.gateByte call.after x = Control.gateByte a x) := by
  let Base (s : KernelState) : Prop :=
    s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = a.regValue .rbx ∧
    ∀ x, (x < 0x447a50 ∨ 0x447a68 ≤ x) → (x < 0x447bb0 ∨ 0x447bbe ≤ x) →
      Control.gateByte s x = Control.gateByte a x
  let Pref (n : Nat) (s : KernelState) : Prop :=
    ∀ j : Fin 14, j.val < n → Control.gateByte s (0x447bb0 + j.val) = some attestPrefix[j.val]
  let St : Fin 12 → KernelState → Prop
    | 0 => fun s => s.RIP = 0x402d96 ∧ Base s ∧ s.regValue .r14 = 0x447bb0
    | 1 => fun s => s.RIP = 0x402d9e ∧ Base s ∧ AttestWord s 0x447a50 0x447bb0
    | 2 => fun s => s.RIP = 0x402daa ∧ Base s ∧ AttestWord s 0x447a50 0x447bb0 ∧ AttestWord s 0x447a58 0xa0
    | 3 => fun s => s.RIP = 0x402db4 ∧ Base s ∧ AttestWord s 0x447a50 0x447bb0 ∧ AttestWord s 0x447a58 0xa0 ∧ Pref 2 s
    | 4 => fun s => s.RIP = 0x402dbe ∧ Base s ∧ AttestWord s 0x447a50 0x447bb0 ∧ AttestWord s 0x447a58 0xa0 ∧
        Pref 2 s ∧ s.regValue .r14 = 0x7461747365747441
    | 5 => fun s => s.RIP = 0x402dc6 ∧ Base s ∧ AttestWord s 0x447a50 0x447bb0 ∧ AttestWord s 0x447a58 0xa0 ∧ Pref 10 s
    | 6 => fun s => s.RIP = 0x402dd1 ∧ Base s ∧ AttestWord s 0x447a50 0x447bb0 ∧ AttestWord s 0x447a58 0xa0 ∧ Pref 13 s
    | 7 => fun s => s.RIP = 0x402dd9 ∧ Base s ∧ AttestWord s 0x447a50 0x447bb0 ∧ AttestWord s 0x447a58 0xa0 ∧ Pref 14 s
    | 8 => fun s => s.RIP = 0x402de5 ∧ Base s ∧ AttestWord s 0x447a50 0x447bb0 ∧ AttestWord s 0x447a58 0xa0 ∧
        AttestWord s 0x447a60 14 ∧ Pref 14 s
    | 9 => fun s => s.RIP = 0x402ded ∧ Base s ∧ AttestWord s 0x447a50 0x447bb0 ∧ AttestWord s 0x447a58 0xa0 ∧
        AttestWord s 0x447a60 14 ∧ Pref 14 s ∧ s.regValue .rdi = 0x447a50
    | 10 => fun s => s.RIP = 0x402df2 ∧ Base s ∧ AttestWord s 0x447a50 0x447bb0 ∧ AttestWord s 0x447a58 0xa0 ∧
        AttestWord s 0x447a60 14 ∧ Pref 14 s ∧ s.regValue .rdi = 0x447a50 ∧ s.regValue .rdx = 9
    | 11 => fun s => s.RIP = 0x402df9 ∧ Base s ∧ AttestWord s 0x447a50 0x447bb0 ∧ AttestWord s 0x447a58 0xa0 ∧
        AttestWord s 0x447a60 14 ∧ Pref 14 s ∧ s.regValue .rdi = 0x447a50 ∧ s.regValue .rdx = 9 ∧ s.regValue .rsi = 0x40724f
  have base_view {x y} (v : SameProcessView x y) (hb : Base x) : Base y :=
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    ⟨(rg .rsp).trans hb.1, (rg .rbx).trans hb.2.1, fun z h1 h2 => (gateByte_of_view v z).trans (hb.2.2 z h1 h2)⟩
  have pref_view {n x y} (v : SameProcessView x y) (hp : Pref n x) : Pref n y :=
    fun j hj => (gateByte_of_view v _).trans (hp j hj)
  have hIdle : ∀ {x y}, SameProcessView x y → (∃ k, St k x) → ∃ k, St k y := by
    intro x y v ⟨k, hk⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    refine ⟨k, ?_⟩
    cases k using fin12_cases <;> simp only [St] at hk ⊢
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, hk.2.2.of_view v⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, hk.2.2.1.of_view v, hk.2.2.2.of_view v⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, hk.2.2.1.of_view v, hk.2.2.2.1.of_view v, pref_view v hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, hk.2.2.1.of_view v, hk.2.2.2.1.of_view v, pref_view v hk.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, hk.2.2.1.of_view v, hk.2.2.2.1.of_view v, pref_view v hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, hk.2.2.1.of_view v, hk.2.2.2.1.of_view v, pref_view v hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, hk.2.2.1.of_view v, hk.2.2.2.1.of_view v, pref_view v hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, hk.2.2.1.of_view v, hk.2.2.2.1.of_view v, hk.2.2.2.2.1.of_view v, pref_view v hk.2.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, hk.2.2.1.of_view v, hk.2.2.2.1.of_view v, hk.2.2.2.2.1.of_view v,
        pref_view v hk.2.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, hk.2.2.1.of_view v, hk.2.2.2.1.of_view v, hk.2.2.2.2.1.of_view v,
        pref_view v hk.2.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, hk.2.2.1.of_view v, hk.2.2.2.1.of_view v, hk.2.2.2.2.1.of_view v,
        pref_view v hk.2.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.2.2.2⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → (∃ k, St k x) → x.RIP ≠ 0x402df9 →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ ∃ k, St k y := by
    intro g x y i es g' m on my ⟨k, hk⟩ hne step
    cases k using fin12_cases
    · obtain ⟨pc, hb, hr14'⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := fast_step_mem F4011a0P06.row402d96 m on pc step
      have hst : memLoad y.external (0x447a50 : BitVec 64) 64 = 0x447bb0 := by
        have w : memLoad y.external (x.regValue .rsp + 0x80) 64 = x.regValue .r14 := eff.writes
        rw [hb.1, hr14'] at w; exact w
      have hsame (z : Nat) (hz : z < 0x447a50 ∨ 0x447a58 ≤ z) : Control.gateByte y z = Control.gateByte x z := by
        apply kept z; intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp + 0x80) : Operand 64), _⟩ at hw
        rw [hb.1] at hw
        have hin := writeBytes_mem64_in (n := 0x447a50) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 1, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         fun z h1 h2 => (hsame z (by omega)).trans (hb.2.2 z h1 h2)⟩,
        AttestWord.of_memLoad my (selected_of_tables tbl on) hst (by decide) (by decide)⟩
    · obtain ⟨pc, hb, hptr⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := fast_step_mem F4011a0P06.row402d9e m on pc step
      have hst : memLoad y.external (0x447a58 : BitVec 64) 64 = 0xa0 := by
        have w : memLoad y.external (x.regValue .rsp + 0x88) 64 = (0xa0 : BitVec 32).signExtend 64 := eff.writes
        rw [hb.1] at w; exact w.trans (by decide)
      have hsame (z : Nat) (hz : z < 0x447a58 ∨ 0x447a60 ≤ z) : Control.gateByte y z = Control.gateByte x z := by
        apply kept z; intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp + 0x88) : Operand 64), _⟩ at hw
        rw [hb.1] at hw
        have hin := writeBytes_mem64_in (n := 0x447a58) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 2, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         fun z h1 h2 => (hsame z (by omega)).trans (hb.2.2 z h1 h2)⟩,
        fun j hj => (hsame _ (.inl (by omega))).trans (hptr j hj),
        AttestWord.of_memLoad my (selected_of_tables tbl on) hst (by decide) (by decide)⟩
    · obtain ⟨pc, hb, hptr, hcap⟩ := hk
      obtain ⟨tbl, eff, kept, ext⟩ := fast_step_mem F4011a0P06.row402daa m on pc step
      have hsame (z : Nat) (hz : z < 0x447bb0 ∨ 0x447bb2 ≤ z) : Control.gateByte y z = Control.gateByte x z := by
        apply kept z; intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp + 0x1e0) : Operand 16), _⟩ at hw
        rw [hb.1] at hw
        have hin := writeBytes_in (w := 16) (n := 0x447bb0) (by decide) (by decide) w hw; omega
      have hxs : (F4011a0P06.row402daa.effect (attemptState x i.bits)).writes.flatMap writeBytes =
          writeBytes ⟨(Operand.mem 0x447bb0 : Operand 16), (0x6ba1 : BitVec 16)⟩ := by
        change writeBytes ⟨(Operand.mem (x.regValue .rsp + 0x1e0) : Operand 16), (0x6ba1 : BitVec 16)⟩ = _
        rw [hb.1]; rfl
      rw [hxs] at ext
      exact ⟨tbl, 3, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         fun z h1 h2 => (hsame z (by omega)).trans (hb.2.2 z h1 h2)⟩,
        fun j hj => (hsame _ (.inl (by omega))).trans (hptr j hj),
        fun j hj => (hsame _ (.inl (by omega))).trans (hcap j hj),
        fun j hj => gateByte_of_lastWriteByte m on ext (init_hdr_bytes_ok.1 ⟨j.val, hj⟩) (by omega) (by omega)⟩
    · obtain ⟨pc, hb, hptr, hcap, hpref⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402db4 m on pc step rfl
      exact ⟨tbl, 4, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         fun z h1 h2 => (same z).trans (hb.2.2 z h1 h2)⟩,
        fun j hj => (same _).trans (hptr j hj), fun j hj => (same _).trans (hcap j hj),
        fun j hj => (same _).trans (hpref j hj), eff.writes⟩
    · obtain ⟨pc, hb, hptr, hcap, hpref, hr14'⟩ := hk
      obtain ⟨tbl, eff, kept, ext⟩ := fast_step_mem F4011a0P06.row402dbe m on pc step
      have hsame (z : Nat) (hz : z < 0x447bb2 ∨ 0x447bba ≤ z) : Control.gateByte y z = Control.gateByte x z := by
        apply kept z; intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp + 0x1e2) : Operand 64), _⟩ at hw
        rw [hb.1] at hw
        have hin := writeBytes_mem64_in (n := 0x447bb2) (by decide) (by decide) w hw; omega
      have hxs : (F4011a0P06.row402dbe.effect (attemptState x i.bits)).writes.flatMap writeBytes =
          writeBytes ⟨(Operand.mem 0x447bb2 : Operand 64), (0x7461747365747441 : BitVec 64)⟩ := by
        change writeBytes ⟨(Operand.mem (x.regValue .rsp + 0x1e2) : Operand 64), x.regValue .r14⟩ = _
        rw [hb.1, hr14']; rfl
      rw [hxs] at ext
      refine ⟨tbl, 5, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         fun z h1 h2 => (hsame z (by omega)).trans (hb.2.2 z h1 h2)⟩,
        fun j hj => (hsame _ (.inl (by omega))).trans (hptr j hj),
        fun j hj => (hsame _ (.inl (by omega))).trans (hcap j hj), ?_⟩
      intro j hj
      by_cases h2 : j.val < 2
      · exact (hsame _ (.inl (by omega))).trans (hpref j h2)
      · have hhit := init_hdr_bytes_ok.2.1 ⟨j.val - 2, by omega⟩
        have had : 0x447bb2 + (j.val - 2) = 0x447bb0 + j.val := by omega
        have hval : attestPrefix[2 + (j.val - 2)]'(by change 2 + (j.val - 2) < 33; omega) = attestPrefix[j.val] := by
          congr 1; omega
        rw [had] at hhit
        exact (gateByte_of_lastWriteByte m on ext hhit (by omega) (by omega)).trans (congrArg some hval)
    · obtain ⟨pc, hb, hptr, hcap, hpref⟩ := hk
      obtain ⟨tbl, eff, kept, ext⟩ := fast_step_mem F4011a0P06.row402dc6 m on pc step
      have hsame (z : Nat) (hz : z < 0x447bb9 ∨ 0x447bbd ≤ z) : Control.gateByte y z = Control.gateByte x z := by
        apply kept z; intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp + 0x1e9) : Operand 32), _⟩ at hw
        rw [hb.1] at hw
        have hin := writeBytes_in (w := 32) (n := 0x447bb9) (by decide) (by decide) w hw; omega
      have hxs : (F4011a0P06.row402dc6.effect (attemptState x i.bits)).writes.flatMap writeBytes =
          writeBytes ⟨(Operand.mem 0x447bb9 : Operand 32), (0x6e6f6974 : BitVec 32)⟩ := by
        change writeBytes ⟨(Operand.mem (x.regValue .rsp + 0x1e9) : Operand 32), (0x6e6f6974 : BitVec 32)⟩ = _
        rw [hb.1]; rfl
      rw [hxs] at ext
      refine ⟨tbl, 6, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         fun z h1 h2 => (hsame z (by omega)).trans (hb.2.2 z h1 h2)⟩,
        fun j hj => (hsame _ (.inl (by omega))).trans (hptr j hj),
        fun j hj => (hsame _ (.inl (by omega))).trans (hcap j hj), ?_⟩
      intro j hj
      by_cases h9 : j.val < 9
      · exact (hsame _ (.inl (by omega))).trans (hpref j (by omega))
      · have hhit := init_hdr_bytes_ok.2.2.1 ⟨j.val - 9, by omega⟩
        have had : 0x447bb9 + (j.val - 9) = 0x447bb0 + j.val := by omega
        have hval : attestPrefix[9 + (j.val - 9)]'(by change 9 + (j.val - 9) < 33; omega) = attestPrefix[j.val] := by
          congr 1; omega
        rw [had] at hhit
        exact (gateByte_of_lastWriteByte m on ext hhit (by omega) (by omega)).trans (congrArg some hval)
    · obtain ⟨pc, hb, hptr, hcap, hpref⟩ := hk
      obtain ⟨tbl, eff, kept, ext⟩ := fast_step_mem F4011a0P06.row402dd1 m on pc step
      have hsame (z : Nat) (hz : z ≠ 0x447bbd) : Control.gateByte y z = Control.gateByte x z := by
        apply kept z; intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp + 0x1ed) : Operand 8), _⟩ at hw
        rw [hb.1] at hw
        have hin := writeBytes_in (w := 8) (n := 0x447bbd) (by decide) (by decide) w hw; omega
      have hxs : (F4011a0P06.row402dd1.effect (attemptState x i.bits)).writes.flatMap writeBytes =
          writeBytes ⟨(Operand.mem 0x447bbd : Operand 8), (0xa3 : BitVec 8)⟩ := by
        change writeBytes ⟨(Operand.mem (x.regValue .rsp + 0x1ed) : Operand 8), (0xa3 : BitVec 8)⟩ = _
        rw [hb.1]; rfl
      rw [hxs] at ext
      refine ⟨tbl, 7, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         fun z h1 h2 => (hsame z (by omega)).trans (hb.2.2 z h1 h2)⟩,
        fun j hj => (hsame _ (by omega)).trans (hptr j hj),
        fun j hj => (hsame _ (by omega)).trans (hcap j hj), ?_⟩
      intro j hj
      by_cases h13 : j.val < 13
      · exact (hsame _ (by omega)).trans (hpref j h13)
      · have hjeq : j = ⟨13, by decide⟩ := Fin.ext (by show j.val = 13; omega)
        subst hjeq
        exact gateByte_of_lastWriteByte m on ext init_hdr_bytes_ok.2.2.2 (by decide) (by decide)
    · obtain ⟨pc, hb, hptr, hcap, hpref⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := fast_step_mem F4011a0P06.row402dd9 m on pc step
      have hst : memLoad y.external (0x447a60 : BitVec 64) 64 = 14 := by
        have w : memLoad y.external (x.regValue .rsp + 0x90) 64 = (0xe : BitVec 32).signExtend 64 := eff.writes
        rw [hb.1] at w; exact w.trans (by decide)
      have hsame (z : Nat) (hz : z < 0x447a60 ∨ 0x447a68 ≤ z) : Control.gateByte y z = Control.gateByte x z := by
        apply kept z; intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp + 0x90) : Operand 64), _⟩ at hw
        rw [hb.1] at hw
        have hin := writeBytes_mem64_in (n := 0x447a60) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 8, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         fun z h1 h2 => (hsame z (by omega)).trans (hb.2.2 z h1 h2)⟩,
        fun j hj => (hsame _ (.inl (by omega))).trans (hptr j hj),
        fun j hj => (hsame _ (.inl (by omega))).trans (hcap j hj),
        AttestWord.of_memLoad my (selected_of_tables tbl on) hst (by decide) (by decide),
        fun j hj => (hsame _ (.inr (by omega))).trans (hpref j hj)⟩
    · obtain ⟨pc, hb, hptr, hcap, hcur, hpref⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402de5 m on pc step rfl
      have hdi : y.regValue .rdi = 0x447a50 := by
        have w : y.regValue .rdi = x.regValue .rsp + 0x80 := eff.writes
        rw [w, hb.1]; decide
      exact ⟨tbl, 9, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         fun z h1 h2 => (same z).trans (hb.2.2 z h1 h2)⟩,
        fun j hj => (same _).trans (hptr j hj), fun j hj => (same _).trans (hcap j hj),
        fun j hj => (same _).trans (hcur j hj), fun j hj => (same _).trans (hpref j hj), hdi⟩
    · obtain ⟨pc, hb, hptr, hcap, hcur, hpref, hdi⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402ded m on pc step rfl
      exact ⟨tbl, 10, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         fun z h1 h2 => (same z).trans (hb.2.2 z h1 h2)⟩,
        fun j hj => (same _).trans (hptr j hj), fun j hj => (same _).trans (hcap j hj),
        fun j hj => (same _).trans (hcur j hj), fun j hj => (same _).trans (hpref j hj),
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi,
        eff.writes.trans (by decide)⟩
    · obtain ⟨pc, hb, hptr, hcap, hcur, hpref, hdi, hdx⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402df2 m on pc step rfl
      have hsi : y.regValue .rsi = 0x40724f := by
        have w : y.regValue .rsi = (0x40724f : BitVec 32).signExtend 64 := eff.writes
        exact w.trans (by decide)
      exact ⟨tbl, 11, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         fun z h1 h2 => (same z).trans (hb.2.2 z h1 h2)⟩,
        fun j hj => (same _).trans (hptr j hj), fun j hj => (same _).trans (hcap j hj),
        fun j hj => (same _).trans (hcur j hj), fun j hj => (same _).trans (hpref j hj),
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans hdx, hsi⟩
    · exact (hne hk.1).elim
  have notEnd : ∀ s, (∃ k, St k s) → s.RIP ≠ t.RIP := by
    intro s ⟨k, hk⟩ eq
    rw [← eq] at tOut
    cases k using fin12_cases <;> (rw [hk.1] at tOut; exact absurd tOut (by decide))
  obtain ⟨front, call, tail, _, hcut, atC, ⟨i1, ran1⟩, pcC, _, _, pTail, ⟨k, hk⟩, soloC⟩ :=
    split_first_stop (stop := 0x402df9) (fun s => ∃ k, St k s) hIdle hStep path inv solo
      ⟨0, hrip, ⟨hsp, rfl, fun _ _ _ => rfl⟩, hr14⟩ notEnd
  have hk11 : k = 11 := by cases k using fin12_cases <;> first | rfl | exact absurd (hk.1.symm.trans pcC) (by decide)
  subst hk11
  obtain ⟨_, hbC, hptrC, hcapC, hcurC, hprefC, hdiC, hdxC, hsiC⟩ := hk
  have inv1 : Invariant installed ((h ++ front) ++ call :: tail) t w := by simpa [hcut, List.append_assoc] using inv
  have stepC : Engine.step P call.before (.run i1) = .next call.after call.events := by
    have := (last_segment (e := call) inv1.reached).1; rwa [ran1] at this
  obtain ⟨tblC, ripC, spC, wordC, regsC, frC⟩ :=
    gate_call_direct_mem (target := 0x4063b0) atC.endpoint.refined.machine (solo_selected soloC)
      (by rw [pcC]; decide +kernel) (by rw [pcC]; decide +kernel) stepC (by rw [hbC.1]; decide)
  rw [hbC.1] at spC wordC frC
  rw [pcC] at wordC
  have soloA := soloC.of_tables tblC
  obtain ⟨_, afterC⟩ := attest_after_edge inv1
  have frHi (z : Nat) (hz : 0x4479d0 ≤ z) : Control.gateByte call.after z = Control.gateByte call.before z :=
    frC z (.inr (by change 0x4479c8 + 8 ≤ z; omega))
  exact ⟨front, call, tail, hcut, ⟨i1,ran1⟩, solo_selected soloC, pcC, ripC, pTail, soloA, spC.trans (by decide),
    (regsC .rbx (by decide)).trans hbC.2.1, (regsC .rdi (by decide)).trans hdiC,
    (regsC .rsi (by decide)).trans hsiC, (regsC .rdx (by decide)).trans hdxC,
    fun j hj => (frHi _ (by omega)).trans (hptrC j hj),
    fun j hj => (frHi _ (by omega)).trans (hcapC j hj),
    fun j hj => (frHi _ (by omega)).trans (hcurC j hj),
    AttestWord.of_memLoad afterC.endpoint.refined.machine (solo_selected soloA) wordC (by decide) (by decide),
    fun j => (frHi _ (by omega)).trans (hprefC j j.isLt),
    fun x hlo h1 h2 => (frHi x hlo).trans (hbC.2.2 x h1 h2)⟩

/-! ## Steps 3–7: Straight-line segments between helper calls (`0x402dfe..0x402eb8`) -/

private theorem encoder_jumps_ok :
    (JumpForm.jcc32 5 0x29d7).check 0x402e00 = true ∧
    (JumpForm.jcc32 3 0x29c1).check 0x402e16 = true ∧
    (JumpForm.jcc32 5 0x2989).check 0x402e4e = true ∧
    (JumpForm.jcc32 5 0x2968).check 0x402e6f = true ∧
    (JumpForm.jcc32 5 0x2947).check 0x402e90 = true ∧
    (JumpForm.jcc32 5 0x2925).check 0x402eb2 = true := by
  decide +kernel

theorem exec_null_to_call2 {a steps t h w}
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x402dfe) (hsp : a.regValue .rsp = 0x4479d0)
    (hal : (a.regValue .rax).setWidth 8 = 0xff)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 24)
    (tOut : t.RIP.toNat < 0x402dfe ∨ 0x402e47 < t.RIP.toNat) :
    ∃ front call tail, steps = front ++ call :: tail ∧ (∃ i, call.decision = .run i) ∧ Control.selected call.before ∧
      call.before.RIP = 0x402e47 ∧ call.after.RIP = 0x4063b0 ∧
      DispatcherPath call.after tail t ∧ Solo pid1 call.after ∧
      call.after.regValue .rsp = 0x4479c8 ∧ call.after.regValue .rbx = a.regValue .rbx ∧
      call.after.regValue .rdi = 0x447a50 ∧ call.after.regValue .rsi = 0x407258 ∧
      call.after.regValue .rdx = 5 ∧
      AttestWord call.after 0x447a50 0x447bb0 ∧ AttestWord call.after 0x447a58 0xa0 ∧
      AttestWord call.after 0x447a60 25 ∧ AttestWord call.after 0x4479c8 0x402e4c ∧
      Control.gateByte call.after 0x447bc8 = some 0xf6 ∧
      (∀ x, 0x4479d0 ≤ x → (x < 0x447a60 ∨ 0x447a68 ≤ x) → x ≠ 0x447bc8 →
        Control.gateByte call.after x = Control.gateByte a x) := by
  let Base0 (s : KernelState) : Prop :=
    s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = a.regValue .rbx ∧
    ∀ x, Control.gateByte s x = Control.gateByte a x
  let Base1 (s : KernelState) : Prop :=
    s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = a.regValue .rbx ∧
    Control.gateByte s 0x447bc8 = some 0xf6 ∧
    ∀ x, x ≠ 0x447bc8 → Control.gateByte s x = Control.gateByte a x
  let Base2 (s : KernelState) : Prop :=
    s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = a.regValue .rbx ∧
    AttestWord s 0x447a60 25 ∧ Control.gateByte s 0x447bc8 = some 0xf6 ∧
    ∀ x, (x < 0x447a60 ∨ 0x447a68 ≤ x) → x ≠ 0x447bc8 → Control.gateByte s x = Control.gateByte a x
  let St : Fin 14 → KernelState → Prop
    | 0 => fun s => s.RIP = 0x402dfe ∧ Base0 s ∧ (s.regValue .rax).setWidth 8 = 0xff
    | 1 => fun s => s.RIP = 0x402e00 ∧ Base0 s ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true
    | 2 => fun s => s.RIP = 0x402e06 ∧ Base0 s
    | 3 => fun s => s.RIP = 0x402e0e ∧ Base0 s ∧ s.regValue .rax = 24
    | 4 => fun s => s.RIP = 0x402e16 ∧ Base0 s ∧ s.regValue .rax = 24 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).CF = true
    | 5 => fun s => s.RIP = 0x402e1c ∧ Base0 s ∧ s.regValue .rax = 24
    | 6 => fun s => s.RIP = 0x402e24 ∧ Base0 s ∧ s.regValue .rax = 24 ∧ s.regValue .rcx = 0x447bb0
    | 7 => fun s => s.RIP = 0x402e28 ∧ Base1 s ∧ s.regValue .rax = 24
    | 8 => fun s => s.RIP = 0x402e2b ∧ Base1 s ∧ s.regValue .rax = 25
    | 9 => fun s => s.RIP = 0x402e33 ∧ Base2 s
    | 10 => fun s => s.RIP = 0x402e3b ∧ Base2 s ∧ s.regValue .rdi = 0x447a50
    | 11 => fun s => s.RIP = 0x402e40 ∧ Base2 s ∧ s.regValue .rdi = 0x447a50 ∧ s.regValue .rdx = 5
    | 12 => fun s => s.RIP = 0x402e47 ∧ Base2 s ∧ s.regValue .rdi = 0x447a50 ∧ s.regValue .rdx = 5 ∧ s.regValue .rsi = 0x407258
    | 13 => fun _ => False
  have b0_view {x y} (v : SameProcessView x y) (hb : Base0 x) : Base0 y :=
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    ⟨(rg .rsp).trans hb.1, (rg .rbx).trans hb.2.1, fun z => (gateByte_of_view v z).trans (hb.2.2 z)⟩
  have b1_view {x y} (v : SameProcessView x y) (hb : Base1 x) : Base1 y :=
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    ⟨(rg .rsp).trans hb.1, (rg .rbx).trans hb.2.1, (gateByte_of_view v _).trans hb.2.2.1,
     fun z hz => (gateByte_of_view v z).trans (hb.2.2.2 z hz)⟩
  have b2_view {x y} (v : SameProcessView x y) (hb : Base2 x) : Base2 y :=
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    ⟨(rg .rsp).trans hb.1, (rg .rbx).trans hb.2.1, hb.2.2.1.of_view v, (gateByte_of_view v _).trans hb.2.2.2.1,
     fun z h1 h2 => (gateByte_of_view v z).trans (hb.2.2.2.2 z h1 h2)⟩
  have b0_quiet {x y : KernelState} {cs : List Component} (ag : AgreesExcept cs x y)
      (same : ∀ z, Control.gateByte y z = Control.gateByte x z)
      (h4 : Component.reg 4 ∉ cs) (h3 : Component.reg 3 ∉ cs) (hb : Base0 x) : Base0 y :=
    ⟨(show y.regValue .rsp = x.regValue .rsp from ag.agree _ h4 rfl).trans hb.1,
     (show y.regValue .rbx = x.regValue .rbx from ag.agree _ h3 rfl).trans hb.2.1,
     fun z => (same z).trans (hb.2.2 z)⟩
  have b2_quiet {x y : KernelState} {cs : List Component} (ag : AgreesExcept cs x y)
      (same : ∀ z, Control.gateByte y z = Control.gateByte x z)
      (h4 : Component.reg 4 ∉ cs) (h3 : Component.reg 3 ∉ cs) (hb : Base2 x) : Base2 y :=
    ⟨(show y.regValue .rsp = x.regValue .rsp from ag.agree _ h4 rfl).trans hb.1,
     (show y.regValue .rbx = x.regValue .rbx from ag.agree _ h3 rfl).trans hb.2.1,
     fun j hj => (same _).trans (hb.2.2.1 j hj), (same _).trans hb.2.2.2.1,
     fun z h1 h2 => (same z).trans (hb.2.2.2.2 z h1 h2)⟩
  have hIdle : ∀ {x y}, SameProcessView x y → (∃ k, St k x) → ∃ k, St k y := by
    intro x y v ⟨k, hk⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    have fl : y.RFLAGS = x.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
    refine ⟨k, ?_⟩
    cases k using fin14_cases <;> simp only [St] at hk ⊢
    · exact ⟨rp.trans hk.1, b0_view v hk.2.1, by rw [rg]; exact hk.2.2⟩
    · exact ⟨rp.trans hk.1, b0_view v hk.2.1, by rw [fl]; exact hk.2.2⟩
    · exact ⟨rp.trans hk.1, b0_view v hk.2⟩
    · exact ⟨rp.trans hk.1, b0_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, b0_view v hk.2.1, (rg _).trans hk.2.2.1, by rw [fl]; exact hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, b0_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, b0_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, b1_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, b1_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, b2_view v hk.2⟩
    · exact ⟨rp.trans hk.1, b2_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, b2_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, b2_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1, (rg _).trans hk.2.2.2.2⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → (∃ k, St k x) → x.RIP ≠ 0x402e47 →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ ∃ k, St k y := by
    intro g x y i es g' m on my ⟨k, hk⟩ hne step
    cases k using fin14_cases
    · obtain ⟨pc, hb, hal'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402dfe m on pc step rfl
      have hzf : (StatusFlags.ofRFLAGS y.RFLAGS).ZF = true := by
        have z : (StatusFlags.ofRFLAGS y.RFLAGS).ZF =
            (cmpSpec ((x.regValue .rax).setWidth 8) ((0xff : BitVec 8).signExtend 8)).ZF := eff.flags.2.2.2.1
        rw [z, hal']; decide
      exact ⟨tbl, 1, eff.rip, b0_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hzf⟩
    · obtain ⟨pc, hb, hzf⟩ := hk
      obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jcc32 5 0x29d7) m on (by rw [pc]; decide)
        (by rw [pc]; decide) (by rw [pc]; exact encoder_jumps_ok.1) step
      have hrip' : y.RIP = 0x402e06 := by rw [dest, condHolds_5, hzf, pc]; decide
      exact ⟨by unfold KernelTables; rw [ext], 2, hrip',
        (reg_of_gpr gpr _).trans hb.1, (reg_of_gpr gpr _).trans hb.2.1,
        fun z => (gateByte_of_ext ext z).trans (hb.2.2 z)⟩
    · obtain ⟨pc, hb⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402e06 m on pc step rfl
      have hcurX : AttestWord x 0x447a60 24 := fun j hj => (hb.2.2 _).trans (hcur j hj)
      have hax : y.regValue .rax = 24 := by
        have w : y.regValue .rax = memLoad x.external (x.regValue .rsp + 0x90) 64 := eff.writes
        rw [w, hb.1, show (0x4479d0 : BitVec 64) + 0x90 = 0x447a60 by decide]
        exact AttestWord.memLoad_eq m on (a := 0x447a60) hcurX (by decide) (by decide)
      exact ⟨tbl, 3, eff.rip, b0_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hax⟩
    · obtain ⟨pc, hb, hax⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402e0e m on pc step rfl
      have hcapX : AttestWord x 0x447a58 0xa0 := fun j hj => (hb.2.2 _).trans (hcap j hj)
      have hcf : (StatusFlags.ofRFLAGS y.RFLAGS).CF = true := by
        have c : (StatusFlags.ofRFLAGS y.RFLAGS).CF =
            (cmpSpec (x.regValue .rax) (memLoad x.external (x.regValue .rsp + 0x88) 64)).CF := eff.flags.1
        rw [c, hax, hb.1, show (0x4479d0 : BitVec 64) + 0x88 = 0x447a58 by decide,
          AttestWord.memLoad_eq m on (a := 0x447a58) hcapX (by decide) (by decide)]
        decide
      exact ⟨tbl, 4, eff.rip, b0_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl).trans hax, hcf⟩
    · obtain ⟨pc, hb, hax, hcf⟩ := hk
      obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jcc32 3 0x29c1) m on (by rw [pc]; decide)
        (by rw [pc]; decide) (by rw [pc]; exact encoder_jumps_ok.2.1) step
      have hrip' : y.RIP = 0x402e1c := by rw [dest, condHolds_3, hcf, pc]; decide
      exact ⟨by unfold KernelTables; rw [ext], 5, hrip',
        ⟨(reg_of_gpr gpr _).trans hb.1, (reg_of_gpr gpr _).trans hb.2.1,
         fun z => (gateByte_of_ext ext z).trans (hb.2.2 z)⟩, (reg_of_gpr gpr _).trans hax⟩
    · obtain ⟨pc, hb, hax⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402e1c m on pc step rfl
      have hptrX : AttestWord x 0x447a50 0x447bb0 := fun j hj => (hb.2.2 _).trans (hptr j hj)
      have hcx : y.regValue .rcx = 0x447bb0 := by
        have w : y.regValue .rcx = memLoad x.external (x.regValue .rsp + 0x80) 64 := eff.writes
        rw [w, hb.1, show (0x4479d0 : BitVec 64) + 0x80 = 0x447a50 by decide]
        exact AttestWord.memLoad_eq m on (a := 0x447a50) hptrX (by decide) (by decide)
      exact ⟨tbl, 6, eff.rip, b0_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl).trans hax, hcx⟩
    · obtain ⟨pc, hb, hax, hcx⟩ := hk
      obtain ⟨tbl, eff, kept, ext⟩ := fast_step_mem F4011a0P06.row402e24 m on pc step
      have hxs : (F4011a0P06.row402e24.effect (attemptState x i.bits)).writes.flatMap writeBytes = [(0x447bc8, 0xf6)] := by
        change writeBytes ⟨(Operand.mem (x.regValue .rcx + (x.regValue .rax <<< 0) + 0) : Operand 8), (0xf6 : BitVec 8)⟩ = _
        rw [hcx, hax]; rfl
      have hwrote : Control.gateByte y 0x447bc8 = some 0xf6 :=
        gateByte_of_store_hit (earlier := []) (suffix := []) m on ext (by rw [hxs]; rfl) (by simp) (by decide) (by decide)
      have hsame (z : Nat) (hz : z ≠ 0x447bc8) : Control.gateByte y z = Control.gateByte x z := by
        apply kept z; rw [hxs]; intro w hw; obtain rfl := List.mem_singleton.mp hw; exact hz.symm
      exact ⟨tbl, 7, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         hwrote, fun z hz => (hsame z hz).trans (hb.2.2 z)⟩,
        (show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl).trans hax⟩
    · obtain ⟨pc, hb, hax⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P06.row402e28 m on pc step rfl
      have hax' : y.regValue .rax = 25 := by
        have w : y.regValue .rax = x.regValue .rax + 1 := eff.writes
        rw [w, hax]; decide
      exact ⟨tbl, 8, eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         (same _).trans hb.2.2.1, fun z hz => (same z).trans (hb.2.2.2 z hz)⟩, hax'⟩
    · obtain ⟨pc, hb, hax⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := fast_step_mem F4011a0P06.row402e2b m on pc step
      have hst : memLoad y.external (0x447a60 : BitVec 64) 64 = 25 := by
        have w : memLoad y.external (x.regValue .rsp + 0x90) 64 = x.regValue .rax := eff.writes
        rw [hb.1, hax] at w; exact w
      have hsame (z : Nat) (hz : z < 0x447a60 ∨ 0x447a68 ≤ z) : Control.gateByte y z = Control.gateByte x z := by
        apply kept z; intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp + 0x90) : Operand 64), _⟩ at hw
        rw [hb.1] at hw
        have hin := writeBytes_mem64_in (n := 0x447a60) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 9, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
        AttestWord.of_memLoad my (selected_of_tables tbl on) hst (by decide) (by decide),
        (hsame _ (.inr (by decide))).trans hb.2.2.1,
        fun z h1 h2 => (hsame z h1).trans (hb.2.2.2 z h2)⟩
    · obtain ⟨pc, hb⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e33 m on pc step rfl
      have hdi : y.regValue .rdi = 0x447a50 := by
        have w : y.regValue .rdi = x.regValue .rsp + 0x80 := eff.writes
        rw [w, hb.1]; decide
      exact ⟨tbl, 10, eff.rip, b2_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hdi⟩
    · obtain ⟨pc, hb, hdi⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e3b m on pc step rfl
      exact ⟨tbl, 11, eff.rip, b2_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi,
        eff.writes.trans (by decide)⟩
    · obtain ⟨pc, hb, hdi, hdx⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e40 m on pc step rfl
      have hsi : y.regValue .rsi = 0x407258 := by
        have w : y.regValue .rsi = (0x407258 : BitVec 32).signExtend 64 := eff.writes
        exact w.trans (by decide)
      exact ⟨tbl, 12, eff.rip, b2_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans hdx, hsi⟩
    · exact (hne hk.1).elim
    · exact hk.elim
  have notEnd : ∀ s, (∃ k, St k s) → s.RIP ≠ t.RIP := by
    intro s ⟨k, hk⟩ eq
    rw [← eq] at tOut
    cases k using fin14_cases
    case h13 => exact hk.elim
    all_goals rw [hk.1] at tOut; exact absurd tOut (by decide)
  obtain ⟨front, call, tail, _, hcut, atC, ⟨i1, ran1⟩, pcC, _, _, pTail, ⟨k, hk⟩, soloC⟩ :=
    split_first_stop (stop := 0x402e47) (fun s => ∃ k, St k s) hIdle hStep path inv solo
      ⟨0, hrip, ⟨hsp, rfl, fun _ => rfl⟩, hal⟩ notEnd
  have hk12 : k = 12 := by
    cases k using fin14_cases
    case h12 => rfl
    case h13 => exact hk.elim
    all_goals exact absurd (hk.1.symm.trans pcC) (by decide)
  subst hk12
  obtain ⟨_, hbC, hdiC, hdxC, hsiC⟩ := hk
  have inv1 : Invariant installed ((h ++ front) ++ call :: tail) t w := by simpa [hcut, List.append_assoc] using inv
  have stepC : Engine.step P call.before (.run i1) = .next call.after call.events := by
    have := (last_segment (e := call) inv1.reached).1; rwa [ran1] at this
  obtain ⟨tblC, ripC, spC, wordC, regsC, frC⟩ :=
    gate_call_direct_mem (target := 0x4063b0) atC.endpoint.refined.machine (solo_selected soloC)
      (by rw [pcC]; decide +kernel) (by rw [pcC]; decide +kernel) stepC (by rw [hbC.1]; decide)
  rw [hbC.1] at spC wordC frC
  rw [pcC] at wordC
  have soloA := soloC.of_tables tblC
  obtain ⟨_, afterC⟩ := attest_after_edge inv1
  have frHi (z : Nat) (hz : 0x4479d0 ≤ z) : Control.gateByte call.after z = Control.gateByte call.before z :=
    frC z (.inr (by change 0x4479c8 + 8 ≤ z; omega))
  exact ⟨front, call, tail, hcut, ⟨i1,ran1⟩, solo_selected soloC, pcC, ripC, pTail, soloA, spC.trans (by decide),
    (regsC .rbx (by decide)).trans hbC.2.1, (regsC .rdi (by decide)).trans hdiC,
    (regsC .rsi (by decide)).trans hsiC, (regsC .rdx (by decide)).trans hdxC,
    fun j hj => (frHi _ (by omega)).trans ((hbC.2.2.2.2 _ (.inl (by omega)) (by omega)).trans (hptr j hj)),
    fun j hj => (frHi _ (by omega)).trans ((hbC.2.2.2.2 _ (.inl (by omega)) (by omega)).trans (hcap j hj)),
    fun j hj => (frHi _ (by omega)).trans (hbC.2.2.1 j hj),
    AttestWord.of_memLoad afterC.endpoint.refined.machine (solo_selected soloA) wordC (by decide) (by decide),
    (frHi _ (by decide)).trans hbC.2.2.2.1,
    fun x hlo h1 h2 => (frHi x hlo).trans (hbC.2.2.2.2 x h1 h2)⟩

theorem exec_seg_to_call3 {a steps t h w}
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x402e4c) (hsp : a.regValue .rsp = 0x4479d0) (hbx : a.regValue .rbx = 0x44e040)
    (hal : (a.regValue .rax).setWidth 8 = 0xff)
    (tOut : t.RIP.toNat < 0x402e4c ∨ 0x402e68 < t.RIP.toNat) :
    ∃ front call tail, steps = front ++ call :: tail ∧ (∃ i, call.decision = .run i) ∧ Control.selected call.before ∧
      call.before.RIP = 0x402e68 ∧ call.after.RIP = 0x406520 ∧
      DispatcherPath call.after tail t ∧ Solo pid1 call.after ∧
      call.after.regValue .rsp = 0x4479c8 ∧ call.after.regValue .rbx = 0x44e040 ∧
      call.after.regValue .rdi = 0x447a50 ∧ call.after.regValue .rsi = 0x4510c0 ∧
      call.after.regValue .rdx = 32 ∧ AttestWord call.after 0x4479c8 0x402e6d ∧
      (∀ x, 0x4479d0 ≤ x → Control.gateByte call.after x = Control.gateByte a x) := by
  let Base (s : KernelState) : Prop :=
    s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = 0x44e040 ∧ ∀ x, Control.gateByte s x = Control.gateByte a x
  let St : Fin 6 → KernelState → Prop
    | 0 => fun s => s.RIP = 0x402e4c ∧ Base s ∧ (s.regValue .rax).setWidth 8 = 0xff
    | 1 => fun s => s.RIP = 0x402e4e ∧ Base s ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true
    | 2 => fun s => s.RIP = 0x402e54 ∧ Base s
    | 3 => fun s => s.RIP = 0x402e5b ∧ Base s ∧ s.regValue .rsi = 0x4510c0
    | 4 => fun s => s.RIP = 0x402e63 ∧ Base s ∧ s.regValue .rsi = 0x4510c0 ∧ s.regValue .rdi = 0x447a50
    | 5 => fun s => s.RIP = 0x402e68 ∧ Base s ∧ s.regValue .rsi = 0x4510c0 ∧ s.regValue .rdi = 0x447a50 ∧ s.regValue .rdx = 32
  have b_view {x y} (v : SameProcessView x y) (hb : Base x) : Base y :=
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    ⟨(rg .rsp).trans hb.1, (rg .rbx).trans hb.2.1, fun z => (gateByte_of_view v z).trans (hb.2.2 z)⟩
  have b_quiet {x y : KernelState} {cs : List Component} (ag : AgreesExcept cs x y)
      (same : ∀ z, Control.gateByte y z = Control.gateByte x z)
      (h4 : Component.reg 4 ∉ cs) (h3 : Component.reg 3 ∉ cs) (hb : Base x) : Base y :=
    ⟨(show y.regValue .rsp = x.regValue .rsp from ag.agree _ h4 rfl).trans hb.1,
     (show y.regValue .rbx = x.regValue .rbx from ag.agree _ h3 rfl).trans hb.2.1,
     fun z => (same z).trans (hb.2.2 z)⟩
  have hIdle : ∀ {x y}, SameProcessView x y → (∃ k, St k x) → ∃ k, St k y := by
    intro x y v ⟨k, hk⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    have fl : y.RFLAGS = x.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
    refine ⟨k, ?_⟩
    cases k using fin6_cases <;> simp only [St] at hk ⊢
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, by rw [rg]; exact hk.2.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, by rw [fl]; exact hk.2.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1, (rg _).trans hk.2.2.2.2⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → (∃ k, St k x) → x.RIP ≠ 0x402e68 →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ ∃ k, St k y := by
    intro g x y i es g' m on _ ⟨k, hk⟩ hne step
    cases k using fin6_cases
    · obtain ⟨pc, hb, hal'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e4c m on pc step rfl
      have hzf : (StatusFlags.ofRFLAGS y.RFLAGS).ZF = true := by
        have z : (StatusFlags.ofRFLAGS y.RFLAGS).ZF =
            (cmpSpec ((x.regValue .rax).setWidth 8) ((0xff : BitVec 8).signExtend 8)).ZF := eff.flags.2.2.2.1
        rw [z, hal']; decide
      exact ⟨tbl, 1, eff.rip, b_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hzf⟩
    · obtain ⟨pc, hb, hzf⟩ := hk
      obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jcc32 5 0x2989) m on (by rw [pc]; decide)
        (by rw [pc]; decide) (by rw [pc]; exact encoder_jumps_ok.2.2.1) step
      have hrip' : y.RIP = 0x402e54 := by rw [dest, condHolds_5, hzf, pc]; decide
      exact ⟨by unfold KernelTables; rw [ext], 2, hrip',
        (reg_of_gpr gpr _).trans hb.1, (reg_of_gpr gpr _).trans hb.2.1,
        fun z => (gateByte_of_ext ext z).trans (hb.2.2 z)⟩
    · obtain ⟨pc, hb⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e54 m on pc step rfl
      have hsi : y.regValue .rsi = 0x4510c0 := by
        have w : y.regValue .rsi = x.regValue .rbx + 0x3080 := eff.writes
        rw [w, hb.2.1]; decide
      exact ⟨tbl, 3, eff.rip, b_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hsi⟩
    · obtain ⟨pc, hb, hsi⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e5b m on pc step rfl
      have hdi : y.regValue .rdi = 0x447a50 := by
        have w : y.regValue .rdi = x.regValue .rsp + 0x80 := eff.writes
        rw [w, hb.1]; decide
      exact ⟨tbl, 4, eff.rip, b_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans hsi, hdi⟩
    · obtain ⟨pc, hb, hsi, hdi⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e63 m on pc step rfl
      exact ⟨tbl, 5, eff.rip, b_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans hsi,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi,
        eff.writes.trans (by decide)⟩
    · exact (hne hk.1).elim
  have notEnd : ∀ s, (∃ k, St k s) → s.RIP ≠ t.RIP := by
    intro s ⟨k, hk⟩ eq
    rw [← eq] at tOut
    cases k using fin6_cases <;> (rw [hk.1] at tOut; exact absurd tOut (by decide))
  obtain ⟨front, call, tail, _, hcut, atC, ⟨i1, ran1⟩, pcC, _, _, pTail, ⟨k, hk⟩, soloC⟩ :=
    split_first_stop (stop := 0x402e68) (fun s => ∃ k, St k s) hIdle hStep path inv solo
      ⟨0, hrip, ⟨hsp, hbx, fun _ => rfl⟩, hal⟩ notEnd
  have hk5 : k = 5 := by cases k using fin6_cases <;> first | rfl | exact absurd (hk.1.symm.trans pcC) (by decide)
  subst hk5
  obtain ⟨_, hbC, hsiC, hdiC, hdxC⟩ := hk
  have inv1 : Invariant installed ((h ++ front) ++ call :: tail) t w := by simpa [hcut, List.append_assoc] using inv
  have stepC : Engine.step P call.before (.run i1) = .next call.after call.events := by
    have := (last_segment (e := call) inv1.reached).1; rwa [ran1] at this
  obtain ⟨tblC, ripC, spC, wordC, regsC, frC⟩ :=
    gate_call_direct_mem (target := 0x406520) atC.endpoint.refined.machine (solo_selected soloC)
      (by rw [pcC]; decide +kernel) (by rw [pcC]; decide +kernel) stepC (by rw [hbC.1]; decide)
  rw [hbC.1] at spC wordC frC
  rw [pcC] at wordC
  have soloA := soloC.of_tables tblC
  obtain ⟨_, afterC⟩ := attest_after_edge inv1
  exact ⟨front, call, tail, hcut, ⟨i1,ran1⟩, solo_selected soloC, pcC, ripC, pTail, soloA, spC.trans (by decide),
    (regsC .rbx (by decide)).trans hbC.2.1, (regsC .rdi (by decide)).trans hdiC,
    (regsC .rsi (by decide)).trans hsiC, (regsC .rdx (by decide)).trans hdxC,
    AttestWord.of_memLoad afterC.endpoint.refined.machine (solo_selected soloA) wordC (by decide) (by decide),
    fun x hlo => (frC x (.inr (by change 0x4479c8 + 8 ≤ x; omega))).trans (hbC.2.2 x)⟩

theorem exec_seg_to_call4 {a steps t h w}
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x402e6d) (hsp : a.regValue .rsp = 0x4479d0)
    (hal : (a.regValue .rax).setWidth 8 = 0xff)
    (tOut : t.RIP.toNat < 0x402e6d ∨ 0x402e89 < t.RIP.toNat) :
    ∃ front call tail, steps = front ++ call :: tail ∧ (∃ i, call.decision = .run i) ∧ Control.selected call.before ∧
      call.before.RIP = 0x402e89 ∧ call.after.RIP = 0x4063b0 ∧
      DispatcherPath call.after tail t ∧ Solo pid1 call.after ∧
      call.after.regValue .rsp = 0x4479c8 ∧ call.after.regValue .rbx = a.regValue .rbx ∧
      call.after.regValue .rdi = 0x447a50 ∧ call.after.regValue .rsi = 0x40725d ∧
      call.after.regValue .rdx = 10 ∧ AttestWord call.after 0x4479c8 0x402e8e ∧
      (∀ x, 0x4479d0 ≤ x → Control.gateByte call.after x = Control.gateByte a x) := by
  let Base (s : KernelState) : Prop :=
    s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = a.regValue .rbx ∧ ∀ x, Control.gateByte s x = Control.gateByte a x
  let St : Fin 6 → KernelState → Prop
    | 0 => fun s => s.RIP = 0x402e6d ∧ Base s ∧ (s.regValue .rax).setWidth 8 = 0xff
    | 1 => fun s => s.RIP = 0x402e6f ∧ Base s ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true
    | 2 => fun s => s.RIP = 0x402e75 ∧ Base s
    | 3 => fun s => s.RIP = 0x402e7d ∧ Base s ∧ s.regValue .rdi = 0x447a50
    | 4 => fun s => s.RIP = 0x402e82 ∧ Base s ∧ s.regValue .rdi = 0x447a50 ∧ s.regValue .rdx = 10
    | 5 => fun s => s.RIP = 0x402e89 ∧ Base s ∧ s.regValue .rdi = 0x447a50 ∧ s.regValue .rdx = 10 ∧ s.regValue .rsi = 0x40725d
  have b_view {x y} (v : SameProcessView x y) (hb : Base x) : Base y :=
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    ⟨(rg .rsp).trans hb.1, (rg .rbx).trans hb.2.1, fun z => (gateByte_of_view v z).trans (hb.2.2 z)⟩
  have b_quiet {x y : KernelState} {cs : List Component} (ag : AgreesExcept cs x y)
      (same : ∀ z, Control.gateByte y z = Control.gateByte x z)
      (h4 : Component.reg 4 ∉ cs) (h3 : Component.reg 3 ∉ cs) (hb : Base x) : Base y :=
    ⟨(show y.regValue .rsp = x.regValue .rsp from ag.agree _ h4 rfl).trans hb.1,
     (show y.regValue .rbx = x.regValue .rbx from ag.agree _ h3 rfl).trans hb.2.1,
     fun z => (same z).trans (hb.2.2 z)⟩
  have hIdle : ∀ {x y}, SameProcessView x y → (∃ k, St k x) → ∃ k, St k y := by
    intro x y v ⟨k, hk⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    have fl : y.RFLAGS = x.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
    refine ⟨k, ?_⟩
    cases k using fin6_cases <;> simp only [St] at hk ⊢
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, by rw [rg]; exact hk.2.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, by rw [fl]; exact hk.2.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1, (rg _).trans hk.2.2.2.2⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → (∃ k, St k x) → x.RIP ≠ 0x402e89 →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ ∃ k, St k y := by
    intro g x y i es g' m on _ ⟨k, hk⟩ hne step
    cases k using fin6_cases
    · obtain ⟨pc, hb, hal'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e6d m on pc step rfl
      have hzf : (StatusFlags.ofRFLAGS y.RFLAGS).ZF = true := by
        have z : (StatusFlags.ofRFLAGS y.RFLAGS).ZF =
            (cmpSpec ((x.regValue .rax).setWidth 8) ((0xff : BitVec 8).signExtend 8)).ZF := eff.flags.2.2.2.1
        rw [z, hal']; decide
      exact ⟨tbl, 1, eff.rip, b_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hzf⟩
    · obtain ⟨pc, hb, hzf⟩ := hk
      obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jcc32 5 0x2968) m on (by rw [pc]; decide)
        (by rw [pc]; decide) (by rw [pc]; exact encoder_jumps_ok.2.2.2.1) step
      have hrip' : y.RIP = 0x402e75 := by rw [dest, condHolds_5, hzf, pc]; decide
      exact ⟨by unfold KernelTables; rw [ext], 2, hrip',
        (reg_of_gpr gpr _).trans hb.1, (reg_of_gpr gpr _).trans hb.2.1,
        fun z => (gateByte_of_ext ext z).trans (hb.2.2 z)⟩
    · obtain ⟨pc, hb⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e75 m on pc step rfl
      have hdi : y.regValue .rdi = 0x447a50 := by
        have w : y.regValue .rdi = x.regValue .rsp + 0x80 := eff.writes
        rw [w, hb.1]; decide
      exact ⟨tbl, 3, eff.rip, b_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hdi⟩
    · obtain ⟨pc, hb, hdi⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e7d m on pc step rfl
      exact ⟨tbl, 4, eff.rip, b_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi,
        eff.writes.trans (by decide)⟩
    · obtain ⟨pc, hb, hdi, hdx⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e82 m on pc step rfl
      have hsi : y.regValue .rsi = 0x40725d := by
        have w : y.regValue .rsi = (0x40725d : BitVec 32).signExtend 64 := eff.writes
        exact w.trans (by decide)
      exact ⟨tbl, 5, eff.rip, b_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans hdx, hsi⟩
    · exact (hne hk.1).elim
  have notEnd : ∀ s, (∃ k, St k s) → s.RIP ≠ t.RIP := by
    intro s ⟨k, hk⟩ eq
    rw [← eq] at tOut
    cases k using fin6_cases <;> (rw [hk.1] at tOut; exact absurd tOut (by decide))
  obtain ⟨front, call, tail, _, hcut, atC, ⟨i1, ran1⟩, pcC, _, _, pTail, ⟨k, hk⟩, soloC⟩ :=
    split_first_stop (stop := 0x402e89) (fun s => ∃ k, St k s) hIdle hStep path inv solo
      ⟨0, hrip, ⟨hsp, rfl, fun _ => rfl⟩, hal⟩ notEnd
  have hk5 : k = 5 := by cases k using fin6_cases <;> first | rfl | exact absurd (hk.1.symm.trans pcC) (by decide)
  subst hk5
  obtain ⟨_, hbC, hdiC, hdxC, hsiC⟩ := hk
  have inv1 : Invariant installed ((h ++ front) ++ call :: tail) t w := by simpa [hcut, List.append_assoc] using inv
  have stepC : Engine.step P call.before (.run i1) = .next call.after call.events := by
    have := (last_segment (e := call) inv1.reached).1; rwa [ran1] at this
  obtain ⟨tblC, ripC, spC, wordC, regsC, frC⟩ :=
    gate_call_direct_mem (target := 0x4063b0) atC.endpoint.refined.machine (solo_selected soloC)
      (by rw [pcC]; decide +kernel) (by rw [pcC]; decide +kernel) stepC (by rw [hbC.1]; decide)
  rw [hbC.1] at spC wordC frC
  rw [pcC] at wordC
  have soloA := soloC.of_tables tblC
  obtain ⟨_, afterC⟩ := attest_after_edge inv1
  exact ⟨front, call, tail, hcut, ⟨i1,ran1⟩, solo_selected soloC, pcC, ripC, pTail, soloA, spC.trans (by decide),
    (regsC .rbx (by decide)).trans hbC.2.1, (regsC .rdi (by decide)).trans hdiC,
    (regsC .rsi (by decide)).trans hsiC, (regsC .rdx (by decide)).trans hdxC,
    AttestWord.of_memLoad afterC.endpoint.refined.machine (solo_selected soloA) wordC (by decide) (by decide),
    fun x hlo => (frC x (.inr (by change 0x4479c8 + 8 ≤ x; omega))).trans (hbC.2.2 x)⟩

theorem exec_seg_to_call5 {a steps t h w}
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x402e8e) (hsp : a.regValue .rsp = 0x4479d0)
    (hal : (a.regValue .rax).setWidth 8 = 0xff)
    (tOut : t.RIP.toNat < 0x402e8e ∨ 0x402eab < t.RIP.toNat) :
    ∃ front call tail, steps = front ++ call :: tail ∧ (∃ i, call.decision = .run i) ∧ Control.selected call.before ∧
      call.before.RIP = 0x402eab ∧ call.after.RIP = 0x406520 ∧
      DispatcherPath call.after tail t ∧ Solo pid1 call.after ∧
      call.after.regValue .rsp = 0x4479c8 ∧ call.after.regValue .rbx = a.regValue .rbx ∧
      call.after.regValue .rdi = 0x447a50 ∧ call.after.regValue .rsi = 0x447ac8 ∧
      call.after.regValue .rdx = 65 ∧ AttestWord call.after 0x4479c8 0x402eb0 ∧
      (∀ x, 0x4479d0 ≤ x → Control.gateByte call.after x = Control.gateByte a x) := by
  let Base (s : KernelState) : Prop :=
    s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = a.regValue .rbx ∧ ∀ x, Control.gateByte s x = Control.gateByte a x
  let St : Fin 6 → KernelState → Prop
    | 0 => fun s => s.RIP = 0x402e8e ∧ Base s ∧ (s.regValue .rax).setWidth 8 = 0xff
    | 1 => fun s => s.RIP = 0x402e90 ∧ Base s ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true
    | 2 => fun s => s.RIP = 0x402e96 ∧ Base s
    | 3 => fun s => s.RIP = 0x402e9e ∧ Base s ∧ s.regValue .rdi = 0x447a50
    | 4 => fun s => s.RIP = 0x402ea6 ∧ Base s ∧ s.regValue .rdi = 0x447a50 ∧ s.regValue .rsi = 0x447ac8
    | 5 => fun s => s.RIP = 0x402eab ∧ Base s ∧ s.regValue .rdi = 0x447a50 ∧ s.regValue .rsi = 0x447ac8 ∧ s.regValue .rdx = 65
  have b_view {x y} (v : SameProcessView x y) (hb : Base x) : Base y :=
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    ⟨(rg .rsp).trans hb.1, (rg .rbx).trans hb.2.1, fun z => (gateByte_of_view v z).trans (hb.2.2 z)⟩
  have b_quiet {x y : KernelState} {cs : List Component} (ag : AgreesExcept cs x y)
      (same : ∀ z, Control.gateByte y z = Control.gateByte x z)
      (h4 : Component.reg 4 ∉ cs) (h3 : Component.reg 3 ∉ cs) (hb : Base x) : Base y :=
    ⟨(show y.regValue .rsp = x.regValue .rsp from ag.agree _ h4 rfl).trans hb.1,
     (show y.regValue .rbx = x.regValue .rbx from ag.agree _ h3 rfl).trans hb.2.1,
     fun z => (same z).trans (hb.2.2 z)⟩
  have hIdle : ∀ {x y}, SameProcessView x y → (∃ k, St k x) → ∃ k, St k y := by
    intro x y v ⟨k, hk⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    have fl : y.RFLAGS = x.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
    refine ⟨k, ?_⟩
    cases k using fin6_cases <;> simp only [St] at hk ⊢
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, by rw [rg]; exact hk.2.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, by rw [fl]; exact hk.2.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, b_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1, (rg _).trans hk.2.2.2.2⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → (∃ k, St k x) → x.RIP ≠ 0x402eab →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ ∃ k, St k y := by
    intro g x y i es g' m on _ ⟨k, hk⟩ hne step
    cases k using fin6_cases
    · obtain ⟨pc, hb, hal'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e8e m on pc step rfl
      have hzf : (StatusFlags.ofRFLAGS y.RFLAGS).ZF = true := by
        have z : (StatusFlags.ofRFLAGS y.RFLAGS).ZF =
            (cmpSpec ((x.regValue .rax).setWidth 8) ((0xff : BitVec 8).signExtend 8)).ZF := eff.flags.2.2.2.1
        rw [z, hal']; decide
      exact ⟨tbl, 1, eff.rip, b_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hzf⟩
    · obtain ⟨pc, hb, hzf⟩ := hk
      obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jcc32 5 0x2947) m on (by rw [pc]; decide)
        (by rw [pc]; decide) (by rw [pc]; exact encoder_jumps_ok.2.2.2.2.1) step
      have hrip' : y.RIP = 0x402e96 := by rw [dest, condHolds_5, hzf, pc]; decide
      exact ⟨by unfold KernelTables; rw [ext], 2, hrip',
        (reg_of_gpr gpr _).trans hb.1, (reg_of_gpr gpr _).trans hb.2.1,
        fun z => (gateByte_of_ext ext z).trans (hb.2.2 z)⟩
    · obtain ⟨pc, hb⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e96 m on pc step rfl
      have hdi : y.regValue .rdi = 0x447a50 := by
        have w : y.regValue .rdi = x.regValue .rsp + 0x80 := eff.writes
        rw [w, hb.1]; decide
      exact ⟨tbl, 3, eff.rip, b_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hdi⟩
    · obtain ⟨pc, hb, hdi⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402e9e m on pc step rfl
      have hsi : y.regValue .rsi = 0x447ac8 := by
        have w : y.regValue .rsi = x.regValue .rsp + 0xf8 := eff.writes
        rw [w, hb.1]; decide
      exact ⟨tbl, 4, eff.rip, b_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi, hsi⟩
    · obtain ⟨pc, hb, hdi, hsi⟩ := hk
      obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402ea6 m on pc step rfl
      exact ⟨tbl, 5, eff.rip, b_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans hsi,
        eff.writes.trans (by decide)⟩
    · exact (hne hk.1).elim
  have notEnd : ∀ s, (∃ k, St k s) → s.RIP ≠ t.RIP := by
    intro s ⟨k, hk⟩ eq
    rw [← eq] at tOut
    cases k using fin6_cases <;> (rw [hk.1] at tOut; exact absurd tOut (by decide))
  obtain ⟨front, call, tail, _, hcut, atC, ⟨i1, ran1⟩, pcC, _, _, pTail, ⟨k, hk⟩, soloC⟩ :=
    split_first_stop (stop := 0x402eab) (fun s => ∃ k, St k s) hIdle hStep path inv solo
      ⟨0, hrip, ⟨hsp, rfl, fun _ => rfl⟩, hal⟩ notEnd
  have hk5 : k = 5 := by cases k using fin6_cases <;> first | rfl | exact absurd (hk.1.symm.trans pcC) (by decide)
  subst hk5
  obtain ⟨_, hbC, hdiC, hsiC, hdxC⟩ := hk
  have inv1 : Invariant installed ((h ++ front) ++ call :: tail) t w := by simpa [hcut, List.append_assoc] using inv
  have stepC : Engine.step P call.before (.run i1) = .next call.after call.events := by
    have := (last_segment (e := call) inv1.reached).1; rwa [ran1] at this
  obtain ⟨tblC, ripC, spC, wordC, regsC, frC⟩ :=
    gate_call_direct_mem (target := 0x406520) atC.endpoint.refined.machine (solo_selected soloC)
      (by rw [pcC]; decide +kernel) (by rw [pcC]; decide +kernel) stepC (by rw [hbC.1]; decide)
  rw [hbC.1] at spC wordC frC
  rw [pcC] at wordC
  have soloA := soloC.of_tables tblC
  obtain ⟨_, afterC⟩ := attest_after_edge inv1
  exact ⟨front, call, tail, hcut, ⟨i1,ran1⟩, solo_selected soloC, pcC, ripC, pTail, soloA, spC.trans (by decide),
    (regsC .rbx (by decide)).trans hbC.2.1, (regsC .rdi (by decide)).trans hdiC,
    (regsC .rsi (by decide)).trans hsiC, (regsC .rdx (by decide)).trans hdxC,
    AttestWord.of_memLoad afterC.endpoint.refined.machine (solo_selected soloA) wordC (by decide) (by decide),
    fun x hlo => (frC x (.inr (by change 0x4479c8 + 8 ≤ x; omega))).trans (hbC.2.2 x)⟩

private theorem exec_final_check {a steps t h w}
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x402eb0) (hsp : a.regValue .rsp = 0x4479d0)
    (hal : (a.regValue .rax).setWidth 8 = 0xff)
    (noStop : ∀ e ∈ steps, ∀ k, e.decision = .run k → e.before.RIP ≠ 0x402eb8)
    (tRIP : t.RIP = 0x402eb8) :
    Solo pid1 t ∧ t.regValue .rsp = 0x4479d0 ∧ t.regValue .rbx = a.regValue .rbx ∧
      ∀ x, Control.gateByte t x = Control.gateByte a x := by
  let Base (s : KernelState) : Prop :=
    s.regValue .rsp = 0x4479d0 ∧ s.regValue .rbx = a.regValue .rbx ∧ ∀ x, Control.gateByte s x = Control.gateByte a x
  let St (s : KernelState) : Prop :=
    (s.RIP = 0x402eb0 ∧ Base s ∧ (s.regValue .rax).setWidth 8 = 0xff) ∨
    (s.RIP = 0x402eb2 ∧ Base s ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true) ∨
    (s.RIP = 0x402eb8 ∧ Base s)
  have b_view {x y} (v : SameProcessView x y) (hb : Base x) : Base y :=
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    ⟨(rg .rsp).trans hb.1, (rg .rbx).trans hb.2.1, fun z => (gateByte_of_view v z).trans (hb.2.2 z)⟩
  have hIdle : ∀ {x y}, SameProcessView x y → St x → St y := by
    intro x y v hx
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    have fl : y.RFLAGS = x.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
    rcases hx with ⟨pc, hb, hal'⟩ | ⟨pc, hb, hzf⟩ | ⟨pc, hb⟩
    · exact .inl ⟨rp.trans pc, b_view v hb, by rw [rg]; exact hal'⟩
    · exact .inr (.inl ⟨rp.trans pc, b_view v hb, by rw [fl]; exact hzf⟩)
    · exact .inr (.inr ⟨rp.trans pc, b_view v hb⟩)
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → St x → x.RIP ∉ ([0x402eb8] : List (BitVec 64)) →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ St y := by
    intro g x y i es g' m on _ hx hne step
    rcases hx with ⟨pc, hb, hal'⟩ | ⟨pc, hb, hzf⟩ | ⟨pc, _⟩
    · obtain ⟨tbl, eff, same⟩ := fast_step_quiet F4011a0P07.row402eb0 m on pc step rfl
      have hzf : (StatusFlags.ofRFLAGS y.RFLAGS).ZF = true := by
        have z : (StatusFlags.ofRFLAGS y.RFLAGS).ZF =
            (cmpSpec ((x.regValue .rax).setWidth 8) ((0xff : BitVec 8).signExtend 8)).ZF := eff.flags.2.2.2.1
        rw [z, hal']; decide
      exact ⟨tbl, .inr (.inl ⟨eff.rip,
        ⟨(show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans hb.1,
         (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans hb.2.1,
         fun z => (same z).trans (hb.2.2 z)⟩, hzf⟩)⟩
    · obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jcc32 5 0x2925) m on (by rw [pc]; decide)
        (by rw [pc]; decide) (by rw [pc]; exact encoder_jumps_ok.2.2.2.2.2) step
      have hrip' : y.RIP = 0x402eb8 := by rw [dest, condHolds_5, hzf, pc]; decide
      exact ⟨by unfold KernelTables; rw [ext], .inr (.inr ⟨hrip',
        (reg_of_gpr gpr _).trans hb.1, (reg_of_gpr gpr _).trans hb.2.1,
        fun z => (gateByte_of_ext ext z).trans (hb.2.2 z)⟩)⟩
    · exact (hne (by simp [pc])).elim
  obtain ⟨pt, soloT⟩ := solo_path (stops := [0x402eb8]) St hIdle hStep path inv solo
    (.inl ⟨hrip, ⟨hsp, rfl, fun _ => rfl⟩, hal⟩)
    (fun e he k hk hmem => noStop e he k hk (by simpa using hmem))
  rcases pt with ⟨pc, _⟩ | ⟨pc, _⟩ | ⟨_, hb⟩
  · exact absurd (pc.symm.trans tRIP) (by decide)
  · exact absurd (pc.symm.trans tRIP) (by decide)
  · exact ⟨soloT, hb.1, hb.2.1, hb.2.2⟩

/-! ## Step 8: Full assembly `exec_encoder_payload` (`0x402d7e → 0x402eb8`) -/

private theorem prefix_parts_ok :
    attestPrefix[14] = UInt8.ofNat (3 * 32 + 9) ∧
    (∀ j : Fin 9, attestPrefix[15 + j.val]'(by have := j.isLt; change 15 + j.val < 33; omega) = AttestText.userData.bytes[j.val]) ∧
    attestPrefix[24] = 0xf6 ∧
    attestPrefix[25] = UInt8.ofNat (3 * 32 + 5) ∧
    (∀ j : Fin 5, attestPrefix[26 + j.val]'(by have := j.isLt; change 26 + j.val < 33; omega) = AttestText.nonce.bytes[j.val]) ∧
    attestPrefix[31] = UInt8.ofNat (2 * 32 + 24) ∧
    attestPrefix[32] = UInt8.ofNat 32 ∧
    attestKeyHeader[0] = UInt8.ofNat (3 * 32 + 10) ∧
    (∀ j : Fin 10, attestKeyHeader[1 + j.val]'(by have := j.isLt; change 1 + j.val < 13; omega) = AttestText.publicKey.bytes[j.val]) ∧
    attestKeyHeader[11] = UInt8.ofNat (2 * 32 + 24) ∧
    attestKeyHeader[12] = UInt8.ofNat 65 := by
  decide +kernel

set_option maxHeartbeats 1600000 in
/-- Complete forward byte-exact proof of the ATTEST CBOR encoder (`0x402d7e → 0x402eb8`):
starting at `0x402d7e` with `Solo pid1`, `rsp = 0x4479d0`, `rbx = 0x44e040`, `nonce` at `0x4510c0`,
and `pk` at `0x447ac8`, the first arrival at `0x402eb8` has length word `143` at `0x447a60`,
`rbx = 0x44e040`, and the exact 143-byte CBOR `Attestation` payload in `0x447bb0..+143`. -/
theorem exec_encoder_payload {a steps t h w} {nonce pk : ByteArray}
    (nsize : nonce.size = 32) (ksize : pk.size = 65)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x402d7e) (hsp : a.regValue .rsp = 0x4479d0) (hbx : a.regValue .rbx = 0x44e040)
    (hnonce : ∀ j : Fin nonce.size, Control.gateByte a (0x4510c0 + j.val) = some nonce[j.val])
    (hpk : ∀ j : Fin pk.size, Control.gateByte a (0x447ac8 + j.val) = some pk[j.val])
    (first : ∀ e ∈ steps, ∀ k, e.decision = .run k → e.before.RIP ≠ 0x402eb8)
    (tRIP : t.RIP = 0x402eb8) :
    Solo pid1 t ∧ t.regValue .rsp = 0x4479d0 ∧ t.regValue .rbx = 0x44e040 ∧
      memLoad t.external 0x447a60 64 = 143 ∧
      (∀ j : Fin attestPrefix.length, Control.gateByte t (0x447bb0 + j.val) = some attestPrefix[j.val]) ∧
      (∀ j : Fin nonce.size, Control.gateByte t (0x447bd1 + j.val) = some nonce[j.val]) ∧
      (∀ j : Fin attestKeyHeader.length, Control.gateByte t (0x447bf1 + j.val) = some attestKeyHeader[j.val]) ∧
      (∀ j : Fin pk.size, Control.gateByte t (0x447bfe + j.val) = some pk[j.val]) := by
  have tstr_out : t.RIP.toNat < 0x4063b0 ∨ 0x40681e < t.RIP.toNat := by rw [tRIP]; decide
  -- 1. memset (0x402d7e → 0x402d96)
  obtain ⟨f1, r1, tail1, hcut1, _, rip1, p1, solo1, sp1, bx1, r14_1, fr1⟩ :=
    exec_memset_attest path inv solo hrip hsp (by rw [tRIP]; decide)
  have inv1 : Invariant installed ((h ++ f1 ++ [r1]) ++ tail1) t w := by simpa [hcut1, List.append_assoc] using inv
  -- 2. descriptor init + 14B prefix + call tstr (0x402d96 → 0x4063b0)
  obtain ⟨f2, c1, tail2, hcut2, _, _, _, rip2, p2, solo2, sp2, bx2, di2, si2, dx2, ptr2, cap2, cur2, ret2, pref2, fr2⟩ :=
    exec_init_hdr_to_call1 p1 inv1 solo1 rip1 sp1 r14_1 (by rw [tRIP]; decide)
  have inv2 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1]) ++ tail2) t w := by
    simpa [hcut2, List.append_assoc] using inv1
  have inv2_after : Invariant installed ((h ++ f1 ++ [r1] ++ f2) ++ c1 :: tail2) t w := by
    simpa [List.append_assoc] using inv2
  obtain ⟨_, atC1⟩ := attest_after_edge inv2_after
  -- 3. tstr("user_data", 9) len 14 → 24
  obtain ⟨f3, r3, tail3, hcut3, _, rip3, p3, solo3, sp3, bx3, al3, ptr3, cap3, cur3, hdr3, copy3, fr3⟩ :=
    exec_tstr (src := 0x40724f) (count := 9) (len := 14) (by decide) (by decide) (.inr (by decide))
      (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.1 p2 inv2 solo2 rip2 sp2 di2 si2 dx2
      ptr2 cap2 cur2 ret2 tstr_out
  have inv3 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3]) ++ tail3) t w := by
    simpa [hcut3, List.append_assoc] using inv2
  -- 4. null byte 0xf6 + len 24 → 25 + call tstr (0x402dfe → 0x4063b0)
  obtain ⟨f4, c2, tail4, hcut4, _, _, _, rip4, p4, solo4, sp4, bx4, di4, si4, dx4, ptr4, cap4, cur4, ret4, null4, fr4⟩ :=
    exec_null_to_call2 p3 inv3 solo3 rip3 sp3 al3 ptr3 cap3 cur3 (by rw [tRIP]; decide)
  have inv4 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2]) ++ tail4) t w := by
    simpa [hcut4, List.append_assoc] using inv3
  have inv4_after : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4) ++ c2 :: tail4) t w := by
    simpa [List.append_assoc] using inv4
  obtain ⟨_, atC2⟩ := attest_after_edge inv4_after
  -- 5. tstr("nonce", 5) len 25 → 31
  obtain ⟨f5, r5, tail5, hcut5, _, rip5, p5, solo5, sp5, bx5, al5, ptr5, cap5, cur5, hdr5, copy5, fr5⟩ :=
    exec_tstr (src := 0x407258) (count := 5) (len := 25) (by decide) (by decide) (.inr (by decide))
      (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.2.1 p4 inv4 solo4 rip4 sp4 di4 si4 dx4
      ptr4 cap4 cur4 ret4 tstr_out
  have inv5 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5]) ++ tail5) t w := by
    simpa [hcut5, List.append_assoc] using inv4
  -- 6. setup nonce bstr (0x402e4c → 0x406520)
  have bx5' : r5.after.regValue .rbx = 0x44e040 := bx5.trans (bx4.trans (bx3.trans (bx2.trans (bx1.trans hbx))))
  obtain ⟨f6, c3, tail6, hcut6, _, _, _, rip6, p6, solo6, sp6, bx6, di6, si6, dx6, ret6, fr6⟩ :=
    exec_seg_to_call3 p5 inv5 solo5 rip5 sp5 bx5' al5 (by rw [tRIP]; decide)
  have inv6 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3]) ++ tail6) t w := by
    simpa [hcut6, List.append_assoc] using inv5
  have ptr6 : AttestWord c3.after 0x447a50 0x447bb0 := fun j hj => (fr6 _ (by omega)).trans (ptr5 j hj)
  have cap6 : AttestWord c3.after 0x447a58 0xa0 := fun j hj => (fr6 _ (by omega)).trans (cap5 j hj)
  have cur6 : AttestWord c3.after 0x447a60 (BitVec.ofNat 64 31) := fun j hj => (fr6 _ (by omega)).trans (cur5 j hj)
  -- 7. bstr(nonce, 32) len 31 → 65
  obtain ⟨f7, r7, tail7, hcut7, _, rip7, p7, solo7, sp7, bx7, al7, ptr7, cap7, cur7, hdr7a, hdr7b, copy7, fr7⟩ :=
    exec_bstr (src := 0x4510c0) (count := 32) (len := 31) (by decide) (by decide) (by decide) (.inl (by decide))
      (.inr (by decide)) (.inr (by decide)) attest_memcpy_specs.2.2.1 p6 inv6 solo6 rip6 sp6 di6 si6 dx6
      ptr6 cap6 cur6 ret6 tstr_out
  have inv7 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++ f7 ++ [r7]) ++ tail7) t w := by
    simpa [hcut7, List.append_assoc] using inv6
  -- 8. setup public_key tstr (0x402e6d → 0x4063b0)
  obtain ⟨f8, c4, tail8, hcut8, _, _, _, rip8, p8, solo8, sp8, bx8, di8, si8, dx8, ret8, fr8⟩ :=
    exec_seg_to_call4 p7 inv7 solo7 rip7 sp7 al7 (by rw [tRIP]; decide)
  have inv8 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++ f7 ++ [r7] ++ f8 ++ [c4]) ++ tail8) t w := by
    simpa [hcut8, List.append_assoc] using inv7
  have inv8_after : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++ f7 ++ [r7] ++ f8) ++ c4 :: tail8) t w := by
    simpa [List.append_assoc] using inv8
  obtain ⟨_, atC4⟩ := attest_after_edge inv8_after
  have ptr8 : AttestWord c4.after 0x447a50 0x447bb0 := fun j hj => (fr8 _ (by omega)).trans (ptr7 j hj)
  have cap8 : AttestWord c4.after 0x447a58 0xa0 := fun j hj => (fr8 _ (by omega)).trans (cap7 j hj)
  have cur8 : AttestWord c4.after 0x447a60 (BitVec.ofNat 64 65) := fun j hj => (fr8 _ (by omega)).trans (cur7 j hj)
  -- 9. tstr("public_key", 10) len 65 → 76
  obtain ⟨f9, r9, tail9, hcut9, _, rip9, p9, solo9, sp9, bx9, al9, ptr9, cap9, cur9, hdr9, copy9, fr9⟩ :=
    exec_tstr (src := 0x40725d) (count := 10) (len := 65) (by decide) (by decide) (.inr (by decide))
      (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.2.2.2.1 p8 inv8 solo8 rip8 sp8 di8 si8 dx8
      ptr8 cap8 cur8 ret8 tstr_out
  have inv9 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++ f7 ++ [r7] ++ f8 ++ [c4] ++ f9 ++ [r9]) ++ tail9) t w := by
    simpa [hcut9, List.append_assoc] using inv8
  -- 10. setup pk bstr (0x402e8e → 0x406520)
  obtain ⟨f10, c5, tail10, hcut10, _, _, _, rip10, p10, solo10, sp10, bx10, di10, si10, dx10, ret10, fr10⟩ :=
    exec_seg_to_call5 p9 inv9 solo9 rip9 sp9 al9 (by rw [tRIP]; decide)
  have inv10 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++ f7 ++ [r7] ++ f8 ++ [c4] ++ f9 ++ [r9] ++ f10 ++ [c5]) ++ tail10) t w := by
    simpa [hcut10, List.append_assoc] using inv9
  have ptr10 : AttestWord c5.after 0x447a50 0x447bb0 := fun j hj => (fr10 _ (by omega)).trans (ptr9 j hj)
  have cap10 : AttestWord c5.after 0x447a58 0xa0 := fun j hj => (fr10 _ (by omega)).trans (cap9 j hj)
  have cur10 : AttestWord c5.after 0x447a60 (BitVec.ofNat 64 76) := fun j hj => (fr10 _ (by omega)).trans (cur9 j hj)
  -- 11. bstr(pk, 65) len 76 → 143
  obtain ⟨f11, r11, tail11, hcut11, _, rip11, p11, solo11, sp11, bx11, al11, _, _, cur11, hdr11a, hdr11b, copy11, fr11⟩ :=
    exec_bstr (src := 0x447ac8) (count := 65) (len := 76) (by decide) (by decide) (by decide) (.inl (by decide))
      (.inr (by decide)) (.inl (by decide)) attest_memcpy_specs.2.2.2.2 p10 inv10 solo10 rip10 sp10 di10 si10 dx10
      ptr10 cap10 cur10 ret10 tstr_out
  have inv11 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++ f7 ++ [r7] ++ f8 ++ [c4] ++ f9 ++ [r9] ++ f10 ++ [c5] ++ f11 ++ [r11]) ++ tail11) t w := by
    simpa [hcut11, List.append_assoc] using inv10
  -- 12. final check 0x402eb0 → 0x402eb8
  have hsteps : steps = (f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++
      f7 ++ [r7] ++ f8 ++ [c4] ++ f9 ++ [r9] ++ f10 ++ [c5] ++ f11 ++ [r11]) ++ tail11 := by
    simp [hcut1, hcut2, hcut3, hcut4, hcut5, hcut6, hcut7, hcut8, hcut9, hcut10, hcut11, List.append_assoc]
  have noStop11 : ∀ e ∈ tail11, ∀ k, e.decision = .run k → e.before.RIP ≠ 0x402eb8 :=
    fun e he k hk => first e (by rw [hsteps]; exact List.mem_append_right _ he) k hk
  obtain ⟨soloT, spT, bxT, frT⟩ := exec_final_check p11 inv11 solo11 rip11 sp11 al11 noStop11 tRIP
  have bxFin : t.regValue .rbx = 0x44e040 := bxT.trans (bx11.trans (bx10.trans (bx9.trans (bx8.trans (bx7.trans bx6)))))
  have curT : AttestWord t 0x447a60 143 := fun j hj => (frT _).trans (cur11 j hj)
  have hlen143 : memLoad t.external 0x447a60 64 = 143 :=
    AttestWord.memLoad_eq inv.endpoint.refined.machine (solo_selected soloT) (a := 0x447a60) curT (by decide) (by decide)
  -- Helper: preserve any buffer byte written before step 11 (`x < 0x447bfe`) through steps 10..12
  have keepFrom9 (x : Nat) (hlo : 0x447bb0 ≤ x) (hhi : x < 0x447bfc) {v : UInt8}
      (hv : Control.gateByte r9.after x = some v) : Control.gateByte t x = some v := by
    rw [frT]
    apply fr11 x (by omega) (.inr (by omega)) (.inl (by omega)) v
    rw [fr10 x (by omega)]; exact hv
  have keepFrom7 (x : Nat) (hlo : 0x447bb0 ≤ x) (hhi : x < 0x447bf1) {v : UInt8}
      (hv : Control.gateByte r7.after x = some v) : Control.gateByte t x = some v := by
    apply keepFrom9 x hlo (by omega)
    apply fr9 x (by omega) (.inr (by omega)) (.inl (by omega)) v
    rw [fr8 x (by omega)]; exact hv
  have keepFrom5 (x : Nat) (hlo : 0x447bb0 ≤ x) (hhi : x < 0x447bcf) {v : UInt8}
      (hv : Control.gateByte r5.after x = some v) : Control.gateByte t x = some v := by
    apply keepFrom7 x hlo (by omega)
    apply fr7 x (by omega) (.inr (by omega)) (.inl (by omega)) v
    rw [fr6 x (by omega)]; exact hv
  have keepFrom3 (x : Nat) (hlo : 0x447bb0 ≤ x) (hhi : x < 0x447bc8) {v : UInt8}
      (hv : Control.gateByte r3.after x = some v) : Control.gateByte t x = some v := by
    apply keepFrom5 x hlo (by omega)
    apply fr5 x (by omega) (.inr (by omega)) (.inl (by omega)) v
    rw [fr4 x (by omega) (.inr (by omega)) (by omega)]; exact hv
  refine ⟨soloT, spT, bxFin, hlen143, ?_, ?_, ?_, ?_⟩
  · -- 33 bytes of `attestPrefix` at `0x447bb0..+33`
    intro j
    have hj : j.val < 33 := j.isLt
    by_cases h14 : j.val < 14
    · apply keepFrom3 (0x447bb0 + j.val) (by omega) (by omega)
      apply fr3 (0x447bb0 + j.val) (by omega) (.inr (by omega)) (.inl (by omega))
      exact pref2 ⟨j.val, h14⟩
    · by_cases h15 : j.val = 14
      · have hjeq : j = ⟨14, by decide⟩ := Fin.ext h15; subst hjeq
        rw [show attestPrefix[14] = UInt8.ofNat (3 * 32 + 9) from prefix_parts_ok.1]
        exact keepFrom3 (0x447bb0 + 14) (by omega) (by omega) hdr3
      · by_cases h24 : j.val < 24
        · have hsrc := attest_text_source atC1.endpoint.refined.machine (solo_selected solo2) .userData
            ⟨j.val - 15, by change j.val - 15 < 9; omega⟩
          have hcp := copy3 ⟨j.val - 15, by omega⟩ _ hsrc
          have had : 0x447bb0 + 14 + 1 + (j.val - 15) = 0x447bb0 + j.val := by omega
          have hbt := prefix_parts_ok.2.1 ⟨j.val - 15, by omega⟩
          have hval : attestPrefix[15 + (j.val - 15)]'(by change 15 + (j.val - 15) < 33; omega) =
              attestPrefix[j.val]'j.isLt := by congr 1; omega
          rw [had] at hcp
          exact (keepFrom3 (0x447bb0 + j.val) (by omega) (by omega) hcp).trans (congrArg some (hbt.symm.trans hval))
        · by_cases h24eq : j.val = 24
          · have hjeq : j = ⟨24, by decide⟩ := Fin.ext h24eq; subst hjeq
            rw [show attestPrefix[24] = 0xf6 from prefix_parts_ok.2.2.1]
            apply keepFrom5 (0x447bb0 + 24) (by omega) (by omega)
            apply fr5 (0x447bb0 + 24) (by omega) (.inr (by omega)) (.inl (by omega))
            exact null4
          · by_cases h25eq : j.val = 25
            · have hjeq : j = ⟨25, by decide⟩ := Fin.ext h25eq; subst hjeq
              rw [show attestPrefix[25] = UInt8.ofNat (3 * 32 + 5) from prefix_parts_ok.2.2.2.1]
              exact keepFrom5 (0x447bb0 + 25) (by omega) (by omega) hdr5
            · by_cases h31 : j.val < 31
              · have hsrc := attest_text_source atC2.endpoint.refined.machine (solo_selected solo4) .nonce
                  ⟨j.val - 26, by change j.val - 26 < 5; omega⟩
                have hcp := copy5 ⟨j.val - 26, by omega⟩ _ hsrc
                have had : 0x447bb0 + 25 + 1 + (j.val - 26) = 0x447bb0 + j.val := by omega
                have hbt := prefix_parts_ok.2.2.2.2.1 ⟨j.val - 26, by omega⟩
                have hval : attestPrefix[26 + (j.val - 26)]'(by change 26 + (j.val - 26) < 33; omega) =
                    attestPrefix[j.val]'j.isLt := by congr 1; omega
                rw [had] at hcp
                exact (keepFrom5 (0x447bb0 + j.val) (by omega) (by omega) hcp).trans (congrArg some (hbt.symm.trans hval))
              · by_cases h31eq : j.val = 31
                · have hjeq : j = ⟨31, by decide⟩ := Fin.ext h31eq; subst hjeq
                  rw [show attestPrefix[31] = UInt8.ofNat (2 * 32 + 24) from prefix_parts_ok.2.2.2.2.2.1]
                  exact keepFrom7 (0x447bb0 + 31) (by omega) (by omega) hdr7a
                · have hjeq : j = ⟨32, by decide⟩ := Fin.ext (by have hl : attestPrefix.length = 33 := rfl; have hj := j.isLt; show j.val = 32; omega); subst hjeq
                  rw [show attestPrefix[32] = UInt8.ofNat 32 from prefix_parts_ok.2.2.2.2.2.2.1]
                  exact keepFrom7 (0x447bb0 + 31 + 1) (by omega) (by omega) hdr7b
  · -- 32 bytes of `nonce` at `0x447bd1..+32`
    intro j
    have hj : j.val < 32 := by omega
    apply keepFrom7 (0x447bd1 + j.val) (by omega) (by omega)
    have hcp := copy7 ⟨j.val, hj⟩ nonce[j.val] (by
      rw [fr6 _ (by omega)]
      apply fr5 _ (by omega) (.inr (by omega)) (.inr (by omega))
      rw [fr4 _ (by omega) (.inr (by omega)) (by omega)]
      apply fr3 _ (by omega) (.inr (by omega)) (.inr (by omega))
      rw [fr2 _ (by omega) (.inr (by omega)) (.inr (by omega)), fr1 _ (by omega) (.inr (by omega))]
      exact hnonce j)
    simpa only [show 0x447bb0 + 31 + 2 + j.val = 0x447bd1 + j.val by omega] using hcp
  · -- 13 bytes of `attestKeyHeader` at `0x447bf1..+13`
    intro j
    have hj : j.val < 13 := j.isLt
    by_cases h0 : j.val = 0
    · have hjeq : j = ⟨0, by decide⟩ := Fin.ext h0; subst hjeq
      rw [show attestKeyHeader[0] = UInt8.ofNat (3 * 32 + 10) from prefix_parts_ok.2.2.2.2.2.2.2.1]
      exact keepFrom9 (0x447bb0 + 65) (by omega) (by omega) hdr9
    · by_cases h11 : j.val < 11
      · have hsrc := attest_text_source atC4.endpoint.refined.machine (solo_selected solo8) .publicKey
          ⟨j.val - 1, by change j.val - 1 < 10; omega⟩
        have hcp := copy9 ⟨j.val - 1, by omega⟩ _ hsrc
        have had : 0x447bb0 + 65 + 1 + (j.val - 1) = 0x447bf1 + j.val := by omega
        have hbt := prefix_parts_ok.2.2.2.2.2.2.2.2.1 ⟨j.val - 1, by omega⟩
        have hval : attestKeyHeader[1 + (j.val - 1)]'(by change 1 + (j.val - 1) < 13; omega) =
            attestKeyHeader[j.val]'j.isLt := by congr 1; omega
        rw [had] at hcp
        exact (keepFrom9 (0x447bf1 + j.val) (by omega) (by omega) hcp).trans (congrArg some (hbt.symm.trans hval))
      · by_cases h11eq : j.val = 11
        · have hjeq : j = ⟨11, by decide⟩ := Fin.ext h11eq; subst hjeq
          rw [show attestKeyHeader[11] = UInt8.ofNat (2 * 32 + 24) from prefix_parts_ok.2.2.2.2.2.2.2.2.2.1, frT]
          exact hdr11a
        · have hjeq : j = ⟨12, by decide⟩ := Fin.ext (by have hl : attestKeyHeader.length = 13 := rfl; have hj := j.isLt; show j.val = 12; omega); subst hjeq
          rw [show attestKeyHeader[12] = UInt8.ofNat 65 from prefix_parts_ok.2.2.2.2.2.2.2.2.2.2, frT]
          exact hdr11b
  · -- 65 bytes of `pk` at `0x447bfe..+65`
    intro j
    have hj : j.val < 65 := by omega
    rw [frT]
    have hcp := copy11 ⟨j.val, hj⟩ pk[j.val] (by
      rw [fr10 _ (by omega)]
      apply fr9 _ (by omega) (.inr (by omega)) (.inl (by omega))
      rw [fr8 _ (by omega)]
      apply fr7 _ (by omega) (.inr (by omega)) (.inl (by omega))
      rw [fr6 _ (by omega)]
      apply fr5 _ (by omega) (.inr (by omega)) (.inl (by omega))
      rw [fr4 _ (by omega) (.inr (by omega)) (by omega)]
      apply fr3 _ (by omega) (.inr (by omega)) (.inl (by omega))
      rw [fr2 _ (by omega) (.inr (by omega)) (.inl (by omega)), fr1 _ (by omega) (.inl (by omega))]
      exact hpk j)
    simpa only [show 0x447bb0 + 76 + 2 + j.val = 0x447bfe + j.val by omega] using hcp

private theorem encoderTail {h steps front rest : List Edge} {e : Edge} {t w}
    (inv : Invariant installed (h ++ steps) t w) (cut : steps = front ++ e :: rest) :
    Invariant installed ((h ++ front ++ [e]) ++ rest) t w := by
  simpa [cut, List.append_assoc] using inv

/-- The measured encoder leaves the stack bytes between its descriptor and its output buffer
intact, including the fd at RSP + 0xc8. The input bytes may have any values. -/
theorem exec_encoder_stack_byte {a steps t h w} (path : DispatcherPath a steps t)
    (inv : Invariant installed (h ++ steps) t w) (solo : Solo pid1 a)
    (hrip : a.RIP = 0x402d7e) (hsp : a.regValue .rsp = 0x4479d0)
    (hbx : a.regValue .rbx = 0x44e040)
    (first : ∀ e ∈ steps, ∀ k, e.decision = .run k → e.before.RIP ≠ 0x402eb8)
    (tRIP : t.RIP = 0x402eb8) {x : Nat} (lo : 0x447a68 ≤ x) (hi : x < 0x447bb0)
    {v : UInt8} (old : Control.gateByte a x = some v) : Solo pid1 t ∧ Control.gateByte t x = some v := by
  have tstr_out : t.RIP.toNat < 0x4063b0 ∨ 0x40681e < t.RIP.toNat := by rw [tRIP]; decide
  -- 1. memset (0x402d7e → 0x402d96)
  obtain ⟨f1, r1, tail1, hcut1, _, rip1, p1, solo1, sp1, bx1, r14_1, fr1⟩ :=
    exec_memset_attest path inv solo hrip hsp (by rw [tRIP]; decide)
  have inv1 := encoderTail inv hcut1
  -- 2. descriptor init + 14B prefix + call tstr (0x402d96 → 0x4063b0)
  obtain ⟨f2, c1, tail2, hcut2, _, _, _, rip2, p2, solo2, sp2, bx2, di2, si2, dx2, ptr2, cap2, cur2, ret2, pref2, fr2⟩ :=
    exec_init_hdr_to_call1 p1 inv1 solo1 rip1 sp1 r14_1 (by rw [tRIP]; decide)
  have inv2 := encoderTail inv1 hcut2
  -- 3. tstr("user_data", 9) len 14 → 24
  obtain ⟨f3, r3, tail3, hcut3, _, rip3, p3, solo3, sp3, bx3, al3, ptr3, cap3, cur3, hdr3, copy3, fr3⟩ :=
    exec_tstr (src := 0x40724f) (count := 9) (len := 14) (by decide) (by decide) (.inr (by decide))
      (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.1 p2 inv2 solo2 rip2 sp2 di2 si2 dx2
      ptr2 cap2 cur2 ret2 tstr_out
  have inv3 := encoderTail inv2 hcut3
  -- 4. null byte 0xf6 + len 24 → 25 + call tstr (0x402dfe → 0x4063b0)
  obtain ⟨f4, c2, tail4, hcut4, _, _, _, rip4, p4, solo4, sp4, bx4, di4, si4, dx4, ptr4, cap4, cur4, ret4, null4, fr4⟩ :=
    exec_null_to_call2 p3 inv3 solo3 rip3 sp3 al3 ptr3 cap3 cur3 (by rw [tRIP]; decide)
  have inv4 := encoderTail inv3 hcut4
  -- 5. tstr("nonce", 5) len 25 → 31
  obtain ⟨f5, r5, tail5, hcut5, _, rip5, p5, solo5, sp5, bx5, al5, ptr5, cap5, cur5, hdr5, copy5, fr5⟩ :=
    exec_tstr (src := 0x407258) (count := 5) (len := 25) (by decide) (by decide) (.inr (by decide))
      (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.2.1 p4 inv4 solo4 rip4 sp4 di4 si4 dx4
      ptr4 cap4 cur4 ret4 tstr_out
  have inv5 := encoderTail inv4 hcut5
  -- 6. setup nonce bstr (0x402e4c → 0x406520)
  have bx5' : r5.after.regValue .rbx = 0x44e040 := bx5.trans (bx4.trans (bx3.trans (bx2.trans (bx1.trans hbx))))
  obtain ⟨f6, c3, tail6, hcut6, _, _, _, rip6, p6, solo6, sp6, bx6, di6, si6, dx6, ret6, fr6⟩ :=
    exec_seg_to_call3 p5 inv5 solo5 rip5 sp5 bx5' al5 (by rw [tRIP]; decide)
  have inv6 := encoderTail inv5 hcut6
  have ptr6 : AttestWord c3.after 0x447a50 0x447bb0 := fun j hj => (fr6 _ (by omega)).trans (ptr5 j hj)
  have cap6 : AttestWord c3.after 0x447a58 0xa0 := fun j hj => (fr6 _ (by omega)).trans (cap5 j hj)
  have cur6 : AttestWord c3.after 0x447a60 (BitVec.ofNat 64 31) := fun j hj => (fr6 _ (by omega)).trans (cur5 j hj)
  -- 7. bstr(nonce, 32) len 31 → 65
  obtain ⟨f7, r7, tail7, hcut7, _, rip7, p7, solo7, sp7, bx7, al7, ptr7, cap7, cur7, hdr7a, hdr7b, copy7, fr7⟩ :=
    exec_bstr (src := 0x4510c0) (count := 32) (len := 31) (by decide) (by decide) (by decide) (.inl (by decide))
      (.inr (by decide)) (.inr (by decide)) attest_memcpy_specs.2.2.1 p6 inv6 solo6 rip6 sp6 di6 si6 dx6
      ptr6 cap6 cur6 ret6 tstr_out
  have inv7 := encoderTail inv6 hcut7
  -- 8. setup public_key tstr (0x402e6d → 0x4063b0)
  obtain ⟨f8, c4, tail8, hcut8, _, _, _, rip8, p8, solo8, sp8, bx8, di8, si8, dx8, ret8, fr8⟩ :=
    exec_seg_to_call4 p7 inv7 solo7 rip7 sp7 al7 (by rw [tRIP]; decide)
  have inv8 := encoderTail inv7 hcut8
  have inv8_after : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++ f7 ++ [r7] ++ f8) ++ c4 :: tail8) t w := by
    simpa [List.append_assoc] using inv8
  obtain ⟨_, atC4⟩ := attest_after_edge inv8_after
  have ptr8 : AttestWord c4.after 0x447a50 0x447bb0 := fun j hj => (fr8 _ (by omega)).trans (ptr7 j hj)
  have cap8 : AttestWord c4.after 0x447a58 0xa0 := fun j hj => (fr8 _ (by omega)).trans (cap7 j hj)
  have cur8 : AttestWord c4.after 0x447a60 (BitVec.ofNat 64 65) := fun j hj => (fr8 _ (by omega)).trans (cur7 j hj)
  -- 9. tstr("public_key", 10) len 65 → 76
  obtain ⟨f9, r9, tail9, hcut9, _, rip9, p9, solo9, sp9, bx9, al9, ptr9, cap9, cur9, hdr9, copy9, fr9⟩ :=
    exec_tstr (src := 0x40725d) (count := 10) (len := 65) (by decide) (by decide) (.inr (by decide))
      (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.2.2.2.1 p8 inv8 solo8 rip8 sp8 di8 si8 dx8
      ptr8 cap8 cur8 ret8 tstr_out
  have inv9 := encoderTail inv8 hcut9
  -- 10. setup pk bstr (0x402e8e → 0x406520)
  obtain ⟨f10, c5, tail10, hcut10, _, _, _, rip10, p10, solo10, sp10, bx10, di10, si10, dx10, ret10, fr10⟩ :=
    exec_seg_to_call5 p9 inv9 solo9 rip9 sp9 al9 (by rw [tRIP]; decide)
  have inv10 := encoderTail inv9 hcut10
  have ptr10 : AttestWord c5.after 0x447a50 0x447bb0 := fun j hj => (fr10 _ (by omega)).trans (ptr9 j hj)
  have cap10 : AttestWord c5.after 0x447a58 0xa0 := fun j hj => (fr10 _ (by omega)).trans (cap9 j hj)
  have cur10 : AttestWord c5.after 0x447a60 (BitVec.ofNat 64 76) := fun j hj => (fr10 _ (by omega)).trans (cur9 j hj)
  -- 11. bstr(pk, 65) len 76 → 143
  obtain ⟨f11, r11, tail11, hcut11, _, rip11, p11, solo11, sp11, bx11, al11, _, _, cur11, hdr11a, hdr11b, copy11, fr11⟩ :=
    exec_bstr (src := 0x447ac8) (count := 65) (len := 76) (by decide) (by decide) (by decide) (.inl (by decide))
      (.inr (by decide)) (.inl (by decide)) attest_memcpy_specs.2.2.2.2 p10 inv10 solo10 rip10 sp10 di10 si10 dx10
      ptr10 cap10 cur10 ret10 tstr_out
  have inv11 := encoderTail inv10 hcut11
  -- 12. final check 0x402eb0 → 0x402eb8
  have hsteps : steps = (f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++
      f7 ++ [r7] ++ f8 ++ [c4] ++ f9 ++ [r9] ++ f10 ++ [c5] ++ f11 ++ [r11]) ++ tail11 := by
    simp [hcut1, hcut2, hcut3, hcut4, hcut5, hcut6, hcut7, hcut8, hcut9, hcut10, hcut11, List.append_assoc]
  have noStop11 : ∀ e ∈ tail11, ∀ k, e.decision = .run k → e.before.RIP ≠ 0x402eb8 :=
    fun e he k hk => first e (by rw [hsteps]; exact List.mem_append_right _ he) k hk
  obtain ⟨soloT, spT, bxT, frT⟩ := exec_final_check p11 inv11 solo11 rip11 sp11 al11 noStop11 tRIP
  refine ⟨soloT,?_⟩
  rw [frT]
  apply fr11 x (by omega) (.inr (by omega)) (.inl (by omega))
  rw [fr10 x (by omega)]
  apply fr9 x (by omega) (.inr (by omega)) (.inl (by omega))
  rw [fr8 x (by omega)]
  apply fr7 x (by omega) (.inr (by omega)) (.inl (by omega))
  rw [fr6 x (by omega)]
  apply fr5 x (by omega) (.inr (by omega)) (.inl (by omega))
  rw [fr4 x (by omega) (.inr (by omega)) (by omega)]
  apply fr3 x (by omega) (.inr (by omega)) (.inl (by omega))
  rw [fr2 x (by omega) (.inr (by omega)) (.inl (by omega)), fr1 x (by omega) (.inl (by omega))]
  exact old

end ProvableZdr.Gate.Proof.AttestEnc
