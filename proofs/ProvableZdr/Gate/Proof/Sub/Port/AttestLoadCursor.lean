import ProvableZdr.Gate.Proof.Sub.Port.AttestBackWalk
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderPayload
import ProvableZdr.Gate.Proof.Skeleton.Pid1Frames
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Contracts.CallSetup.SwitchBoundsMachine

/-! # The ATTEST length word is 143 at the encoder's length load 0x402eb8

Proves `attest_load_143` from the carried gate facts:
- RSP = 0x4479d0 at 0x402d7e: PID 1's RSP bounds (`inv.extra.pid1Frames`, `rspIn 0x402d7e`);
- RBX = 0x44e040 at 0x402d7e: the named premise `SessionAtEncoder`
  (`Sub.Kept.Session.rbx_session` on the span 0x402bdf–0x4030d6);
- coverage, switch bounds and frame premises: the standard gate suppliers.

`attest_load_143`: at a selected state at 0x402eb8 (no step needed),
1. the way back (`attest_back_to_encoder`) gives an earlier selected state `a` at 0x402d7e and the
   path from `a`, with no PID-1 run at 0x402eb8 in it;
2. at `a`: `Solo pid1` (outside `ChildWindow`), RSP, RBX, and readable nonce/key bytes (BSS);
3. AT4's `exec_encoder_payload` applies to the whole path: an earlier `.run` edge at 0x402eb8 would,
   by the same theorem on its prefix, be PID 1's own run there, which step 1 excludes. -/

namespace ProvableZdr.Gate.Proof.AttestWalk
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup CryptoBridge Receive Contracts.Wire X86 X86Proofs

/-- AT4's forward theorem, its exact statement. -/
def ExecEncoderPayload : Prop :=
  ∀ {a : KernelState} {steps : List Edge} {t : KernelState} {h : List Edge} {w : Cursor}
    {nonce pk : ByteArray},
    nonce.size = 32 → pk.size = 65 → DispatcherPath a steps t → Invariant installed (h ++ steps) t w →
    Solo pid1 a → a.RIP = 0x402d7e → a.regValue .rsp = 0x4479d0 → a.regValue .rbx = 0x44e040 →
    (∀ j : Fin nonce.size, Control.gateByte a (0x4510c0 + j.val) = some nonce[j.val]) →
    (∀ j : Fin pk.size, Control.gateByte a (0x447ac8 + j.val) = some pk[j.val]) →
    (∀ e ∈ steps, ∀ k, e.decision = .run k → e.before.RIP ≠ 0x402eb8) → t.RIP = 0x402eb8 →
    Solo pid1 t ∧ t.regValue .rsp = 0x4479d0 ∧ t.regValue .rbx = 0x44e040 ∧
      memLoad t.external 0x447a60 64 = 143 ∧
      (∀ j : Fin attestPrefix.length, Control.gateByte t (0x447bb0 + j.val) = some attestPrefix[j.val]) ∧
      (∀ j : Fin nonce.size, Control.gateByte t (0x447bd1 + j.val) = some nonce[j.val]) ∧
      (∀ j : Fin attestKeyHeader.length, Control.gateByte t (0x447bf1 + j.val) = some attestKeyHeader[j.val]) ∧
      (∀ j : Fin pk.size, Control.gateByte t (0x447bfe + j.val) = some pk[j.val])

theorem execEncoderPayload : ExecEncoderPayload :=
  fun nsize ksize path inv solo hrip hsp hbx hnonce hpk first tRIP =>
    AttestEnc.exec_encoder_payload nsize ksize path inv solo hrip hsp hbx hnonce hpk first tRIP

/-- RBX = 0x44e040 at a selected encoder start 0x402d7e. Supplied by
`Sub.Kept.Session.rbx_session` (span 0x402bdf–0x4030d6). -/
def SessionAtEncoder : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → Control.selected s →
    s.RIP = 0x402d7e → s.regValue .rbx = 0x44e040

/-- A BSS byte (0x408000..0x554728) is readable by a selected PID 1 (the image's writable segment;
the pattern of `SlotWord.of_memLoad`, DeadlinesPrepMach.lean). -/
theorem gateByte_bss {h : List Edge} {s : KernelState} (m : Control.MachineControl h s)
    (active : Control.selected s) {addr : Nat} (lo : 0x408000 ≤ addr) (hi : addr < 0x408000 + 0x14c728) :
    ∃ v, Control.gateByte s addr = some v := by
  obtain ⟨ref, _, sp0⟩ := m.user active
  have htask : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have hsp : s.external.space? ⟨0⟩ = some ref.space := sp0 ▸ Option.get_mem ref.spacePresent
  let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have bound : addr - 0x408000 < bss.memsz := by change addr - 0x408000 < 0x14c728; omega
  obtain ⟨sp', mp, bp, vm', page, back, perm, _, _⟩ := m.images.segment member bound
  cases Option.some.inj (hsp.symm.trans vm')
  have eqAddr : bss.vaddr + (addr - 0x408000) = addr := by
    change 0x408000 + (addr - 0x408000) = addr; omega
  rw [eqAddr] at page
  have rPerm : mp.permissions.allows .read = true := by
    rw [perm]; decide
  have res : ref.space.resolve addr = some (mp, bp, addr % BackingStore.pageSize) := by
    unfold AddressSpace.resolve
    rw [page]; simp [back]
  have userA : AddressSpace.isUserAddress addr = true := by
    change decide (addr < 2^47 - BackingStore.pageSize) = true
    apply decide_eq_true; unfold BackingStore.pageSize; omega
  unfold Control.gateByte
  simp only [Bind.bind, Option.bind, htask, sp0, hsp, userA, ↓reduceIte, AddressSpace.readByte?, res, rPerm]
  exact ⟨_, rfl⟩

/-- Readable bytes give a byte array that matches them. -/
theorem bytes_of_readable {s : KernelState} {base n : Nat}
    (read : ∀ j < n, ∃ v, Control.gateByte s (base + j) = some v) :
    ∃ b : ByteArray, b.size = n ∧ ∀ j : Fin b.size, Control.gateByte s (base + j.val) = some b[j.val] := by
  have size : (ByteArray.mk ((List.range n).map fun j => (Control.gateByte s (base + j)).getD 0).toArray).size
      = n := by
    show ((List.range n).map fun j => (Control.gateByte s (base + j)).getD 0).toArray.size = n
    simp
  refine ⟨_, size, ?_⟩
  intro j
  have hj : j.val < n := Nat.lt_of_lt_of_eq j.isLt size
  obtain ⟨v, hv⟩ := read j.val hj
  show Control.gateByte s (base + j.val) =
    some (((List.range n).map fun j => (Control.gateByte s (base + j)).getD 0).toArray[j.val]'(by simpa using hj))
  simp [hv]

/-- The first element with a property splits the list. -/
theorem first_split {α : Type} (P : α → Prop) (L : List α) (ex : ∃ x ∈ L, P x) :
    ∃ L1 y L2, L = L1 ++ y :: L2 ∧ P y ∧ ∀ x ∈ L1, ¬ P x := by
  classical
  induction L with
  | nil =>
    obtain ⟨_, mem, _⟩ := ex
    simp at mem
  | cons y L ih =>
    by_cases py : P y
    · exact ⟨[], y, L, rfl, py, fun _ m => by simp at m⟩
    · obtain ⟨x, mem, px⟩ := ex
      have rest : ∃ x ∈ L, P x := by
        rcases List.mem_cons.mp mem with rfl | m
        · exact absurd px py
        · exact ⟨x, m, px⟩
      obtain ⟨L1, z, L2, rfl, pz, notP⟩ := ih rest
      refine ⟨y :: L1, z, L2, rfl, pz, fun u m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m'
      · exact py
      · exact notP u m'

private theorem handlers : Census.Pid1HandlerPremises := Sub.Pid1Stack.handlers

private theorem switchBounds : Census.SwitchBounds :=
  switchBounds_of_machine_frames reached_machineInv Coverage.gateTransferCoverage_local handlers

/-- The way back from a selected 0x402eb8 to the encoder start, with the main proof's suppliers. -/
theorem back_to_encoder {H : List Edge} {x : KernelState} {w : Cursor} (inv : Invariant installed H x w)
    (sel : Control.selected x) (pc : x.RIP = 0x402eb8) : BackTo H x 0x402d7e :=
  attest_back_to_encoder Coverage.gateTransferCoverage_local reached_machineInv switchBounds
    ZdrInstance.pid1LiveFramesOwn ZdrInstance.pid1RetAlignedOwn inv sel pc

/-- RSP = 0x4479d0 at a selected 0x402d7e (PID 1's RSP bounds, `rspIn 0x402d7e`). -/
theorem rsp_at_encoder {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x402d7e) : s.regValue .rsp = 0x4479d0 := by
  have b : (Sub.Pid1Stack.rspIn s.RIP.toNat).1 ≤ (stackPtr s).toNat ∧
      (stackPtr s).toNat ≤ (Sub.Pid1Stack.rspIn s.RIP.toNat).2 :=
    Sub.Pid1Stack.rspIn_ctx (inv.extra.pid1Frames.2.1.visible _ (Control.activeContext sel.1 sel.2)).1
  have r : Sub.Pid1Stack.rspIn s.RIP.toNat = (0x4479d0, 0x4479d0) := by
    rw [pc]
    exact (by decide +kernel : Sub.Pid1Stack.rspIn 0x402d7e = (0x4479d0, 0x4479d0))
  rw [r] at b
  exact BitVec.eq_of_toNat_eq (Nat.le_antisymm b.2 b.1)

/-- The encoder start `a` of a selected 0x402eb8, with every fact AT4 needs there. -/
theorem encoder_start (session : SessionAtEncoder) {H : List Edge} {x : KernelState} {w : Cursor}
    (inv : Invariant installed H x w) (sel : Control.selected x) (pc : x.RIP = 0x402eb8) :
    ∃ (front : List Edge) (a : KernelState) (steps : List Edge) (c : Cursor) (nonce pk : ByteArray),
      H = front ++ steps ∧ Invariant installed front a c ∧
      Control.selected a ∧ DispatcherPath a steps x ∧ NoLoadRun steps ∧
      nonce.size = 32 ∧ pk.size = 65 ∧ Solo pid1 a ∧ a.RIP = 0x402d7e ∧
      a.regValue .rsp = 0x4479d0 ∧ a.regValue .rbx = 0x44e040 ∧
      (∀ j : Fin nonce.size, Control.gateByte a (0x4510c0 + j.val) = some nonce[j.val]) ∧
      (∀ j : Fin pk.size, Control.gateByte a (0x447ac8 + j.val) = some pk[j.val]) ∧
      (∀ e ∈ steps, ∀ k, e.decision = .run k → e.before.RIP ≠ 0x402eb8) := by
  obtain ⟨front, a, steps, c, hsplit, invA, selA, pcA, path, nr⟩ := back_to_encoder inv sel pc
  have soloA : Solo pid1 a := solo_of_selected invA selA (noChild_outside invA selA (by rw [pcA]; decide))
  have rspA := rsp_at_encoder invA selA pcA
  have rbxA := session invA selA pcA
  obtain ⟨nonce, nsize, hnonce⟩ := bytes_of_readable (s := a) (base := 0x4510c0) (n := 32)
    (fun j hj => gateByte_bss invA.endpoint.refined.machine selA (by omega) (by omega))
  obtain ⟨pk, ksize, hpk⟩ := bytes_of_readable (s := a) (base := 0x447ac8) (n := 65)
    (fun j hj => gateByte_bss invA.endpoint.refined.machine selA (by omega) (by omega))
  refine ⟨front, a, steps, c, nonce, pk, hsplit, invA, selA, path, nr, nsize, ksize, soloA, pcA,
    rspA, rbxA, hnonce, hpk, ?_⟩
  -- an earlier `.run` edge at 0x402eb8 would be PID 1's own run there (AT4 on its prefix)
  intro e mem k dk pce
  obtain ⟨P1, t1, P2, hL, ⟨⟨k1, dec1⟩, pc1⟩, minimal⟩ :=
    first_split (fun e : Edge => (∃ k, e.decision = .run k) ∧ e.before.RIP = 0x402eb8) steps
      ⟨e, mem, ⟨k, dk⟩, pce⟩
  rw [hL] at path
  obtain ⟨m1, path1, pathRest⟩ := Leg.path_split path
  obtain ⟨rfl, _⟩ := Leg.path_head pathRest
  have whole : H = (front ++ P1) ++ t1 :: P2 := by rw [hsplit, hL]; simp
  obtain ⟨_, inv1⟩ := inv_step_source inv whole
  have first : ∀ e ∈ P1, ∀ k, e.decision = .run k → e.before.RIP ≠ 0x402eb8 :=
    fun e m k dk pce => minimal e m ⟨⟨k, dk⟩, pce⟩
  obtain ⟨solo1, _⟩ :=
    AttestEnc.exec_encoder_payload nsize ksize path1 inv1 soloA pcA rspA rbxA hnonce hpk first pc1
  have sel1 := selected_of_solo solo1
  have hrec : parentInstruction t1 = some 0x402eb8 := by
    simp [parentInstruction, dec1, sel1.1, sel1.2, pc1]
  exact nr t1 (by rw [hL]; simp) hrec

/-- **At a selected 0x402eb8 the encoder's length word is 143 and RBX is the session pointer.** -/
theorem attest_load_143 (session : SessionAtEncoder) {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x402eb8) :
    memLoad s.external 0x447a60 64 = 143 ∧ s.regValue .rbx = 0x44e040 := by
  obtain ⟨front, a, steps, c, nonce, pk, hsplit, _, _, path, _, nsize, ksize, soloA, pcA, rspA, rbxA,
    hnonce, hpk, first⟩ := encoder_start session inv sel pc
  rw [hsplit] at inv
  obtain ⟨_, _, bx, word, _⟩ :=
    AttestEnc.exec_encoder_payload nsize ksize path inv soloA pcA rspA rbxA hnonce hpk first pc
  exact ⟨word, bx⟩

end ProvableZdr.Gate.Proof.AttestWalk
