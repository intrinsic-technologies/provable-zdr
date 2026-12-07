import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsCore
import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.Proof.Files.OpenExecution
import ProvableZdr.Gate.Proof.Files.OpenReferences
import ProvableZdr.Gate.Proof.Files.CloseReferences
import LinuxUserProofs.VM.UserMemory
import ProvableZdr.Gate.LinuxLemmas.FileTable
import ProvableZdr.Gate.LinuxLemmas.Close

/-! # Exact single-step effects for PID 1's four FD-modifying syscalls

Establishes:
1. `Errno` sign lemmas (`errno_result_msb`, `errno_result_low32_msb`, `errno_result_ne_zero`).
2. `Pid1NoReserved` (PID 1's descriptor table never holds reserved descriptors) and
   `Pid1FdsEqExcept S k u` (exact forward + backward preservation of all PID-1 slots outside `S`).
3. `copyToUser_parent_readback` and `writeUserBytes_effect` (for reading back the 8-byte
   `[rd, wr]` pipe array written to PID 1's BSS by `pipe2`).
4. Exact single-step `Syscalls.execute` effects for PID 1's four FD syscalls:
   - `pid1_close_execute` (syscall 3)
   - `pid1_socket_execute` (syscall 41)
   - `pid1_open_execute` (syscall 2) + `open_noCreate_metadata7_none`
   - `pid1_pipe2_execute` (syscall 293, including full readback on success and partial-copy
     characterization on `-EFAULT`). -/

namespace ProvableZdr.Gate.Proof.ForkHistory
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-! ## Section 1: `Errno` sign lemmas and small helpers -/

private theorem run_getCurrentTask {ctx last : Context} {t : Task}
    (ran : getCurrentTask.run ctx = .ok (t, last)) :
    last = ctx ∧ ctx.kernel.currentTask? = some t := by
  unfold getCurrentTask at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases h : ctx.kernel.currentTask? with
  | none => rw [h] at ran; cases ran
  | some task => rw [h] at ran; cases ran; exact ⟨rfl, rfl⟩

theorem errno_result_msb (e : Errno) : e.result.msb = true := by
  have h1 := e.2.1
  have h2 := e.2.2
  rw [Errno.result, BitVec.msb_eq_decide]
  have hnat : (BitVec.ofInt 64 (-Int.ofNat e.val)).toNat = 2 ^ 64 - e.val := by
    rw [BitVec.toNat_ofInt]
    change ((-(e.val : Int)) % (2 ^ 64 : Int)).toNat = 2 ^ 64 - e.val
    have hmod : (-(e.val : Int)) % (2 ^ 64 : Int) = (2 ^ 64 - e.val : Int) := by omega
    rw [hmod]
    omega
  rw [hnat]
  exact decide_eq_true (by omega)

theorem errno_result_low32_msb (e : Errno) : (e.result.setWidth 32).msb = true := by
  have h1 := e.2.1
  have h2 := e.2.2
  rw [Errno.result, BitVec.msb_eq_decide, BitVec.toNat_setWidth]
  have hnat : (BitVec.ofInt 64 (-Int.ofNat e.val)).toNat = 2 ^ 64 - e.val := by
    rw [BitVec.toNat_ofInt]
    change ((-(e.val : Int)) % (2 ^ 64 : Int)).toNat = 2 ^ 64 - e.val
    have hmod : (-(e.val : Int)) % (2 ^ 64 : Int) = (2 ^ 64 - e.val : Int) := by omega
    rw [hmod]
    omega
  rw [hnat]
  have hmod32 : (2 ^ 64 - e.val) % 2 ^ 32 = 2 ^ 32 - e.val := by omega
  rw [hmod32]
  exact decide_eq_true (by omega)

theorem errno_result_ne_zero (e : Errno) : e.result ≠ 0 := by
  intro eq
  have h := errno_result_msb e
  rw [eq] at h
  cases h

/-! ## Section 2: `Pid1NoReserved` and `Pid1FdsEqExcept` -/

/-- PID 1's descriptor table has no reserved slots. Under this invariant, `tbl.occupied n` is
equivalent to `(tbl.descriptors.get? n).isSome`. -/
def Pid1NoReserved (s : KernelState) : Prop :=
  ∀ init tbl, s.external.task? pid1 = some init → s.external.fileTable? init.fileTable = some tbl →
    tbl.reserved = ∅

theorem Pid1NoReserved.of_fdsEq {s u : KernelState} (eq : Pid1FdsEq s.external u.external)
    {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl)
    (old : Pid1NoReserved s) : Pid1NoReserved u := by
  obtain ⟨init', hinit', hft', _⟩ := eq.task init hinit
  obtain ⟨tbl', htbl', _, hres'⟩ := eq.table init tbl hinit htbl
  intro t ft ht hft
  obtain rfl := Option.some.inj (hinit'.symm.trans ht)
  obtain rfl := Option.some.inj ((hft'.symm ▸ htbl').symm.trans hft)
  exact hres'.trans (old init tbl hinit htbl)

theorem Pid1NoReserved.occupied_eq {s : KernelState} (noRes : Pid1NoReserved s)
    {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl) (n : Nat) :
    tbl.occupied n = (tbl.descriptors.get? n).isSome :=
  FileTable.occupied_eq tbl n

theorem Pid1NoReserved.slotFree_of_desc_none {s : KernelState} (noRes : Pid1NoReserved s)
    {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl) {n : Nat}
    (hnone : tbl.descriptors.get? n = none) : Pid1SlotFree s n := by
  intro t ft ht hft
  obtain rfl := Option.some.inj (hinit.symm.trans ht)
  obtain rfl := Option.some.inj (htbl.symm.trans hft)
  rw [noRes.occupied_eq hinit htbl, hnone]
  rfl

/-- Exact forward + backward preservation of PID 1's own descriptors outside an excluded set `S`. -/
structure Pid1FdsEqExcept (S : Nat → Prop) (k u : KernelData) : Prop where
  task : ∀ init, k.task? pid1 = some init →
    ∃ init', u.task? pid1 = some init' ∧ init'.fileTable = init.fileTable ∧
      (init.holdsResources = true → init'.holdsResources = true)
  table : ∀ init tbl, k.task? pid1 = some init → k.fileTable? init.fileTable = some tbl →
    ∃ tbl', u.fileTable? init.fileTable = some tbl' ∧
      (∀ n, ¬S n → tbl'.descriptors.get? n = tbl.descriptors.get? n) ∧
      tbl'.reserved = tbl.reserved
  openForth : ∀ init tbl fd entry file, ¬S fd →
    k.task? pid1 = some init → k.fileTable? init.fileTable = some tbl →
    tbl.descriptors.get? fd = some entry → k.openFiles.openFiles.get? entry.openFileId = some file →
    ∃ file', u.openFiles.openFiles.get? entry.openFileId = some file' ∧
      file'.status = file.status ∧ TargetKept file.target file'.target
  openBack : ∀ init tbl fd entry file', ¬S fd →
    k.task? pid1 = some init → k.fileTable? init.fileTable = some tbl →
    tbl.descriptors.get? fd = some entry → u.openFiles.openFiles.get? entry.openFileId = some file' →
    ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧
      file'.status = file.status ∧ TargetKept file.target file'.target

namespace Pid1FdsEqExcept

theorem of_fdsEq {S : Nat → Prop} {k u : KernelData} (eq : Pid1FdsEq k u) :
    Pid1FdsEqExcept S k u :=
  ⟨eq.task,
   fun init tbl hinit htbl =>
     let ⟨tbl', htbl', hd, hr⟩ := eq.table init tbl hinit htbl
     ⟨tbl', htbl', fun _ _ => hd ▸ rfl, hr⟩,
   fun init tbl fd entry f _ => eq.openForth init tbl fd entry f,
   fun init tbl fd entry f' _ => eq.openBack init tbl fd entry f'⟩

theorem trans_fdsEq {S : Nat → Prop} {a b c : KernelData}
    (ab : Pid1FdsEqExcept S a b) (bc : Pid1FdsEq b c) : Pid1FdsEqExcept S a c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro init ha
    obtain ⟨m, hm, hft1, hhr1⟩ := ab.task init ha
    obtain ⟨n, hn, hft2, hhr2⟩ := bc.task m hm
    exact ⟨n, hn, hft2.trans hft1, fun h => hhr2 (hhr1 h)⟩
  · intro init tbl ha htbl
    obtain ⟨m, hm, hft1, _⟩ := ab.task init ha
    obtain ⟨tbl1, htbl1, hd1, hr1⟩ := ab.table init tbl ha htbl
    obtain ⟨tbl2, htbl2, hd2, hr2⟩ := bc.table m tbl1 hm (hft1.symm ▸ htbl1)
    exact ⟨tbl2, hft1 ▸ htbl2, fun n hn => (congrArg (·.get? n) hd2).trans (hd1 n hn), hr2.trans hr1⟩
  · intro init tbl fd entry f hns ha htbl hslot hf
    obtain ⟨m, hm, hft1, _⟩ := ab.task init ha
    obtain ⟨tbl1, htbl1, hd1, _⟩ := ab.table init tbl ha htbl
    obtain ⟨f1, hf1, hs1, ht1⟩ := ab.openForth init tbl fd entry f hns ha htbl hslot hf
    obtain ⟨f2, hf2, hs2, ht2⟩ := bc.openForth m tbl1 fd entry f1 hm (hft1.symm ▸ htbl1)
      ((hd1 fd hns).trans hslot) hf1
    exact ⟨f2, hf2, hs2.trans hs1, ht1.trans ht2⟩
  · intro init tbl fd entry f2 hns ha htbl hslot hf2
    obtain ⟨m, hm, hft1, _⟩ := ab.task init ha
    obtain ⟨tbl1, htbl1, hd1, _⟩ := ab.table init tbl ha htbl
    obtain ⟨f1, hf1, hs2, ht2⟩ := bc.openBack m tbl1 fd entry f2 hm (hft1.symm ▸ htbl1)
      ((hd1 fd hns).trans hslot) hf2
    obtain ⟨f, hf, hs1, ht1⟩ := ab.openBack init tbl fd entry f1 hns ha htbl hslot hf1
    exact ⟨f, hf, hs2.trans hs1, ht1.trans ht2⟩

theorem fdsEq_trans {S : Nat → Prop} {a b c : KernelData}
    (ab : Pid1FdsEq a b) (bc : Pid1FdsEqExcept S b c) : Pid1FdsEqExcept S a c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro init ha
    obtain ⟨m, hm, hft1, hhr1⟩ := ab.task init ha
    obtain ⟨n, hn, hft2, hhr2⟩ := bc.task m hm
    exact ⟨n, hn, hft2.trans hft1, fun h => hhr2 (hhr1 h)⟩
  · intro init tbl ha htbl
    obtain ⟨m, hm, hft1, _⟩ := ab.task init ha
    obtain ⟨tbl1, htbl1, hd1, hr1⟩ := ab.table init tbl ha htbl
    obtain ⟨tbl2, htbl2, hd2, hr2⟩ := bc.table m tbl1 hm (hft1.symm ▸ htbl1)
    exact ⟨tbl2, hft1 ▸ htbl2, fun n hn => (hd2 n hn).trans (hd1 ▸ rfl), hr2.trans hr1⟩
  · intro init tbl fd entry f hns ha htbl hslot hf
    obtain ⟨m, hm, hft1, _⟩ := ab.task init ha
    obtain ⟨tbl1, htbl1, hd1, _⟩ := ab.table init tbl ha htbl
    obtain ⟨f1, hf1, hs1, ht1⟩ := ab.openForth init tbl fd entry f ha htbl hslot hf
    obtain ⟨f2, hf2, hs2, ht2⟩ := bc.openForth m tbl1 fd entry f1 hns hm (hft1.symm ▸ htbl1)
      (hd1.symm ▸ hslot) hf1
    exact ⟨f2, hf2, hs2.trans hs1, ht1.trans ht2⟩
  · intro init tbl fd entry f2 hns ha htbl hslot hf2
    obtain ⟨m, hm, hft1, _⟩ := ab.task init ha
    obtain ⟨tbl1, htbl1, hd1, _⟩ := ab.table init tbl ha htbl
    obtain ⟨f1, hf1, hs2, ht2⟩ := bc.openBack m tbl1 fd entry f2 hns hm (hft1.symm ▸ htbl1)
      (hd1.symm ▸ hslot) hf2
    obtain ⟨f, hf, hs1, ht1⟩ := ab.openBack init tbl fd entry f1 ha htbl hslot hf1
    exact ⟨f, hf, hs2.trans hs1, ht1.trans ht2⟩

theorem trans {S1 S2 : Nat → Prop} {a b c : KernelData}
    (ab : Pid1FdsEqExcept S1 a b) (bc : Pid1FdsEqExcept S2 b c) :
    Pid1FdsEqExcept (fun n => S1 n ∨ S2 n) a c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro init ha
    obtain ⟨m, hm, hft1, hhr1⟩ := ab.task init ha
    obtain ⟨n, hn, hft2, hhr2⟩ := bc.task m hm
    exact ⟨n, hn, hft2.trans hft1, fun h => hhr2 (hhr1 h)⟩
  · intro init tbl ha htbl
    obtain ⟨m, hm, hft1, _⟩ := ab.task init ha
    obtain ⟨tbl1, htbl1, hd1, hr1⟩ := ab.table init tbl ha htbl
    obtain ⟨tbl2, htbl2, hd2, hr2⟩ := bc.table m tbl1 hm (hft1.symm ▸ htbl1)
    exact ⟨tbl2, hft1 ▸ htbl2,
      fun n hn => (hd2 n (fun h => hn (.inr h))).trans (hd1 n (fun h => hn (.inl h))),
      hr2.trans hr1⟩
  · intro init tbl fd entry f hns ha htbl hslot hf
    have h1 : ¬S1 fd := fun h => hns (.inl h)
    have h2 : ¬S2 fd := fun h => hns (.inr h)
    obtain ⟨m, hm, hft1, _⟩ := ab.task init ha
    obtain ⟨tbl1, htbl1, hd1, _⟩ := ab.table init tbl ha htbl
    obtain ⟨f1, hf1, hs1, ht1⟩ := ab.openForth init tbl fd entry f h1 ha htbl hslot hf
    obtain ⟨f2, hf2, hs2, ht2⟩ := bc.openForth m tbl1 fd entry f1 h2 hm (hft1.symm ▸ htbl1)
      ((hd1 fd h1).trans hslot) hf1
    exact ⟨f2, hf2, hs2.trans hs1, ht1.trans ht2⟩
  · intro init tbl fd entry f2 hns ha htbl hslot hf2
    have h1 : ¬S1 fd := fun h => hns (.inl h)
    have h2 : ¬S2 fd := fun h => hns (.inr h)
    obtain ⟨m, hm, hft1, _⟩ := ab.task init ha
    obtain ⟨tbl1, htbl1, hd1, _⟩ := ab.table init tbl ha htbl
    obtain ⟨f1, hf1, hs2, ht2⟩ := bc.openBack m tbl1 fd entry f2 h2 hm (hft1.symm ▸ htbl1)
      ((hd1 fd h1).trans hslot) hf2
    obtain ⟨f, hf, hs1, ht1⟩ := ab.openBack init tbl fd entry f1 h1 ha htbl hslot hf1
    exact ⟨f, hf, hs2.trans hs1, ht1.trans ht2⟩

theorem slotFree_iff {S : Nat → Prop} {s u : KernelState} (eq : Pid1FdsEqExcept S s.external u.external)
    {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl) {n : Nat} (hns : ¬S n) :
    Pid1SlotFree u n ↔ Pid1SlotFree s n := by
  obtain ⟨init', hinit', hft', _⟩ := eq.task init hinit
  obtain ⟨tbl', htbl', hdesc', hres'⟩ := eq.table init tbl hinit htbl
  have htblU : u.external.fileTable? init'.fileTable = some tbl' := hft'.symm ▸ htbl'
  constructor
  · intro hu t ft ht hft
    obtain rfl := Option.some.inj (hinit.symm.trans ht)
    obtain rfl := Option.some.inj (htbl.symm.trans hft)
    have h := hu init' tbl' hinit' htblU
    simpa only [FileTable.occupied, hdesc' n hns, hres'] using h
  · intro hs t' ft' ht' hft
    obtain rfl := Option.some.inj (hinit'.symm.trans ht')
    obtain rfl := Option.some.inj (htblU.symm.trans hft)
    have h := hs init tbl hinit htbl
    simpa only [FileTable.occupied, hdesc' n hns, hres'] using h

theorem descriptor_forth {S : Nat → Prop} {s u : KernelState}
    (eq : Pid1FdsEqExcept S s.external u.external)
    {n : DescriptorNumber} (hns : ¬S n) {f : OpenFile} (h : descriptorFile? s pid1 n = some f) :
    ∃ f', descriptorFile? u pid1 n = some f' ∧ f'.status = f.status ∧ TargetKept f.target f'.target := by
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨init, hinit, tbl, htbl, entry, hslot, hf⟩ := h
  obtain ⟨init', hinit', hft', _⟩ := eq.task init hinit
  obtain ⟨tbl', htbl', hdesc', _⟩ := eq.table init tbl hinit htbl
  obtain ⟨f', hf', hst, htg⟩ := eq.openForth init tbl n entry f hns hinit htbl hslot hf
  exact ⟨f', ⟨init', hinit', tbl', hft'.symm ▸ htbl', entry, (hdesc' n hns).trans hslot, hf'⟩, hst, htg⟩

theorem descriptor_back {S : Nat → Prop} {s u : KernelState}
    (eq : Pid1FdsEqExcept S s.external u.external)
    {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl)
    {n : DescriptorNumber} (hns : ¬S n) {f' : OpenFile} (h : descriptorFile? u pid1 n = some f') :
    ∃ f, descriptorFile? s pid1 n = some f ∧ f'.status = f.status ∧ TargetKept f.target f'.target := by
  obtain ⟨init', hinit', hft', _⟩ := eq.task init hinit
  obtain ⟨tbl', htbl', hdesc', _⟩ := eq.table init tbl hinit htbl
  have htblU : u.external.fileTable? init'.fileTable = some tbl' := hft'.symm ▸ htbl'
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨t', ht', ft', hft, entry, hslot, hf'⟩ := h
  obtain rfl := Option.some.inj (hinit'.symm.trans ht')
  obtain rfl := Option.some.inj (htblU.symm.trans hft)
  rw [hdesc' n hns] at hslot
  obtain ⟨f, hf, hst, htg⟩ := eq.openBack init tbl n entry f' hns hinit htbl hslot hf'
  exact ⟨f, ⟨init, hinit, tbl, htbl, entry, hslot, hf⟩, hst, htg⟩

theorem noReserved {S : Nat → Prop} {s u : KernelState}
    (eq : Pid1FdsEqExcept S s.external u.external)
    {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl)
    (old : Pid1NoReserved s) : Pid1NoReserved u := by
  obtain ⟨init', hinit', hft', _⟩ := eq.task init hinit
  obtain ⟨tbl', htbl', _, hres'⟩ := eq.table init tbl hinit htbl
  intro t ft ht hft
  obtain rfl := Option.some.inj (hinit'.symm.trans ht)
  obtain rfl := Option.some.inj ((hft'.symm ▸ htbl').symm.trans hft)
  exact hres'.trans (old init tbl hinit htbl)

theorem installOpenFile_self (k : KernelData) (ftId : FileTableId) (fd : DescriptorNumber)
    (file : OpenFile) (flag : Bool) :
    Pid1FdsEqExcept (· = fd) k (k.installOpenFile ftId fd file flag) := by
  refine ⟨fun init h => ⟨init, h, rfl, _root_.id⟩, ?_, ?_, ?_⟩
  · intro init tbl _ htbl
    change ∃ tbl', (k.modifyFileTable ftId (·.insert fd ⟨k.freshOpenFile, flag⟩)).fileTable? init.fileTable =
      some tbl' ∧ _
    rw [fileTable?_modifyFileTable]
    split
    · rename_i eq
      rw [← eq, htbl]
      refine ⟨tbl.insert fd ⟨k.freshOpenFile, flag⟩, rfl, ?_, rfl⟩
      intro n hne
      rw [descriptors_insert, ite_eq_right hne]
    · exact ⟨tbl, htbl, fun _ _ => rfl, rfl⟩
  · intro init tbl n entry f _ _ htbl hslot hf
    rw [openFiles_installOpenFile,
      ite_eq_right (LinuxUserProofs.VM.descriptor_ne_freshOpenFile htbl hslot)]
    exact ⟨f, hf, rfl, .refl _⟩
  · intro init tbl n entry f' _ _ htbl hslot hf'
    rw [openFiles_installOpenFile,
      ite_eq_right (LinuxUserProofs.VM.descriptor_ne_freshOpenFile htbl hslot)] at hf'
    exact ⟨f', hf', rfl, .refl _⟩

theorem erase_self (k : KernelData) (ftId : FileTableId) (fd : DescriptorNumber) :
    Pid1FdsEqExcept (· = fd) k (k.modifyFileTable ftId (·.erase fd)) := by
  refine ⟨fun init h => ⟨init, h, rfl, _root_.id⟩, ?_,
    fun _ _ _ _ f _ _ _ _ hf => ⟨f, hf, rfl, .refl _⟩,
    fun _ _ _ _ f' _ _ _ _ hf' => ⟨f', hf', rfl, .refl _⟩⟩
  intro init tbl _ htbl
  rw [fileTable?_modifyFileTable]
  split
  · rename_i eq
    rw [← eq, htbl]
    refine ⟨tbl.erase fd, rfl, ?_, rfl⟩
    intro n hne
    have hcmp : compare fd n ≠ .eq := fun c => hne (Nat.compare_eq_eq.mp c).symm
    simp only [FileTable.erase, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase, hcmp, ↓reduceIte]
  · exact ⟨tbl, htbl, fun _ _ => rfl, rfl⟩

end Pid1FdsEqExcept

/-! ## Section 3: `copyToUser` readback on PID 1's BSS and `writeUserBytes_effect` -/

private theorem writeBytes_foldl_read {sp : AddressSpace}
    (sep : CryptoBridge.SeparateBacking sp) :
    ∀ (l : List (UInt8 × Nat)) (addr : Nat) (b : BackingStore) (byte : UInt8) (idx : Nat),
      (byte, idx) ∈ l →
      (∀ p ∈ l, p.2 = idx → p.1 = byte) →
      (∀ p ∈ l, ∃ m pb, sp.mappingAt? (addr + p.2) = some m ∧ m.backing = some pb) →
      LinuxUserProofs.Memory.byte sp
        (l.foldl (fun acc (v, i) => sp.writeByte acc (addr + i) v) b) (addr + idx) = some byte := by
  intro l
  induction l with
  | nil => intro _ _ _ _ hm; cases hm
  | cons hd tl ih =>
    intro addr b byte idx hm huniq hmap
    obtain ⟨b0, i0⟩ := hd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      by_cases hagain : ∃ v, (v, idx) ∈ tl
      · obtain ⟨v, hv⟩ := hagain
        have hveq : v = byte := huniq (v, idx) (List.mem_cons_of_mem _ hv) rfl
        subst hveq
        exact ih addr _ v idx hv
          (fun p hp => huniq p (List.mem_cons_of_mem _ hp))
          (fun p hp => hmap p (List.mem_cons_of_mem _ hp))
      · have hkeep : ∀ (xs : List (UInt8 × Nat)) (acc : BackingStore),
            (∀ p ∈ xs, p.2 ≠ idx) →
            LinuxUserProofs.Memory.byte sp
              (xs.foldl (fun acc (v, i) => sp.writeByte acc (addr + i) v) acc) (addr + idx) =
              LinuxUserProofs.Memory.byte sp acc (addr + idx) := by
          intro xs
          induction xs with
          | nil => intro _ _; rfl
          | cons y ys ihy =>
            intro acc hall
            obtain ⟨y1, y2⟩ := y
            rw [List.foldl_cons]
            rw [ihy _ (fun p hp => hall p (List.mem_cons_of_mem _ hp))]
            have hne : addr + y2 ≠ addr + idx := fun eq => hall (y1, y2) List.mem_cons_self (by omega)
            have hwrite : sp.writeByte acc (addr + y2) y1 =
                LinuxUserProofs.Memory.writeByte sp acc (addr + y2) y1 := by
              unfold AddressSpace.writeByte LinuxUserProofs.Memory.writeByte LinuxUserProofs.Memory.location
              cases sp.resolve (addr + y2) <;> rfl
            dsimp only
            rw [hwrite]
            exact LinuxUserProofs.Memory.byte_writeByte_of_location_ne sp acc (addr + y2) y1 (addr + idx)
              (fun loc hw hr => hne (sep _ _ _ hw hr))
        rw [hkeep tl _ (fun p hp eq => hagain ⟨p.1, eq ▸ hp⟩)]
        obtain ⟨m, pb, hma, hba⟩ := hmap (byte, idx) List.mem_cons_self
        have hloc : LinuxUserProofs.Memory.location sp (addr + idx) =
            some (pb, (addr + idx) % BackingStore.pageSize) :=
          LinuxUserProofs.Memory.location_of_mapping sp (addr + idx) m pb hma hba
        unfold LinuxUserProofs.Memory.byte AddressSpace.writeByte
        have hres : sp.resolve (addr + idx) = some (m, pb, (addr + idx) % BackingStore.pageSize) := by
          unfold AddressSpace.resolve; simp [hma, hba]
        simp only [hloc, hres]
        exact congrArg some (by
          rw [LinuxUserProofs.Memory.read_write _ _ _ _ _ _
            (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
          simp)
    · exact ih addr _ byte idx htl
        (fun p hp => huniq p (List.mem_cons_of_mem _ hp))
        (fun p hp => hmap p (List.mem_cons_of_mem _ hp))

/-- Reading back the `i`-th written byte after PID 1's `copyToUser addr bytes = some u` when the
entire range `[addr, addr + bytes.length)` lies inside PID 1's writable BSS. -/
theorem copyToUser_parent_readback {h s w} {u : KernelData} {addr : Nat} {bytes : List UInt8}
    (inv : Invariant installed h s w) (cur : s.external.current = some pid1)
    (written : s.external.copyToUser addr bytes = some u)
    (inBss : ∀ j < bytes.length, Pid1BssAddress (addr + j))
    {i : Nat} (hi : i < bytes.length) :
    Control.gateByte {s with external := u} (addr + i) = some bytes[i] := by
  have machine := inv.endpoint.refined.machine
  let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  unfold KernelData.copyToUser at written
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at written
  obtain ⟨task, foundCur, spMid, foundSpMid, b', hw, rfl⟩ := written
  have ht : s.external.task? pid1 = some task := by
    simpa [KernelData.currentTask?, cur] using foundCur
  have tsp : task.space = ⟨0⟩ := machine.images.taskSpace task ht
  rw [tsp] at hw foundSpMid
  -- `copyFilePages` preserves all privateAnonymous BSS mappings and `separateBacking`!
  have hBss0 : ∀ a, Pid1BssAddress a →
      ∃ sp0 pm pb, s.external.space? ⟨0⟩ = some sp0 ∧ sp0.mappingAt? a = some pm ∧
        pm.backing = some pb ∧ pm.kind = .privateAnonymous ∧ pm.permissions.write = true ∧
        pm.permissions.allows .read = true := by
    intro a ha
    obtain ⟨sp0, pm, pb, hsp0, hmap, hback, hperms, _, _⟩ := machine.images.segment member ha.2
    rw [show bss.vaddr + (a - 0x408000) = a from Nat.add_sub_of_le ha.1] at hmap
    have hwr : pm.permissions.write = true := by rw [hperms]; decide
    have hrd : pm.permissions.allows .read = true := by
      unfold AddressSpace.Permissions.allows; rw [hperms]; decide
    exact ⟨sp0, pm, pb, hsp0, hmap, hback, machine.privateWrites.anonymous sp0 hsp0 a pm hmap hwr, hwr, hrd⟩
  have hBssAnon : ∀ sp a m, s.external.space? ⟨0⟩ = some sp → Pid1BssAddress a →
      sp.mappingAt? a = some m → m.kind = .privateAnonymous := by
    intro sp a m hsp ha hm
    obtain ⟨sp0, pm, _, hsp0, hmap, _, hanon, _, _⟩ := hBss0 a ha
    obtain rfl := Option.some.inj (hsp0.symm.trans hsp)
    obtain rfl := Option.some.inj (hmap.symm.trans hm)
    exact hanon
  -- Track: `bssMap`, `tasks`, `current`, `separateBacking` across `copyFilePages`!
  let Inv (k : KernelData) : Prop :=
    k.tasks = s.external.tasks ∧ k.current = s.external.current ∧
    (∀ a, Pid1BssAddress a →
      (k.space? ⟨0⟩).bind (·.mappingAt? a) = (s.external.space? ⟨0⟩).bind (·.mappingAt? a)) ∧
    (∀ sp, k.space? ⟨0⟩ = some sp → CryptoBridge.SeparateBacking sp) ∧
    (∀ sp q pb, k.space? ⟨0⟩ = some sp → (sp.pages.get? q).bind (·.backing) = some pb →
      pb < k.backing.nextPage)
  have hInv0 : Inv s.external := by
    refine ⟨rfl, rfl, fun _ _ => rfl, fun sp hsp => machine.separateBacking sp hsp, ?_⟩
    intro sp q pb hsp hq
    exact (inv.endpoint.refined.machine.backingPages sp hsp).allocated q pb (by
      simpa [Std.TreeMap.get?_eq_getElem?] using hq)
  have hInvStep : ∀ {k0 k1 : KernelData} {pg : Nat}, Inv k0 → k0.copyFilePage ⟨0⟩ pg = some k1 → Inv k1 := by
    intro k0 k1 pg ⟨htk0, hcur0, hmap0, hsep0, hbound0⟩ hgot
    unfold KernelData.copyFilePage at hgot
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hgot
    obtain ⟨sp0, hsp0, ⟨mp, b1⟩, hrep, rfl⟩ := hgot
    unfold AddressSpace.copyFilePage at hrep
    split at hrep <;> try contradiction
    rename_i mapping hmp
    split at hrep <;> try contradiction
    rename_i bp fp hbp hkindF _
    cases hrep
    dsimp only
    have hsp0' : k0.spaces[(⟨0⟩ : AddressSpaceId)]? = some sp0 := hsp0
    let newPage := AddressSpace.Page.ofMapping {mapping with backing := some k0.backing.nextPage, fileState := .copy}
    let kNext : KernelData := {k0 with backing := ({pages := k0.backing.pages, nextPage := k0.backing.nextPage + 1} : BackingStore).copyPage bp k0.backing.nextPage}.modifySpace ⟨0⟩ (fun sp => sp.setPage pg newPage)
    have hsp1 : kNext.space? ⟨0⟩ = some (sp0.setPage pg newPage) := by
      simp [kNext, KernelData.space?, KernelData.modifySpace, Std.TreeMap.getElem?_modify_self, hsp0']
    change Inv kNext
    refine ⟨htk0, hcur0, ?_, ?_, ?_⟩
    · intro a ha
      rw [hsp1, Option.bind_some]
      have hnePg : a / BackingStore.pageSize ≠ pg := by
        intro eq
        have hma := hmap0 a ha
        obtain ⟨spS, pmS, _, hspS, hmapS, _, hanonS, _, _⟩ := hBss0 a ha
        rw [hsp0, hspS, Option.bind_some, Option.bind_some, hmapS] at hma
        unfold AddressSpace.mappingAt? at hma
        rw [eq, hmp] at hma
        cases Option.some.inj hma
        rw [hkindF] at hanonS; cases hanonS
      rw [← hmap0 a ha, hsp0, Option.bind_some]
      simp only [AddressSpace.mappingAt?, AddressSpace.mapping?, AddressSpace.setPage,
        AddressSpace.region?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify]
      rw [ite_eq_right (by simpa using Ne.symm hnePg)]
    · intro sp1 hsp1'
      obtain rfl := Option.some.inj (hsp1.symm.trans hsp1')
      intro a1 a2 loc h1 h2
      have sep0 := hsep0 sp0 hsp0
      have locEq : ∀ a, LinuxUserProofs.Memory.location (sp0.setPage pg newPage) a = some loc →
          (a / BackingStore.pageSize = pg ∧ loc = (k0.backing.nextPage, a % BackingStore.pageSize)) ∨
          (a / BackingStore.pageSize ≠ pg ∧ LinuxUserProofs.Memory.location sp0 a = some loc) := by
        intro a hloc
        unfold LinuxUserProofs.Memory.location AddressSpace.resolve at hloc ⊢
        simp only [AddressSpace.mappingAt?, AddressSpace.mapping?, AddressSpace.setPage,
          AddressSpace.region?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at hloc
        by_cases heq : a / BackingStore.pageSize = pg
        · have hcmp : compare pg pg = .eq := Nat.compare_eq_eq.mpr rfl
          simp only [heq, hcmp, ite_true] at hloc
          cases hpq : sp0.pages[pg]? with
          | none => simp [hpq] at hloc
          | some _ =>
            simp only [hpq, newPage, AddressSpace.Page.ofMapping] at hloc
            cases hreg : Option.filter (fun x => decide (pg < x.fst + x.snd.pageCount)) (sp0.regions.getEntryLE? pg) with
            | none => simp [hreg] at hloc
            | some rp =>
              obtain ⟨start, region⟩ := rp
              simp only [hreg, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def,
                AddressSpace.Region.mapping, Option.some.injEq] at hloc
              exact .inl ⟨heq, hloc.symm⟩
        · rw [ite_eq_right (by simpa using Ne.symm heq)] at hloc
          exact .inr ⟨heq, hloc⟩
      rcases locEq a1 h1 with ⟨hd1, hl1⟩ | ⟨hn1, ho1⟩ <;>
      rcases locEq a2 h2 with ⟨hd2, hl2⟩ | ⟨hn2, ho2⟩
      · have hmod : a1 % BackingStore.pageSize = a2 % BackingStore.pageSize := by
          have := hl1.symm.trans hl2; exact (Prod.mk.inj this).2
        unfold BackingStore.pageSize at hd1 hd2 hmod; omega
      · exfalso
        have hlocPB : loc.1 = k0.backing.nextPage := by rw [hl1]
        have hlt := hbound0 sp0 (a2 / BackingStore.pageSize) loc.1 hsp0
          (by simpa [Std.TreeMap.get?_eq_getElem?] using VM.location_backing_page ho2)
        exact Nat.ne_of_lt hlt hlocPB
      · exfalso
        have hlocPB : loc.1 = k0.backing.nextPage := by rw [hl2]
        have hlt := hbound0 sp0 (a1 / BackingStore.pageSize) loc.1 hsp0
          (by simpa [Std.TreeMap.get?_eq_getElem?] using VM.location_backing_page ho1)
        exact Nat.ne_of_lt hlt hlocPB
      · exact sep0 a1 a2 loc ho1 ho2
    · intro sp1 q pb hsp1' hq
      obtain rfl := Option.some.inj (hsp1.symm.trans hsp1')
      have hnext : kNext.backing.nextPage = k0.backing.nextPage + 1 := rfl
      rw [hnext]
      simp only [AddressSpace.setPage, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at hq
      split at hq
      · rename_i hcmp
        have hqpg : q = pg := (Nat.compare_eq_eq.mp (by simpa using hcmp)).symm
        subst q
        cases hpq : sp0.pages[pg]? with
        | none => simp [hpq] at hq
        | some _ =>
          simp only [hpq, Option.map_some, Option.bind_some, newPage, AddressSpace.Page.ofMapping] at hq
          obtain rfl := Option.some.inj hq
          exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hbound0 sp0 q pb hsp0 (by simpa [Std.TreeMap.get?_eq_getElem?] using hq))
  have hInvMid : Inv (s.external.copyFilePages ⟨0⟩ addr bytes.length) := by
    have hgo (n page : Nat) (k : KernelData) (hk : Inv k) :
        Inv (KernelData.copyFilePages.go ⟨0⟩ k page n) := by
      induction n generalizing k page with
      | zero => exact hk
      | succ n ih =>
        simp only [KernelData.copyFilePages.go]
        split <;> try exact hk
        split <;> try exact hk
        split <;> try exact hk
        cases got : k.copyFilePage ⟨0⟩ page with
        | none => exact ih _ _ hk
        | some ch => exact ih _ _ (hInvStep hk got)
    unfold KernelData.copyFilePages
    split
    · exact hInv0
    · exact hgo _ _ s.external hInv0
  obtain ⟨htkM, hcurM, hmapM, hsepM, _⟩ := hInvMid
  have htMid : (s.external.copyFilePages ⟨0⟩ addr bytes.length).task? pid1 = some task := by
    simpa only [KernelData.task?, htkM] using ht
  have hspMid : (s.external.copyFilePages ⟨0⟩ addr bytes.length).space? ⟨0⟩ = some spMid := by
    unfold KernelData.currentSpace? KernelData.currentTask? at foundSpMid
    rw [hcurM, cur, Option.bind_some, htMid, Option.bind_some, tsp] at foundSpMid
    exact foundSpMid
  have sepMid : CryptoBridge.SeparateBacking spMid := hsepM spMid hspMid
  -- Unfold `spMid.writeBytes ... = some b'` to get the foldl!
  unfold AddressSpace.writeBytes at hw
  simp only [guard, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
  obtain ⟨_, _, rfl⟩ := hw
  -- Apply `writeBytes_foldl_read` on `bytes.zipIdx`!
  have hmem : (bytes[i], i) ∈ bytes.zipIdx := by
    have go : ∀ (xs : List UInt8) (k j : Nat) (hj : j < xs.length), (xs[j], k + j) ∈ xs.zipIdx k := by
      intro xs
      induction xs with
      | nil => intro _ _ hj; cases hj
      | cons x xs ih =>
        intro k j hj
        cases j with
        | zero => simp [List.zipIdx]
        | succ j' =>
          simp only [List.zipIdx, List.getElem_cons_succ, List.mem_cons]
          right
          simpa only [Nat.add_assoc, Nat.add_comm 1 j'] using ih (k + 1) j' (by simpa using hj)
    simpa using go bytes 0 i hi
  have huniq : ∀ p ∈ bytes.zipIdx, p.2 = i → p.1 = bytes[i] := by
    intro ⟨b, j⟩ hp hj
    subst hj
    have h := List.mem_zipIdx hp
    simpa using h.2.2
  have hmapped : ∀ p ∈ bytes.zipIdx, ∃ m pb, spMid.mappingAt? (addr + p.2) = some m ∧ m.backing = some pb := by
    intro ⟨b, j⟩ hp
    have h := List.mem_zipIdx hp
    have hj : j < bytes.length := by omega
    obtain ⟨sp0, pm, pb, hsp0, hmap0, hback0, _, _, _⟩ := hBss0 (addr + j) (inBss j hj)
    have eq := hmapM (addr + j) (inBss j hj)
    rw [hspMid, hsp0, Option.bind_some, Option.bind_some, hmap0] at eq
    exact ⟨pm, pb, eq, hback0⟩
  have hbyte := writeBytes_foldl_read sepMid bytes.zipIdx addr
    (s.external.copyFilePages ⟨0⟩ addr bytes.length).backing bytes[i] i hmem huniq hmapped
  obtain ⟨sp0, pmI, pbI, hsp0, hmapI, hbackI, _, _, hreadI⟩ := hBss0 (addr + i) (inBss i hi)
  have hmapMidI : spMid.mappingAt? (addr + i) = some pmI := by
    have eq := hmapM (addr + i) (inBss i hi)
    rw [hspMid, hsp0, Option.bind_some, Option.bind_some, hmapI] at eq
    exact eq
  have huser : AddressSpace.isUserAddress (addr + i) = true :=
    decide_eq_true (show addr + i < 2 ^ 47 - 4096 by have := inBss i hi; unfold Pid1BssAddress at this; omega)
  dsimp only [Control.gateByte, KernelData.task?, KernelData.space?]
  have htMid' : (s.external.copyFilePages ⟨0⟩ addr bytes.length).tasks.get? pid1 = some task := htMid
  have hspMid' : (s.external.copyFilePages ⟨0⟩ addr bytes.length).spaces.get? ⟨0⟩ = some spMid := hspMid
  simp only [Option.bind_eq_bind, htMid', tsp, hspMid', huser, ite_true, AddressSpace.readByte?,
    AddressSpace.resolve, hmapMidI, hbackI, Option.map_some, Option.bind_some, hreadI]
  unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location AddressSpace.resolve at hbyte
  simp only [hmapMidI, hbackI, Option.bind_some, Option.map_some] at hbyte
  exact hbyte

private theorem run_ite_check {α : Type} {c : Bool} {a : SysM Unit} {b : SysM α}
    {ctx last : Context} {v : α} (ha : Walk.Reads a)
    (ran : (if c = true then a >>= fun _ => b else b).run ctx = .ok (v, last)) :
    ∃ mid, mid.kernel = ctx.kernel ∧ b.run mid = .ok (v, last) := by
  split at ran
  · obtain ⟨_, mid, r1, r2⟩ := run_bind_ok ran
    exact ⟨mid, ha r1, r2⟩
  · exact ⟨ctx, rfl, ran⟩

/-- Exact effect of `writeUserBytes`: either out-of-range (`ok = false`, kernel unchanged), or
`copyToUser addr (bytes.take count) = some last.kernel` with `count ≤ bytes.length` and
`ok = (count == bytes.length)`. -/
theorem writeUserBytes_effect {addr : BitVec 64} {bytes : List UInt8} {full : Bool}
    {ctx last : Context} {ok : Bool}
    (ran : (writeUserBytes addr bytes full).run ctx = .ok (ok, last)) :
    (ok = false ∧ last.kernel = ctx.kernel) ∨
      ∃ count, count ≤ bytes.length ∧
        ctx.kernel.copyToUser addr.toNat (bytes.take count) = some last.kernel ∧
        ok = (count == bytes.length) := by
  unfold writeUserBytes at ran
  obtain ⟨ans, c1, r1, ran⟩ := run_bind_ok ran
  have hk1 : c1.kernel = ctx.kernel := Walk.Reads.answer r1
  cases ans with
  | value count =>
    unfold writeUserBytesWithCount at ran
    obtain ⟨copyEnd, cE, rE, ran⟩ := run_bind_ok ran
    cases ran
    unfold writeUserBytesEnd at rE
    dsimp only at rE
    obtain ⟨c, hkc, h⟩ := run_ite_check (Walk.Reads.access _ _ _) rE
    have hkc' : c.kernel = ctx.kernel := hkc.trans hk1
    have h := Transfers.run_get_bind h
    obtain ⟨sp, c2, hsp, h⟩ := run_bind_ok h
    have hkc2 : c2.kernel = ctx.kernel := (Walk.Reads.space hsp).trans hkc'
    split at h
    · split at h
      · obtain ⟨_, _, bad, _⟩ := run_bind_ok h; cases bad
      · cases h; exact .inl ⟨by decide, hkc2⟩
    · split at h
      · obtain ⟨_, _, bad, _⟩ := run_bind_ok h; cases bad
      · rename_i hnotgt
        have hcb : count ≤ bytes.length := by omega
        cases hcp : c.kernel.copyToUser addr.toNat (bytes.take count) with
        | none => rw [hcp] at h; cases h
        | some copied =>
          rw [hcp] at h
          obtain ⟨_, c3, hchk, h⟩ := run_bind_ok h
          obtain ⟨_, c4, hset, h⟩ := run_bind_ok h
          cases hset; cases h
          refine .inr ⟨count, hcb, hkc' ▸ hcp, ?_⟩
          cases hc : (count == bytes.length)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            split <;> decide
          · simp only [hc, ↓reduceIte]
            decide
  | _ => cases ran

/-! ## Section 4: Exact PID 1 FD-modifying syscall effects -/

/-- Exact effect of PID 1's `close` (3) on `Syscalls.execute`. -/
theorem pid1_close_execute {s : KernelState} {raw answers cpu r}
    (cur : s.external.current = some pid1)
    (noKvm : VM.NoKvm s.external) (sockets : OnlyVsockSockets s.external)
    (noRes : Pid1NoReserved s)
    (ran : Syscalls.execute s.external 3 raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ VM.NoKvm r.kernel ∧ OnlyVsockSockets r.kernel ∧
      Pid1NoReserved {s with external := r.kernel} ∧
      ((v = Errno.EBADF.result ∧ Pid1FdsEq s.external r.kernel ∧
          descriptorFile? s pid1 (raw.arg1.setWidth 32).toNat = none) ∨
       (v = 0 ∧ Pid1SlotFree {s with external := r.kernel} (raw.arg1.setWidth 32).toNat ∧
          Pid1FdsEqExcept (· = (raw.arg1.setWidth 32).toNat) s.external r.kernel ∧
          ∃ f, descriptorFile? s pid1 (raw.arg1.setWidth 32).toNat = some f)) := by
  have which : catalog.lookup 3 = some (Handler.returning fun raw =>
      Close.execute (Close.Arguments.decode raw)) := rfl
  obtain ⟨v, last, space, post, body, out, sweep, eq⟩ := Files.dispatch_return which ran
  let fd := (raw.arg1.setWidth 32).toNat
  suffices hbody : VM.NoKvm last.kernel ∧ OnlyVsockSockets last.kernel ∧
      Pid1NoReserved {s with external := last.kernel} ∧
      ((v = Errno.EBADF.result ∧ Pid1FdsEq s.external last.kernel ∧ descriptorFile? s pid1 fd = none) ∨
       (v = 0 ∧ Pid1SlotFree {s with external := last.kernel} fd ∧
          Pid1FdsEqExcept (· = fd) s.external last.kernel ∧
          ∃ f, descriptorFile? s pid1 fd = some f)) by
    obtain ⟨hk, hs, hnr, hres⟩ := hbody
    change Kvm.releaseUnheld space last = .ok ((), post) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ hk.allKvmReferenced] at sweep
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
    rw [eq]
    exact ⟨v, out, hk, hs, hnr, hres⟩
  rw [Close.execute_eq] at body
  unfold Close.executeE Close.Arguments.decode at body
  have body0 := Transfers.run_get_bind body
  obtain ⟨tbl, c1, gotTbl, body1⟩ := run_bind_ok body0
  obtain ⟨rfl, htblCur⟩ := Transfers.run_getFileTable gotTbl
  obtain ⟨ctx?, c2, gotCtx, body2⟩ := run_bind_ok body1
  have hc2 : c2.kernel = s.external := Walk.Reads.descriptor _ _ _ gotCtx
  cases ctx? with
  | none =>
    cases body2
    have hnone : descriptorFile? s pid1 fd = none := by
      unfold descriptorFile?
      cases hinit : s.external.task? pid1 with
      | none => rfl
      | some init =>
        cases hft : s.external.fileTable? init.fileTable with
        | none => rw [Option.bind_eq_bind, Option.bind_some, hft]; rfl
        | some ft =>
          have hftEq : ft = tbl := Option.some.inj (by
            simpa [KernelData.currentFileTable?, KernelData.currentTask?, cur, hinit, hft] using htblCur)
          subst hftEq
          simp only [hft, Option.bind_eq_bind, Option.bind_some]
          unfold descriptorContext? at gotCtx
          split at gotCtx
          · rename_i hget; change ft.descriptors.get? fd = none at hget; rw [hget]; rfl
          · rename_i entry hget
            change ft.descriptors.get? fd = some entry at hget
            rw [hget, Option.bind_some]
            split at gotCtx
            · rename_i hof; exact hof
            · cases gotCtx
    exact ⟨hc2 ▸ noKvm, hc2 ▸ sockets, hc2 ▸ noRes, .inl ⟨rfl, hc2 ▸ .refl _, hnone⟩⟩
  | some d =>
    dsimp only at body2
    have hdnum : d.descriptor = fd := Transfers.run_descriptorContext gotCtx
    obtain ⟨caller, c3, gotCaller, body3⟩ := run_bind_ok body2
    obtain ⟨rfl, hcaller⟩ := run_getCurrentTask gotCaller
    have hinit : s.external.task? pid1 = some caller := by
      simpa [KernelData.currentTask?, hc2, cur] using hcaller
    have htbl : s.external.fileTable? caller.fileTable = some tbl := by
      simpa [KernelData.currentFileTable?, KernelData.currentTask?, cur, hinit] using htblCur
    have hdesc : descriptorFile? s pid1 fd = some d.openFile := by
      simp only [descriptorFile?, Option.bind_eq_bind, hinit, htbl, Option.bind_some]
      rw [← hdnum, d.descriptorPresent, Option.bind_some]
      exact d.openFilePresent
    split at body3
    · obtain ⟨_, _, bad, _⟩ := run_bind_ok body3; cases bad
    · obtain ⟨ch, c4, hch, body4⟩ := run_bind_ok body3
      obtain ⟨pair, c5, heff, body5⟩ := run_bind_ok body4
      obtain ⟨res, evs⟩ := pair
      obtain ⟨_, c6, hmod, body6⟩ := run_bind_ok body5
      cases hmod
      cases body6
      have hclosed : (s.external.modifyFileTable caller.fileTable (·.erase fd)).releaseOpenFileCheckedE
          d.entry.openFileId = .ok (res.kernel, evs) ∧ res.value = 0 := by
        cases hE : Close.effectE s.external caller d ch with
        | error e => rw [hE] at heff; cases heff
        | ok p =>
          rw [hE] at heff
          cases heff
          obtain ⟨next, rfl, hrel⟩ := Close.effectE_ok hE
          simp only [hdnum] at hrel
          exact ⟨hrel, rfl⟩
      obtain ⟨hrel, hval⟩ := hclosed
      have hstep1 : Pid1FdsEqExcept (· = fd) s.external
          (s.external.modifyFileTable caller.fileTable (·.erase fd)) :=
        Pid1FdsEqExcept.erase_self s.external caller.fileTable fd
      have hnoKvm1 : VM.NoKvm (s.external.modifyFileTable caller.fileTable (·.erase fd)) :=
        ⟨noKvm.files, noKvm.vms⟩
      have hsock1 : OnlyVsockSockets (s.external.modifyFileTable caller.fileTable (·.erase fd)) :=
        sockets
      obtain ⟨hstep2, hnoKvm2, hsock2⟩ := Pid1FdsEq.releaseOpenFileChecked hnoKvm1 hsock1 hrel
      have hcomb := hstep1.trans_fdsEq hstep2
      have hnr1 : Pid1NoReserved {s with external := s.external.modifyFileTable caller.fileTable (·.erase fd)} :=
        hstep1.noReserved hinit htbl noRes
      have hnr2 : Pid1NoReserved {s with external := res.kernel} :=
        hcomb.noReserved hinit htbl noRes
      have hfree1 : Pid1SlotFree {s with external := s.external.modifyFileTable caller.fileTable (·.erase fd)} fd := by
        have htbl1 : (s.external.modifyFileTable caller.fileTable (·.erase fd)).fileTable? caller.fileTable =
            some (tbl.erase fd) := by
          rw [fileTable?_modifyFileTable, ite_eq_left rfl, htbl]; rfl
        refine hnr1.slotFree_of_desc_none hinit htbl1 ?_
        simp [FileTable.erase]
      have htbl1 : (s.external.modifyFileTable caller.fileTable (·.erase fd)).fileTable? caller.fileTable =
          some (tbl.erase fd) := by
        rw [fileTable?_modifyFileTable, ite_eq_left rfl, htbl]; rfl
      have hfree2 : Pid1SlotFree {s with external := res.kernel} fd :=
        (hstep2.slotFree_iff (s := {s with external := s.external.modifyFileTable caller.fileTable (·.erase fd)})
          (u := {s with external := res.kernel}) hinit htbl1 fd).mpr hfree1
      exact ⟨hnoKvm2, hsock2, hnr2, .inr ⟨hval, hfree2, hcomb, d.openFile, hdesc⟩⟩

private theorem reads_reservation (table : FileTable) (lim : Nat) (ceiling : Option Nat) (minFd : Nat) :
    Walk.Reads (DescriptorReservationChoice.read table lim ceiling minFd) := by
  unfold DescriptorReservationChoice.read
  repeat' first
    | with_reducible exact Walk.Reads.answer
    | with_reducible apply Walk.Reads.ret
    | with_reducible apply Walk.Reads.stop
    | with_reducible apply Walk.Reads.branch
    | with_reducible refine Walk.Reads.bind ?_ (fun _ => ?_)
    | split

/-- Exact effect of PID 1's `socket` (41) on `Syscalls.execute`. -/
theorem pid1_socket_execute {s : KernelState} {raw answers cpu r}
    (cur : s.external.current = some pid1)
    (noKvm : VM.NoKvm s.external) (noRes : Pid1NoReserved s)
    (ran : Syscalls.execute s.external 41 raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ VM.NoKvm r.kernel ∧
      Pid1NoReserved {s with external := r.kernel} ∧
      ((v.msb = true ∧ (v.setWidth 32).msb = true ∧ Pid1FdsEq s.external r.kernel) ∨
       (∃ fd id status, v = BitVec.ofNat 64 fd ∧
          (∀ init tbl, s.external.task? pid1 = some init → s.external.fileTable? init.fileTable = some tbl →
            tbl.occupied fd = false ∧ ∀ c < fd, tbl.occupied c = true) ∧
          descriptorFile? {s with external := r.kernel} pid1 fd = some ⟨.socket id, 0, status⟩ ∧
          Pid1FdsEqExcept (· = fd) s.external r.kernel)) := by
  have which : catalog.lookup 41 = some (Handler.returning fun raw =>
      Socket.Create.execute (Socket.Create.Arguments.decode raw)) := rfl
  obtain ⟨v, last, space, post, body, out, sweep, eq⟩ := Files.dispatch_return which ran
  suffices hbody : VM.NoKvm last.kernel ∧ Pid1NoReserved {s with external := last.kernel} ∧
      ((v.msb = true ∧ (v.setWidth 32).msb = true ∧ Pid1FdsEq s.external last.kernel) ∨
       (∃ fd id status, v = BitVec.ofNat 64 fd ∧
          (∀ init tbl, s.external.task? pid1 = some init → s.external.fileTable? init.fileTable = some tbl →
            tbl.occupied fd = false ∧ ∀ c < fd, tbl.occupied c = true) ∧
          descriptorFile? {s with external := last.kernel} pid1 fd = some ⟨.socket id, 0, status⟩ ∧
          Pid1FdsEqExcept (· = fd) s.external last.kernel)) by
    obtain ⟨hk, hnr, hres⟩ := hbody
    change Kvm.releaseUnheld space last = .ok ((), post) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ hk.allKvmReferenced] at sweep
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
    rw [eq]
    exact ⟨v, out, hk, hnr, hres⟩
  unfold Socket.Create.execute at body
  split at body
  · cases body
    exact ⟨noKvm, noRes, .inl ⟨errno_result_msb _, errno_result_low32_msb _, .refl _⟩⟩
  · obtain ⟨created?, c1, hsc, body⟩ := run_bind_ok body
    have hc1 : c1.kernel = s.external := Installs.Reads.sockCreate _ hsc
    cases created? with
    | error err =>
      cases body
      exact ⟨hc1 ▸ noKvm, hc1 ▸ noRes,
        .inl ⟨errno_result_msb _, errno_result_low32_msb _, hc1 ▸ .refl _⟩⟩
    | ok created =>
      dsimp only at body
      obtain ⟨tbl, c2, hgotTbl, body2⟩ := run_bind_ok body
      obtain ⟨rfl, htblCur⟩ := Transfers.run_getFileTable hgotTbl
      obtain ⟨lim, c3, hlim, body3⟩ := run_bind_ok body2
      have hc3 : c3.kernel = s.external := (Walk.Reads.limit RLIMIT_NOFILE hlim).trans hc1
      have body3' := Transfers.run_get_bind body3
      obtain ⟨resChoice, c4, hresCh, body4⟩ := run_bind_ok body3'
      have hc4 : c4.kernel = s.external := (reads_reservation _ _ _ _ hresCh).trans hc3
      cases resChoice with
      | failed failure =>
        cases body4
        exact ⟨hc4 ▸ noKvm, hc4 ▸ noRes,
          .inl ⟨errno_result_msb _, errno_result_low32_msb _, hc4 ▸ .refl _⟩⟩
      | reserved reservation =>
        obtain ⟨caller, c5, gt, body5⟩ := run_bind_ok body4
        obtain ⟨rfl, hct4⟩ := run_getCurrentTask gt
        obtain ⟨_, c6, halloc, body6⟩ := run_bind_ok body5
        have hk6 : c6.kernel = s.external :=
          (Walk.Reads.discard Installs.Reads.fileAllocError halloc).trans hc4
        have hinstRes : ∃ id status socks,
            last.kernel = ({c6.kernel with sockets := socks} : KernelData).installOpenFile
              caller.fileTable reservation.descriptor ⟨.socket id, 0, status⟩
              (Socket.Create.Arguments.decode raw).closeOnExec ∧
            v = BitVec.ofNat 64 reservation.descriptor := by
          have body7 := Transfers.run_get_bind body6
          try dsimp only at body7
          try split at body7
          obtain ⟨_, c7, hset, body8⟩ := run_bind_ok body7
          cases body8
          cases hset
          exact ⟨_, _, _, rfl, rfl⟩
        obtain ⟨id, status, socks, hc7, hv⟩ := hinstRes
        have hinit : s.external.task? pid1 = some caller := by
          simpa [KernelData.currentTask?, hc4, cur] using hct4
        have htbl : s.external.fileTable? caller.fileTable = some tbl := by
          simpa [KernelData.currentFileTable?, KernelData.currentTask?, hc1, cur, hinit] using htblCur
        have hnoKvm6 : VM.NoKvm c6.kernel := hk6 ▸ noKvm
        have hfds6 : Pid1FdsEq s.external c6.kernel := by rw [hk6]; exact .refl _
        have hnoKvm7 : VM.NoKvm last.kernel := by
          rw [hc7]
          refine ⟨?_, hnoKvm6.vms⟩
          intro oid f hf o ho
          rw [openFiles_installOpenFile] at hf
          split at hf
          · cases hf; cases ho
          · exact hnoKvm6.files oid f hf o ho
        have heq7 : Pid1FdsEqExcept (· = reservation.descriptor) s.external last.kernel := by
          rw [hc7]
          have h6 : Pid1FdsEq s.external {c6.kernel with sockets := socks} :=
            hfds6.trans (Pid1FdsEq.of_tables rfl rfl rfl)
          exact Pid1FdsEqExcept.fdsEq_trans h6 (Pid1FdsEqExcept.installOpenFile_self _ caller.fileTable reservation.descriptor _ _)
        have hnr7 : Pid1NoReserved {s with external := last.kernel} :=
          heq7.noReserved hinit htbl noRes
        have hlow : ∀ init ft, s.external.task? pid1 = some init → s.external.fileTable? init.fileTable = some ft →
            ft.occupied reservation.descriptor = false ∧ ∀ c < reservation.descriptor, ft.occupied c = true := by
          intro init ft hi hft
          obtain rfl := Option.some.inj (hinit.symm.trans hi)
          obtain rfl := Option.some.inj (htbl.symm.trans hft)
          exact lowestFree_spec (DescriptorReservation.lowest reservation)
        have hdesc7 : descriptorFile? {s with external := last.kernel} pid1 reservation.descriptor =
            some ⟨.socket id, 0, status⟩ := by
          rw [hc7]
          have hinit6 : ({c6.kernel with sockets := socks} : KernelData).task? pid1 = some caller := by
            change c6.kernel.task? pid1 = _
            rw [hk6]; exact hinit
          have htbl6 : ({c6.kernel with sockets := socks} : KernelData).fileTable? caller.fileTable =
              some tbl := by
            change c6.kernel.fileTable? caller.fileTable = _
            rw [hk6]; exact htbl
          rw [descriptorFile?_installed s {c6.kernel with sockets := socks} hinit6 htbl6, ite_eq_left rfl]
        exact ⟨hnoKvm7, hnr7, .inr ⟨reservation.descriptor, id, status, hv, hlow, hdesc7, heq7⟩⟩

/-- Retry lemma for `growingStacks` preserving both the returned value and final kernel. -/
theorem growing_result {α : Type} {op : SysM α} {P : KernelData → Prop} {Q : α → KernelData → Prop}
    (grow : ∀ k spId start count perm kind, P k → P (StackGrowth.grow k spId start count perm kind))
    (body : ∀ {ctx last v}, P ctx.kernel → op.run ctx = .ok (v, last) → Q v last.kernel)
    {ctx last v} (hP : P ctx.kernel) (ran : (growingStacks op).run ctx = .ok (v, last)) :
    Q v last.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran hP
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ (grow _ _ _ _ _ _ hP) _ ran
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, hlast⟩ := Prod.mk.inj (Except.ok.inj ran)
      have hker : last.kernel = mid.kernel := by rw [← hlast]
      rw [hker]
      exact body (ctx := { ctx with kernel := state, answers := answers, failedGrowths := some [] }) hP accepted
    · contradiction

/-- If an action never throws `Stop.input (ReplyError.grewStack ...)` from `ctx.kernel`,
`growingStacks` runs it directly on `ctx.kernel` with no stack growth. -/
theorem growing_direct {α : Type} {op : SysM α} {ctx last : Context} {v : α}
    (noGrow : ∀ (failed : List (AddressSpaceId × Nat)) (sid start count rem),
      op.run { ctx with failedGrowths := some failed } ≠
        .error (.input (.grewStack sid start count rem)))
    (ran : (growingStacks op).run ctx = .ok (v, last)) :
    ∃ mid, op.run { ctx with failedGrowths := some [] } = .ok (v, mid) ∧ mid.kernel = last.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  conv at ran => lhs; whnf
  split at ran
  · rename_i sid start count rem hbad
    exact (noGrow [] sid start count rem hbad).elim
  · rename_i val mid accepted
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    exact ⟨mid, accepted, rfl⟩
  · contradiction

private theorem allKvmReferenced_install {k : KernelData} (hk : VM.NoKvm k)
    (ftId : FileTableId) (fd : DescriptorNumber) (f : OpenFile) (flag : Bool)
    (noguest : ∀ o, f.target = .driver (.kvm o) → o.isVmOrVcpu = false) :
    (k.installOpenFile ftId fd f flag).allKvmReferenced = true := by
  let next := k.installOpenFile ftId fd f flag
  have vms : next.drivers.kvm.vms.toList = [] := hk.vms
  change next.allKvmReferenced = true
  simp only [KernelData.allKvmReferenced, vms, List.all_nil, Bool.and_true, List.all_eq_true]
  rintro ⟨key, opened⟩ mem
  have found : (k.openFiles.openFiles.insert k.freshOpenFile f)[key]? = some opened :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  have ordinary (o) (hit : opened.target = .driver (.kvm o)) : o.isVmOrVcpu = false := by
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; exact noguest o hit
    · exact (hk.files key opened found o hit).elim
  cases tag : opened.target with
  | driver d =>
    cases d with
    | kvm o => simp [OpenTarget.testKvmObject, ordinary o tag]
    | _ => rfl
  | _ => rfl

private theorem truncateFileContents_fields (k : KernelData) (file size : Nat) :
    let u := k.truncateFileContents file size
    u.tasks = k.tasks ∧ u.fileTables = k.fileTables ∧ u.openFiles = k.openFiles ∧
    u.drivers.kvm = k.drivers.kvm ∧ u.fileSystem.metadata = k.fileSystem.metadata := by
  unfold KernelData.truncateFileContents
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · unfold KernelData.syncFile; dsimp only; split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · split
      · unfold KernelData.fillHoles
        exact List.foldlRecOn
          (motive := fun (u : KernelData) => u.tasks = k.tasks ∧ u.fileTables = k.fileTables ∧
            u.openFiles = k.openFiles ∧ u.drivers.kvm = k.drivers.kvm ∧ u.fileSystem.metadata = k.fileSystem.metadata)
          _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ ih _ _ => by repeat' first | exact ih | split)
      · unfold KernelData.fillHoles
        exact List.foldlRecOn
          (motive := fun (u : KernelData) => u.tasks = k.tasks ∧ u.fileTables = k.fileTables ∧
            u.openFiles = k.openFiles ∧ u.drivers.kvm = k.drivers.kvm ∧ u.fileSystem.metadata = k.fileSystem.metadata)
          _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ ih _ _ => by repeat' first | exact ih | split)

private theorem truncateFile_fields (k : KernelData) (file size : Nat) (creds : Credentials) :
    let u := k.truncateFile file size creds
    u.tasks = k.tasks ∧ u.fileTables = k.fileTables ∧ u.openFiles = k.openFiles ∧ u.drivers.kvm = k.drivers.kvm := by
  unfold KernelData.truncateFile
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · have h := truncateFileContents_fields k file size
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Exact effect of PID 1's `open` (2) on `Syscalls.execute`. -/
theorem pid1_open_execute {s : KernelState} {raw answers cpu r}
    (cur : s.external.current = some pid1)
    (noKvm : VM.NoKvm s.external) (noRes : Pid1NoReserved s)
    (ran : Syscalls.execute s.external 2 raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ Pid1NoReserved {s with external := r.kernel} ∧
      ((v.msb = true ∧ (v.setWidth 32).msb = true ∧ Pid1FdsEq s.external r.kernel) ∨
       (∃ fd f, v = BitVec.ofNat 64 fd ∧
          (∀ init tbl, s.external.task? pid1 = some init → s.external.fileTable? init.fileTable = some tbl →
            tbl.occupied fd = false ∧ ∀ c < fd, tbl.occupied c = true) ∧
          descriptorFile? {s with external := r.kernel} pid1 fd = some f ∧
          Pid1FdsEqExcept (· = fd) s.external r.kernel)) := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨v, last, space, post, body, out, sweep, eq⟩ := Files.dispatch_return which ran
  let P (k : KernelData) : Prop :=
    Pid1FdsEq s.external k ∧ VM.NoKvm k ∧ k.current = some pid1 ∧ Pid1NoReserved {s with external := k}
  let Q (val : BitVec 64) (k : KernelData) : Prop :=
    k.allKvmReferenced = true ∧ Pid1NoReserved {s with external := k} ∧
    ((val.msb = true ∧ (val.setWidth 32).msb = true ∧ Pid1FdsEq s.external k) ∨
     (∃ fd f, val = BitVec.ofNat 64 fd ∧
        (∀ init tbl, s.external.task? pid1 = some init → s.external.fileTable? init.fileTable = some tbl →
          tbl.occupied fd = false ∧ ∀ c < fd, tbl.occupied c = true) ∧
        descriptorFile? {s with external := k} pid1 fd = some f ∧
        Pid1FdsEqExcept (· = fd) s.external k))
  have hbody : Q v last.kernel := by
    refine growing_result (P := P) (Q := Q) ?_ ?_ ⟨.refl _, noKvm, cur, noRes⟩ body
    · intro k spId start count perm kind ⟨hp, hk, hcur, hnr⟩
      refine ⟨hp.trans (Pid1FdsEq.grow k spId start count perm kind), ?_, ?_, ?_⟩
      · unfold StackGrowth.grow; split <;> exact ⟨hk.files, hk.vms⟩
      · unfold StackGrowth.grow; split <;> exact hcur
      · unfold StackGrowth.grow; split <;> exact hnr
    · intro ctx l val ⟨hp, hk, hcur, hnr⟩ hrun
      obtain ⟨rs, choice, ⟨mid, hres⟩, hker, hval⟩ := Files.open_run_effect hrun
      obtain ⟨_, caller, hct, _, hftId, _, htblCur, _⟩ := Files.open_resources_of_ok hres
      have hinitC : ctx.kernel.task? pid1 = some caller := by
        simpa [KernelData.currentTask?, hcur] using hct
      have htblC : ctx.kernel.fileTable? caller.fileTable = some rs.fileTable := by
        simpa [KernelData.currentFileTable?, KernelData.currentTask?, hcur, hinitC] using htblCur
      rw [hker, hval]
      cases choice with
      | openedExisting reservation _ _ file md _ _ target next got =>
        obtain rfl := Files.open_target_kernel got
        simp only [Open.effect]
        run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
          `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
        run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
          `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
        let midK := if ((Open.Arguments.decode raw).toRequest.truncates (ctx.kernel.fileSystem.isDeviceNode file) &&
            md.kind == FileKind.regular) = true then
          ctx.kernel.truncateFile file 0 rs.credentials else ctx.kernel
        have htrunc : midK.tasks = ctx.kernel.tasks ∧ midK.fileTables = ctx.kernel.fileTables ∧
            midK.openFiles = ctx.kernel.openFiles ∧ midK.drivers.kvm = ctx.kernel.drivers.kvm := by
          dsimp only [midK]; split
          · exact truncateFile_fields ctx.kernel file 0 rs.credentials
          · exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨htkT, hftT, hofT, hkvmT⟩ := htrunc
        have hnoKvmM : VM.NoKvm midK := ⟨hofT ▸ hk.files, hkvmT ▸ hk.vms⟩
        have hfdsM : Pid1FdsEq ctx.kernel midK := Pid1FdsEq.of_tables htkT hftT hofT
        let installedFile : OpenFile :=
          ⟨target, 0, Open.openStatus (Open.Arguments.decode raw).toRequest.flags⟩
        let cloexec : Bool := (Open.Arguments.decode raw).toRequest.flags &&& OpenFlags.O_CLOEXEC != 0
        have hall : (midK.installOpenFile rs.fileTableId reservation.descriptor installedFile cloexec).allKvmReferenced = true :=
          allKvmReferenced_install hnoKvmM _ _ installedFile cloexec (fun o ho => Files.open_target_no_guest got ho)
        have heq : Pid1FdsEqExcept (· = reservation.descriptor) s.external
            (midK.installOpenFile rs.fileTableId reservation.descriptor installedFile cloexec) :=
          Pid1FdsEqExcept.fdsEq_trans (hp.trans hfdsM) (Pid1FdsEqExcept.installOpenFile_self _ _ _ _ _)
        have hinitM : midK.task? pid1 = some caller := by simpa [KernelData.task?, htkT] using hinitC
        have htblM : midK.fileTable? caller.fileTable = some rs.fileTable := by
          simpa [KernelData.fileTable?, hftT] using htblC
        have hnr' : Pid1NoReserved {s with external := midK.installOpenFile rs.fileTableId reservation.descriptor installedFile cloexec} :=
          (Pid1FdsEqExcept.fdsEq_trans hfdsM (Pid1FdsEqExcept.installOpenFile_self _ _ _ _ _)).noReserved hinitC htblC hnr
        have hlow : ∀ init tbl, s.external.task? pid1 = some init → s.external.fileTable? init.fileTable = some tbl →
            tbl.occupied reservation.descriptor = false ∧ ∀ c < reservation.descriptor, tbl.occupied c = true := by
          intro init tbl hi hft
          obtain ⟨init', hi', hft', _⟩ := hp.task init hi
          obtain ⟨tbl', htbl', hd', hr'⟩ := hp.table init tbl hi hft
          obtain rfl := Option.some.inj (hinitC.symm.trans hi')
          obtain rfl := Option.some.inj ((hft'.symm ▸ htbl').symm.trans htblC)
          have hspec := lowestFree_spec (DescriptorReservation.lowest reservation)
          simpa only [FileTable.occupied, hd', hr'] using hspec
        have hdesc : descriptorFile? {s with external := midK.installOpenFile rs.fileTableId reservation.descriptor installedFile cloexec}
            pid1 reservation.descriptor = some installedFile := by
          rw [hftId, descriptorFile?_installed s midK hinitM htblM, ite_eq_left rfl]
        exact ⟨hall, hnr', .inr ⟨reservation.descriptor, installedFile, rfl, hlow, hdesc, heq⟩⟩
      | created reservation _ _ parent name parentMd _ inode _ =>
        simp only [Open.effect]
        run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
          `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
        run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
          `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
        dsimp only
        suffices ∀ (fs : FileSystem) (f : OpenFile) (flag : Bool),
            (∀ o, f.target = .driver (.kvm o) → o.isVmOrVcpu = false) →
            Q (BitVec.ofNat 64 reservation.descriptor)
              (({ctx.kernel with fileSystem := fs} : KernelData).installOpenFile
                rs.fileTableId reservation.descriptor f flag) by
          exact this _ _ _ (fun _ h => nomatch h)
        intro fs f flag hnog
        let midK : KernelData := {ctx.kernel with fileSystem := fs}
        have hnoKvmM : VM.NoKvm midK := ⟨hk.files, hk.vms⟩
        have hfdsM : Pid1FdsEq ctx.kernel midK := Pid1FdsEq.of_tables rfl rfl rfl
        have hall : (midK.installOpenFile rs.fileTableId reservation.descriptor f flag).allKvmReferenced = true :=
          allKvmReferenced_install hnoKvmM _ _ _ _ hnog
        have heq : Pid1FdsEqExcept (· = reservation.descriptor) s.external
            (midK.installOpenFile rs.fileTableId reservation.descriptor f flag) :=
          Pid1FdsEqExcept.fdsEq_trans (hp.trans hfdsM) (Pid1FdsEqExcept.installOpenFile_self _ _ _ _ _)
        have hnr' : Pid1NoReserved {s with external := midK.installOpenFile rs.fileTableId reservation.descriptor f flag} :=
          (Pid1FdsEqExcept.fdsEq_trans hfdsM (Pid1FdsEqExcept.installOpenFile_self _ _ _ _ _)).noReserved hinitC htblC hnr
        have hlow : ∀ init tbl, s.external.task? pid1 = some init → s.external.fileTable? init.fileTable = some tbl →
            tbl.occupied reservation.descriptor = false ∧ ∀ c < reservation.descriptor, tbl.occupied c = true := by
          intro init tbl hi hft
          obtain ⟨init', hi', hft', _⟩ := hp.task init hi
          obtain ⟨tbl', htbl', hd', hr'⟩ := hp.table init tbl hi hft
          obtain rfl := Option.some.inj (hinitC.symm.trans hi')
          obtain rfl := Option.some.inj ((hft'.symm ▸ htbl').symm.trans htblC)
          have hspec := lowestFree_spec (DescriptorReservation.lowest reservation)
          simpa only [FileTable.occupied, hd', hr'] using hspec
        have hdesc : descriptorFile? {s with external := midK.installOpenFile rs.fileTableId reservation.descriptor f flag}
            pid1 reservation.descriptor = some f := by
          rw [hftId, descriptorFile?_installed s midK hinitC htblC, ite_eq_left rfl]
        exact ⟨hall, hnr', .inr ⟨reservation.descriptor, f, rfl, hlow, hdesc, heq⟩⟩
      | failed err why =>
        simp only [Open.effect]
        have hfail : let kf := (privconst% LinuxUser.Syscalls.Files.Open
            LinuxUser.Syscalls.Files.Open.kernelAfterFailure) ctx.kernel why
            kf.tasks = ctx.kernel.tasks ∧ kf.fileTables = ctx.kernel.fileTables ∧
            kf.openFiles = ctx.kernel.openFiles ∧ kf.drivers.kvm = ctx.kernel.drivers.kvm := by
          cases why <;> try exact ⟨rfl, rfl, rfl, rfl⟩
          case truncation _ _ _ file _ _ _ _ _ st =>
            cases st <;> try exact ⟨rfl, rfl, rfl, rfl⟩
            have h := truncateFileContents_fields ctx.kernel file 0
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        obtain ⟨htkF, hftF, hofF, hkvmF⟩ := hfail
        have hnoKvmF : VM.NoKvm ((privconst% LinuxUser.Syscalls.Files.Open
            LinuxUser.Syscalls.Files.Open.kernelAfterFailure) ctx.kernel why) :=
          ⟨hofF ▸ hk.files, hkvmF ▸ hk.vms⟩
        have hfdsF : Pid1FdsEq ctx.kernel ((privconst% LinuxUser.Syscalls.Files.Open
            LinuxUser.Syscalls.Files.Open.kernelAfterFailure) ctx.kernel why) :=
          Pid1FdsEq.of_tables htkF hftF hofF
        exact ⟨hnoKvmF.allKvmReferenced,
          Pid1NoReserved.of_fdsEq hfdsF hinitC htblC hnr,
          .inl ⟨errno_result_msb err, errno_result_low32_msb err, hp.trans hfdsF⟩⟩
  obtain ⟨hall, hnr, hres⟩ := hbody
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ hall] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [eq]
  exact ⟨v, out, hnr, hres⟩

private theorem lookup_not_creatable {k : KernelData} {rs : Open.Resources} {req : Open.Request}
    {path : List UInt8} (noCreat : req.creates = false)
    {parent name md} (h : Open.lookup k rs req path = .creatable parent name md) : False := by
  unfold Open.lookup at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  · repeat' split at h <;> try cases h
  · simp [noCreat] at h

/-- Writable BSS addresses have full `accessiblePrefix`, so `checkUserAccess` never triggers
`StackGrowth` on them. -/
private theorem accessiblePrefix_of_bss {h s w} (inv : Invariant installed h s w)
    (cur : s.external.current = some pid1)
    {sp : AddressSpace} (hsp : s.external.space? ⟨0⟩ = some sp)
    (addr : BitVec 64) (len : Nat) (inBss : ∀ j < len, Pid1BssAddress (addr.toNat + j))
    (hupper : addr.toNat + len ≤ 0x554728) :
    sp.accessiblePrefix s.external.backing .write addr.toNat len = len := by
  let seg : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : seg ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨t, found, _⟩ := inv.endpoint.pid1Process.task
  have selected : s.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?, KernelData.currentTask?, cur, found, layout.taskSpace t found, hsp]
  have current : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, selected]
  rw [← current]
  apply VM.accessiblePrefix_of_accessible s.external addr len .Memory_Write (.inr rfl)
  · intro i before
    have ha := inBss i before
    let off := addr.toNat + i - 0x408000
    have inside : off < seg.memsz := by
      unfold Pid1BssAddress at ha; change addr.toNat + i - 0x408000 < 0x14c728; omega
    obtain ⟨here, m, p, atSpace, atByte, back, perms, _, _⟩ := layout.segment member inside
    cases Option.some.inj (hsp.symm.trans atSpace)
    have absolute : seg.vaddr + off = addr.toNat + i := by
      unfold Pid1BssAddress at ha; change 0x408000 + (addr.toNat + i - 0x408000) = _; omega
    rw [absolute] at atByte
    refine ⟨m, current ▸ atByte, ?_⟩
    have writable : m.permissions.write = true := by rw [perms]; dsimp [seg]; decide
    have anon := inv.endpoint.refined.machine.privateWrites.anonymous _ atSpace _ m atByte writable
    simp [AddressSpace.Mapping.pagePermissions, back, anon, perms, seg, AddressSpace.Permissions.allows,
      Machine.Platform.access, Loader.LoadSegment.permissions] <;> decide
  · change addr.toNat + len ≤ 2 ^ 47
    omega
  · intro a p offset located
    rw [current] at located
    exact (inv.endpoint.refined.machine.backingPages _ hsp).allocated _ _ (VM.location_backing_page located)

private theorem memoryFrame_fields {k u : KernelData} (f : Procs.MemoryFrame k u) :
    u.tasks = k.tasks ∧ u.fileTables = k.fileTables ∧ u.openFiles = k.openFiles ∧
    u.drivers.kvm = k.drivers.kvm ∧ u.current = k.current ∧ u.fileSystem = k.fileSystem ∧ u.pipes = k.pipes := by
  cases f; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem run_get_bind_err {α : Type} {f : Context → SysM α} {ctx : Context} {e : Stop}
    (h : (get >>= f).run ctx = .error e) : (f ctx).run ctx = .error e := by
  simpa only [StateT.run_bind, StateT.run_get, pure_bind] using h

private theorem run_ite_check_err {α : Type} {c : Bool} {a : SysM Unit} {b : SysM α}
    {ctx : Context} {e : Stop}
    (ha : ∀ {e'}, a.run ctx = .error e' → e' ≠ e)
    (haK : Walk.Reads a)
    (hb : ∀ {c'}, c'.kernel = ctx.kernel → b.run c' = .error e → False)
    (ran : (if c = true then a >>= fun _ => b else b).run ctx = .error e) : False := by
  split at ran
  · rw [StateT.run_bind] at ran
    cases r1 : a.run ctx with
    | error e' => rw [r1] at ran; cases ran; exact ha r1 rfl
    | ok p => rw [r1] at ran; exact hb (haK r1) ran
  · exact hb rfl ran

private theorem run_bind_error {α β : Type} {x : SysM α} {f : α → SysM β} {ctx : Context} {e : Stop}
    (h : (x >>= f).run ctx = .error e) :
    x.run ctx = .error e ∨ ∃ a mid, x.run ctx = .ok (a, mid) ∧ (f a).run mid = .error e := by
  rw [StateT.run_bind] at h
  cases hx : x.run ctx with
  | error e' => rw [hx] at h; cases h; exact .inl rfl
  | ok p => rw [hx] at h; exact .inr ⟨p.1, p.2, rfl, h⟩

private theorem readAnswer_noGrow {c : Context} {sid start count rem e}
    (hr : readAnswer.run c = .error e) : e ≠ .input (.grewStack sid start count rem) := by
  unfold readAnswer at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
  cases ha : c.answers with
  | nil => simp only [ha] at hr; cases hr; nofun
  | cons a rest => simp only [ha] at hr; cases hr

private theorem checkUserAccess_bss_noGrow {h s w} (inv : Invariant installed h s w)
    (cur : s.external.current = some pid1) {addr : BitVec 64} {len : Nat}
    (inBss : ∀ j < len, Pid1BssAddress (addr.toNat + j)) (hlen : 0 < len)
    {c : Context} (hkc : c.kernel = s.external) {sid start count rem e}
    (hr : (checkUserAccess .write addr.toNat (min len (Memory.Range.taskSize - addr.toNat))).run c = .error e) :
    e ≠ .input (.grewStack sid start count rem) := by
  have hmin : min len (Memory.Range.taskSize - addr.toNat) = len := by
    have h0 := inBss 0 hlen
    have hlast := inBss (len - 1) (by omega)
    unfold Pid1BssAddress at h0 hlast
    unfold Memory.Range.taskSize AddressSpace.userAddressLimit BackingStore.pageSize
    omega
  rw [hmin] at hr
  unfold checkUserAccess checkUserAccessFor at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hkc] at hr
  cases hct : s.external.currentTask? with
  | none =>
    simp only [hct] at hr
    cases hr
  | some task =>
    have hinit : s.external.task? pid1 = some task := by
      simpa [KernelData.currentTask?, cur] using hct
    have tsp : task.space = ⟨0⟩ := inv.endpoint.refined.machine.images.taskSpace task hinit
    simp only [hct] at hr
    have hr := run_get_bind_err hr
    split at hr
    · rw [StateT.run_bind] at hr; cases hr; nofun
    · revert hr
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
      intro hr
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hkc, tsp] at hr
      cases hsp : s.external.space? ⟨0⟩ with
      | none => simp [hsp] at hr; cases hr
      | some sp =>
        have hupper : addr.toNat + len ≤ 0x554728 := by
          have hlast := inBss (len - 1) (by omega)
          unfold Pid1BssAddress at hlast; omega
        have hacc := accessiblePrefix_of_bss inv cur hsp addr len inBss hupper
        simp [hsp, hacc] at hr; cases hr

private theorem writeUserBytes_bss_noGrow {h s w} (inv : Invariant installed h s w)
    (cur : s.external.current = some pid1) {addr : BitVec 64} {bytes : List UInt8}
    (inBss : ∀ j < bytes.length, Pid1BssAddress (addr.toNat + j)) (hlen : 0 < bytes.length)
    {c0 : Context} (hkc0 : c0.kernel = s.external) {sid start count rem e}
    (hr : (writeUserBytes addr bytes).run c0 = .error e) :
    e ≠ .input (.grewStack sid start count rem) := by
  intro heq
  subst heq
  unfold writeUserBytes at hr
  rw [StateT.run_bind] at hr
  cases hr1 : readAnswer.run c0 with
  | error e' =>
    rw [hr1] at hr; cases hr
    exact readAnswer_noGrow hr1 rfl
  | ok p =>
    obtain ⟨ans, c1⟩ := p
    rw [hr1] at hr
    have hkc1 : c1.kernel = s.external := (Walk.Reads.answer hr1).trans hkc0
    cases ans with
    | value cnt =>
      change (writeUserBytesWithCount addr bytes cnt false).run c1 = _ at hr
      unfold writeUserBytesWithCount at hr
      rcases run_bind_error hr with hr | ⟨_, _, _, bad⟩
      case inr => cases bad
      unfold writeUserBytesEnd at hr
      dsimp only at hr
      refine run_ite_check_err (checkUserAccess_bss_noGrow inv cur inBss hlen hkc1)
        (Walk.Reads.access _ _ _) (fun {c'} _ hr' => ?_) hr
      have hr' := run_get_bind_err hr'
      unfold getAddressSpace at hr'
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr'
      cases hsp : c'.kernel.currentSpace? with
      | none => simp only [hsp] at hr'; cases hr'
      | some sp' =>
        simp only [hsp, StateT.run_pure, pure_bind] at hr'
        split at hr'
        · split at hr'
          · rw [StateT.run_bind] at hr'; cases hr'
          · cases hr'
        · split at hr'
          · rw [StateT.run_bind] at hr'; cases hr'
          · split at hr'
            · rw [StateT.run_bind] at hr'
              cases hchk : (checkShortCopyFault cnt _).run c' with
              | ok q =>
                rw [hchk] at hr'
                simp only [setKernel] at hr'
                cases hr'
              | error e' =>
                rw [hchk] at hr'; cases hr'
                unfold checkShortCopyFault at hchk
                split at hchk
                · rw [StateT.run_bind] at hchk
                  cases h2 : readAnswer.run c' with
                  | error e'' => rw [h2] at hchk; cases hchk; exact readAnswer_noGrow h2 rfl
                  | ok q =>
                    obtain ⟨a', _⟩ := q
                    rw [h2] at hchk
                    dsimp only [bind, Except.bind] at hchk
                    cases a' <;> repeat' first | cases hchk | split at hchk
                · cases hchk
            · cases hr'
    | _ => cases hr

/-- lean-x86: the leading `ENFILE`/`ENOMEM` read of `pipe2` never asks for stack growth. -/
private theorem allocation_noGrowth : Files.NoGrowth Pipe.Allocation.read := by
  have discarded : Files.NoGrowth (Functor.discard readAnswer : SysM PUnit) := by
    rw [show (Functor.discard readAnswer : SysM PUnit) = (readAnswer >>= fun _ => pure ()) from rfl]
    exact Files.NoGrowth.bind Files.NoGrowth.answer (fun _ => Files.NoGrowth.pure _)
  unfold Pipe.Allocation.read readLeadingError? peekError? peekAnswer?
  repeat' ((try dsimp only) <;> first
    | with_reducible exact discarded
    | exact Files.NoGrowth.answer
    | exact Files.NoGrowth.get
    | exact Files.NoGrowth.invalid
    | exact Files.NoGrowth.missing
    | apply Files.NoGrowth.pure
    | apply Files.NoGrowth.branch
    | refine Files.NoGrowth.dependent (fun _ => ?_) (fun _ => ?_)
    | refine Files.NoGrowth.bind ?_ (fun _ => ?_)
    | split)

private theorem pipe2_noGrow {h s w} (inv : Invariant installed h s w)
    (cur : s.external.current = some pid1) {raw : RawArguments} {answers cpu}
    (inBss : ∀ j < 8, Pid1BssAddress (raw.arg1.toNat + j))
    (failed : List (AddressSpaceId × Nat)) (sid start count rem) :
    (Pipe.create raw.arg1 (raw.arg2.setWidth 32)).run
      { kernel := s.external, answers := answers, events := [], failedGrowths := some failed, cpu := cpu } ≠
      .error (.input (.grewStack sid start count rem)) := by
  intro hbad
  unfold Pipe.create at hbad
  split at hbad; · cases hbad
  dsimp only at hbad
  split at hbad; · rw [StateT.run_bind] at hbad; cases hbad
  split at hbad; · rw [StateT.run_bind] at hbad; cases hbad
  have hAfterAns : ∀ (c : Context), c.kernel = s.external →
      (do
        let table ← getFileTable
        let limit := (← resourceLimit RLIMIT_NOFILE).soft.toNat
        let ceiling := (← get).kernel.descriptorCeilingNat
        let closeOnExec := raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC != 0
        match ← DescriptorReservationChoice.read table limit ceiling 0 with
        | .failed failure => pure failure.error.toErrno.result
        | .reserved readEnd => do
          let taken := table.insert readEnd.descriptor ⟨(← get).kernel.freshOpenFile, closeOnExec⟩
          match ← DescriptorReservationChoice.read taken limit ceiling 0 with
          | .failed failure => pure failure.error.toErrno.result
          | .reserved writeEnd =>
            let result := littleEndianBytes readEnd.descriptor (Pipe.resultSize / 2) ++
              littleEndianBytes writeEnd.descriptor (Pipe.resultSize / 2)
            if !(← writeUserBytes raw.arg1 result) then pure Errno.EFAULT.result
            else do
              let fileTable := (← getCurrentTask).fileTable
              let id := (← get).kernel.freshPipe
              let status := raw.arg2.setWidth 32 &&& OpenFlags.O_NONBLOCK
              forIn [(readEnd.descriptor, OpenFlags.O_RDONLY), (writeEnd.descriptor, OpenFlags.O_WRONLY)]
                PUnit.unit fun (descriptor, access) _ => do
                  modifyKernel (·.installOpenFile fileTable descriptor ⟨.pipe id, 0, access ||| status⟩ closeOnExec)
                  pure (.yield ())
              modifyKernel fun kernel => { kernel with pipes := kernel.pipes.insert id {} }
              pure 0).run c ≠ .error (.input (.grewStack sid start count rem)) := by
    intro c hkc h
    have hreadsErr : ∀ {α : Type} {op : SysM α} {c0 : Context},
        (∀ {e}, op.run c0 = .error e → e ≠ .input (.grewStack sid start count rem)) →
        ∀ {β} {f : α → SysM β}, (op >>= f).run c0 = .error (.input (.grewStack sid start count rem)) →
        ∃ x c1, op.run c0 = .ok (x, c1) ∧ (f x).run c1 = .error (.input (.grewStack sid start count rem)) := by
      intro α op c0 hne β f he
      rw [StateT.run_bind] at he
      cases hr : op.run c0 with
      | error e => rw [hr] at he; cases he; exact (hne hr rfl).elim
      | ok p => rw [hr] at he; exact ⟨p.1, p.2, rfl, he⟩
    have hgetFT : ∀ {c0 e}, getFileTable.run c0 = .error e → e ≠ .input (.grewStack sid start count rem) := by
      intro c0 e hr; unfold getFileTable at hr; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
      split at hr <;> cases hr; nofun
    obtain ⟨tbl, c1, r1, h⟩ := hreadsErr hgetFT h
    have hkc1 : c1.kernel = s.external := (Walk.Reads.table r1).trans hkc
    have hlimE : ∀ {c0 e}, (resourceLimit RLIMIT_NOFILE).run c0 = .error e →
        e ≠ .input (.grewStack sid start count rem) := by
      intro c0 e hr; unfold resourceLimit getProcess Recorded.require liftRequire at hr
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
      cases hcp : c0.kernel.currentProcess? with
      | none => simp only [hcp] at hr; cases hr; nofun
      | some p =>
        simp only [hcp, StateT.run_pure, pure_bind] at hr
        cases hreq : (p.limits.limit RLIMIT_NOFILE).requireExcept
            (MissingFact.resourceLimit "file operation" RLIMIT_NOFILE) with
        | ok _ => simp only [hreq, StateT.run_pure] at hr; cases hr
        | error fact => simp only [hreq] at hr; cases hr; simp only [MissingFact.stop]; cases fact <;> nofun
    obtain ⟨lim, c2, r2, h⟩ := hreadsErr hlimE h
    have hkc2 : c2.kernel = s.external := (Walk.Reads.limit _ r2).trans hkc1
    have h := run_get_bind_err h
    have hresE : ∀ {tb li ce} {c0 : Context} {e},
        (DescriptorReservationChoice.read tb li ce 0).run c0 = .error e →
        e ≠ .input (.grewStack sid start count rem) := by
      intro tb li ce c0 e hr
      unfold DescriptorReservationChoice.read at hr
      rw [StateT.run_bind] at hr
      cases h1 : readAnswer.run c0 with
      | error e' => rw [h1] at hr; cases hr; exact readAnswer_noGrow h1
      | ok p =>
        obtain ⟨a, _⟩ := p
        rw [h1] at hr
        dsimp only [bind, Except.bind] at hr
        cases a <;> repeat' first | (cases hr; try nofun) | split at hr
    obtain ⟨rc1, c3, r3, h⟩ := hreadsErr hresE h
    have hkc3 : c3.kernel = s.external := (reads_reservation _ _ _ _ r3).trans hkc2
    cases rc1 with
    | failed _ => cases h
    | reserved rdEnd =>
      have h := run_get_bind_err h
      obtain ⟨rc2, c4, r4, h⟩ := hreadsErr hresE h
      have hkc4 : c4.kernel = s.external := (reads_reservation _ _ _ _ r4).trans hkc3
      cases rc2 with
      | failed _ => cases h
      | reserved wrEnd =>
        have hlen : (littleEndianBytes rdEnd.descriptor (Pipe.resultSize / 2) ++
            littleEndianBytes wrEnd.descriptor (Pipe.resultSize / 2)).length = 8 := by
          simp [Pipe.resultSize, littleEndianBytes]
        have hwbE : ∀ {e}, (writeUserBytes raw.arg1
            (littleEndianBytes rdEnd.descriptor (Pipe.resultSize / 2) ++
              littleEndianBytes wrEnd.descriptor (Pipe.resultSize / 2))).run c4 = .error e →
            e ≠ .input (.grewStack sid start count rem) :=
          fun hr => writeUserBytes_bss_noGrow inv cur
            (fun j hj => inBss j (hlen ▸ hj)) (by omega) hkc4 hr
        obtain ⟨ok, c5, r5, h⟩ := hreadsErr hwbE h
        split at h
        · cases h
        · unfold getCurrentTask modifyKernel at h
          simp only [List.forIn_cons, List.forIn_nil, StateT.run_bind, StateT.run_get,
            StateT.run_pure, pure_bind] at h
          split at h <;> cases h
  rcases run_bind_error hbad with hal | ⟨al, c0, hal, hbad⟩
  · exact allocation_noGrowth _ _ _ _ _ hal
  · have hkc0 : c0.kernel = s.external := Walk.Reads.allocation hal
    cases al with
    | failed _ _ => cases hbad
    | allocated => exact hAfterAns c0 hkc0 hbad

private def kdesc? (k : KernelData) (tid : Tid) (n : DescriptorNumber) : Option OpenFile :=
  (k.task? tid).bind fun task =>
    (k.fileTable? task.fileTable).bind fun table =>
      (table.descriptors.get? n).bind fun entry =>
        k.openFiles.openFiles.get? entry.openFileId

private theorem kdesc?_installed (k : KernelData) {init : Task} {tbl : FileTable}
    (hinit : k.task? pid1 = some init) (htbl : k.fileTable? init.fileTable = some tbl)
    (fd : DescriptorNumber) (f : OpenFile) (flag : Bool) (d : DescriptorNumber) :
    kdesc? (k.installOpenFile init.fileTable fd f flag) pid1 d =
      if d = fd then some f else kdesc? k pid1 d := by
  have htbl' := fileTable?_installed k htbl fd f flag
  have hinit' : (k.installOpenFile init.fileTable fd f flag).task? pid1 = some init := hinit
  simp only [kdesc?, hinit', htbl', hinit, htbl, Option.bind_some]
  by_cases h : d = fd
  · subst h
    simp only [ite_true, FileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self,
      Option.bind_some, KernelData.installOpenFile]
  · simp only [ite_eq_right h, FileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
      Nat.compare_eq_eq, ite_eq_right (Ne.symm h)]
    cases hget : tbl.descriptors[d]? with
    | none => rfl
    | some entry =>
      simp only [Option.bind_some]
      have hne : entry.openFileId ≠ k.freshOpenFile :=
        LinuxUserProofs.VM.descriptor_ne_freshOpenFile htbl (by simpa [Std.TreeMap.get?_eq_getElem?] using hget)
      rw [← Std.TreeMap.get?_eq_getElem?, ← Std.TreeMap.get?_eq_getElem?, openFiles_installOpenFile,
        ite_eq_right hne]

/-- Pure `KernelData` postcondition for `pipe2` (avoids expanding the 100-field `KernelState` struct). -/
private def Pipe2Post (k u : KernelData) (raw : RawArguments) (v : BitVec 64) : Prop :=
  VM.NoKvm u ∧
  (∀ init ft, u.task? pid1 = some init → u.fileTable? init.fileTable = some ft → ft.reserved = ∅) ∧
  ((v.msb = true ∧ (v.setWidth 32).msb = true ∧ Pid1FdsEq k u ∧
    (u = k ∨
     ∃ rd wr count, count < 8 ∧
      (∀ init tbl, k.task? pid1 = some init → k.fileTable? init.fileTable = some tbl →
        tbl.occupied rd = false ∧ (∀ c < rd, tbl.occupied c = true) ∧
        (tbl.insert rd ⟨k.freshOpenFile, raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC != 0⟩).occupied wr = false ∧
        (∀ c < wr, (tbl.insert rd ⟨k.freshOpenFile, raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC != 0⟩).occupied c = true)) ∧
      k.copyToUser raw.arg1.toNat ((littleEndianBytes rd 4 ++ littleEndianBytes wr 4).take count) = some u)) ∨
   (v = 0 ∧ ∃ rd wr id mid,
      (∀ init tbl, k.task? pid1 = some init → k.fileTable? init.fileTable = some tbl →
        tbl.occupied rd = false ∧ (∀ c < rd, tbl.occupied c = true) ∧
        (tbl.insert rd ⟨k.freshOpenFile, raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC != 0⟩).occupied wr = false ∧
        (∀ c < wr, (tbl.insert rd ⟨k.freshOpenFile, raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC != 0⟩).occupied c = true)) ∧
      rd ≠ wr ∧
      k.copyToUser raw.arg1.toNat (littleEndianBytes rd 4 ++ littleEndianBytes wr 4) = some mid ∧
      u.spaces = mid.spaces ∧ u.backing = mid.backing ∧
      u.tasks = mid.tasks ∧ u.fileSystem = mid.fileSystem ∧
      kdesc? u pid1 rd =
        some ⟨.pipe id, 0, OpenFlags.O_RDONLY ||| ((raw.arg2.setWidth 32) &&& OpenFlags.O_NONBLOCK)⟩ ∧
      kdesc? u pid1 wr =
        some ⟨.pipe id, 0, OpenFlags.O_WRONLY ||| ((raw.arg2.setWidth 32) &&& OpenFlags.O_NONBLOCK)⟩ ∧
      Pid1FdsEqExcept (fun n => n = rd ∨ n = wr) k u))

private theorem noKvm_installOpenFile_pipe {k : KernelData} (noKvm : VM.NoKvm k)
    (ftId : FileTableId) (fd : DescriptorNumber) (id : PipeId) (st : BitVec 32) (flag : Bool) :
    VM.NoKvm (k.installOpenFile ftId fd ⟨.pipe id, 0, st⟩ flag) := by
  refine ⟨?_, noKvm.vms⟩
  intro oid f hf o ho
  rw [openFiles_installOpenFile] at hf
  split at hf
  · cases hf; cases ho
  · exact noKvm.files oid f hf o ho

private theorem pipe2_compose {k k5 k1 k2 k3 : KernelData} {caller : Task} {tbl : FileTable}
    {rd wr : DescriptorNumber} {flags : BitVec 32} {id : PipeId}
    (hinit0 : k.task? pid1 = some caller) (htbl0 : k.fileTable? caller.fileTable = some tbl)
    (hinit5 : k5.task? pid1 = some caller) (htbl5 : k5.fileTable? caller.fileTable = some tbl)
    (hnoKvm5 : VM.NoKvm k5) (hfds5 : Pid1FdsEq k k5)
    (hnoRes : ∀ init ft, k.task? pid1 = some init → k.fileTable? init.fileTable = some ft → ft.reserved = ∅)
    (hne : rd ≠ wr)
    (hk1 : k1 = k5.installOpenFile caller.fileTable rd
      ⟨.pipe id, 0, OpenFlags.O_RDONLY ||| (flags &&& OpenFlags.O_NONBLOCK)⟩
      (flags &&& OpenFlags.O_CLOEXEC != 0))
    (hk2 : k2 = k1.installOpenFile caller.fileTable wr
      ⟨.pipe id, 0, OpenFlags.O_WRONLY ||| (flags &&& OpenFlags.O_NONBLOCK)⟩
      (flags &&& OpenFlags.O_CLOEXEC != 0))
    (hk3 : k3 = { k2 with pipes := k2.pipes.insert id {} }) :
    VM.NoKvm k3 ∧
    (∀ init ft, k3.task? pid1 = some init → k3.fileTable? init.fileTable = some ft → ft.reserved = ∅) ∧
    k3.spaces = k5.spaces ∧ k3.backing = k5.backing ∧
    k3.tasks = k5.tasks ∧ k3.fileSystem = k5.fileSystem ∧
    kdesc? k3 pid1 rd = some ⟨.pipe id, 0, OpenFlags.O_RDONLY ||| (flags &&& OpenFlags.O_NONBLOCK)⟩ ∧
    kdesc? k3 pid1 wr = some ⟨.pipe id, 0, OpenFlags.O_WRONLY ||| (flags &&& OpenFlags.O_NONBLOCK)⟩ ∧
    Pid1FdsEqExcept (fun n => n = rd ∨ n = wr) k k3 := by
  let flag := flags &&& OpenFlags.O_CLOEXEC != 0
  let st := flags &&& OpenFlags.O_NONBLOCK
  let f1 : OpenFile := ⟨.pipe id, 0, OpenFlags.O_RDONLY ||| st⟩
  let f2 : OpenFile := ⟨.pipe id, 0, OpenFlags.O_WRONLY ||| st⟩
  have hnoKvm1 : VM.NoKvm k1 := hk1 ▸ noKvm_installOpenFile_pipe hnoKvm5 caller.fileTable rd id (OpenFlags.O_RDONLY ||| st) flag
  have hnoKvm2 : VM.NoKvm k2 := hk2 ▸ noKvm_installOpenFile_pipe hnoKvm1 caller.fileTable wr id (OpenFlags.O_WRONLY ||| st) flag
  have hnoKvm3 : VM.NoKvm k3 := hk3 ▸ ⟨hnoKvm2.files, hnoKvm2.vms⟩
  have heq1 : Pid1FdsEqExcept (· = rd) k5 k1 :=
    hk1 ▸ Pid1FdsEqExcept.installOpenFile_self k5 caller.fileTable rd f1 flag
  have heq2 : Pid1FdsEqExcept (· = wr) k1 k2 :=
    hk2 ▸ Pid1FdsEqExcept.installOpenFile_self k1 caller.fileTable wr f2 flag
  have heq23 : Pid1FdsEq k2 k3 := hk3 ▸ Pid1FdsEq.of_tables rfl rfl rfl
  have heq3 : Pid1FdsEqExcept (fun n => n = rd ∨ n = wr) k k3 :=
    (Pid1FdsEqExcept.fdsEq_trans hfds5 (heq1.trans heq2)).trans_fdsEq heq23
  have hnr3 : ∀ init ft, k3.task? pid1 = some init → k3.fileTable? init.fileTable = some ft → ft.reserved = ∅ := by
    intro init ft hi hft
    obtain ⟨init', hi', hftId, _⟩ := heq3.task caller hinit0
    obtain ⟨tbl', htbl', _, hres'⟩ := heq3.table caller tbl hinit0 htbl0
    obtain rfl := Option.some.inj (hi'.symm.trans hi)
    obtain rfl := Option.some.inj ((hftId.symm ▸ htbl').symm.trans hft)
    rw [hres']
    exact hnoRes caller tbl hinit0 htbl0
  have hsp : k3.spaces = k5.spaces := (hk3 ▸ rfl : k3.spaces = k2.spaces).trans
    ((hk2 ▸ rfl : k2.spaces = k1.spaces).trans (hk1 ▸ rfl))
  have hbk : k3.backing = k5.backing := (hk3 ▸ rfl : k3.backing = k2.backing).trans
    ((hk2 ▸ rfl : k2.backing = k1.backing).trans (hk1 ▸ rfl))
  have htk : k3.tasks = k5.tasks := (hk3 ▸ rfl : k3.tasks = k2.tasks).trans
    ((hk2 ▸ rfl : k2.tasks = k1.tasks).trans (hk1 ▸ rfl))
  have hfs : k3.fileSystem = k5.fileSystem := (hk3 ▸ rfl : k3.fileSystem = k2.fileSystem).trans
    ((hk2 ▸ rfl : k2.fileSystem = k1.fileSystem).trans (hk1 ▸ rfl))
  have hinit1 : k1.task? pid1 = some caller := by
    have ht1 : k1.tasks = k5.tasks := hk1 ▸ rfl
    simpa only [KernelData.task?, ht1] using hinit5
  have htbl1 : k1.fileTable? caller.fileTable = some (tbl.insert rd ⟨k5.freshOpenFile, flag⟩) :=
    hk1 ▸ fileTable?_installed k5 htbl5 rd f1 flag
  have hdesc1 : kdesc? k1 pid1 rd = some f1 := by
    rw [hk1, kdesc?_installed k5 hinit5 htbl5, ite_eq_left rfl]
  have hdesc2Rd : kdesc? k2 pid1 rd = some f1 := by
    rw [hk2, kdesc?_installed k1 hinit1 htbl1, ite_eq_right hne]
    exact hdesc1
  have hdesc2Wr : kdesc? k2 pid1 wr = some f2 := by
    rw [hk2, kdesc?_installed k1 hinit1 htbl1, ite_eq_left rfl]
  have hkdesc3 : ∀ d, kdesc? k3 pid1 d = kdesc? k2 pid1 d := fun d => by rw [hk3]; rfl
  exact ⟨hnoKvm3, hnr3, hsp, hbk, htk, hfs, (hkdesc3 rd).trans hdesc2Rd, (hkdesc3 wr).trans hdesc2Wr, heq3⟩

private theorem run_pipe2_forIn {c : Context} {ftId : FileTableId}
    {rd wr : DescriptorNumber} {id : PipeId} {st : BitVec 32} {flag : Bool} {v midCtx}
    (h : (do
      forIn [(rd, OpenFlags.O_RDONLY), (wr, OpenFlags.O_WRONLY)]
        PUnit.unit fun x _ =>
        match x with
        | (descriptor, access) => do
          modifyKernel (·.installOpenFile ftId descriptor ⟨.pipe id, 0, access ||| st⟩ flag)
          pure (ForInStep.yield PUnit.unit)
      modifyKernel fun kernel => { kernel with pipes := kernel.pipes.insert id {} }
      pure (0 : BitVec 64)).run c = .ok (v, midCtx)) :
    v = 0 ∧
    ∃ k1 k2,
      k1 = c.kernel.installOpenFile ftId rd ⟨.pipe id, 0, OpenFlags.O_RDONLY ||| st⟩ flag ∧
      k2 = k1.installOpenFile ftId wr ⟨.pipe id, 0, OpenFlags.O_WRONLY ||| st⟩ flag ∧
      midCtx.kernel = { k2 with pipes := k2.pipes.insert id {} } := by
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind] at h
  obtain ⟨_, c1, r1, h1⟩ := run_bind_ok h
  obtain ⟨_, c2, r2, h2⟩ := run_bind_ok h1
  obtain ⟨_, c3, r3, h3⟩ := run_bind_ok h2
  have hr1 : c1.kernel = c.kernel.installOpenFile ftId rd ⟨.pipe id, 0, OpenFlags.O_RDONLY ||| st⟩ flag := by
    cases r1; rfl
  have hr2 : c2.kernel = c1.kernel.installOpenFile ftId wr ⟨.pipe id, 0, OpenFlags.O_WRONLY ||| st⟩ flag := by
    cases r2; rfl
  have hr3 : c3.kernel = { c2.kernel with pipes := c2.kernel.pipes.insert id {} } := by
    cases r3; rfl
  cases h3
  exact ⟨rfl, c1.kernel, c2.kernel, hr1, hr2, hr3⟩

/-- Pure `KernelData` walk of `Pipe.create` (no `KernelState` in context). -/
private theorem pipe2_direct {k : KernelData} {raw : RawArguments} {answers cpu v midCtx}
    (cur : k.current = some pid1) (noKvm : VM.NoKvm k)
    (noRes : ∀ init ft, k.task? pid1 = some init → k.fileTable? init.fileTable = some ft → ft.reserved = ∅)
    (body : (Pipe.create raw.arg1 (raw.arg2.setWidth 32)).run
      { kernel := k, answers := answers, events := [], failedGrowths := some [], cpu := cpu } = .ok (v, midCtx)) :
    Pipe2Post k midCtx.kernel raw v := by
  unfold Pipe.create at body
  split at body
  · cases body
    exact ⟨noKvm, noRes, .inl ⟨errno_result_msb _, errno_result_low32_msb _, .refl _, .inl rfl⟩⟩
  dsimp only at body
  split at body
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok body; cases bad
  split at body
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok body; cases bad
  obtain ⟨al, c0, r0, h0⟩ := run_bind_ok body
  have hkc0 : c0.kernel = k := Walk.Reads.allocation r0
  cases al
  case failed err _ =>
    cases h0
    exact ⟨hkc0 ▸ noKvm, hkc0 ▸ noRes,
      .inl ⟨errno_result_msb err, errno_result_low32_msb err, hkc0 ▸ .refl _, .inl hkc0⟩⟩
  try dsimp only at h0
  obtain ⟨tbl, c1, r1, h1⟩ := run_bind_ok h0
  obtain ⟨rfl, htblCur⟩ := Transfers.run_getFileTable r1
  rw [hkc0] at htblCur
  obtain ⟨lim, c2, r2, h2⟩ := run_bind_ok h1
  have hkc2 : c2.kernel = k := (Walk.Reads.limit RLIMIT_NOFILE r2).trans hkc0
  have h2' := Transfers.run_get_bind h2
  obtain ⟨rc1, c3, r3, h3⟩ := run_bind_ok h2'
  have hkc3 : c3.kernel = k := (reads_reservation _ _ _ _ r3).trans hkc2
  cases rc1 with
  | failed failure =>
    cases h3
    exact ⟨hkc3 ▸ noKvm, hkc3 ▸ noRes,
      .inl ⟨errno_result_msb _, errno_result_low32_msb _, hkc3 ▸ .refl _, .inl hkc3⟩⟩
  | reserved rdEnd =>
    have h3' := Transfers.run_get_bind h3
    obtain ⟨rc2, c4, r4, h4⟩ := run_bind_ok h3'
    have hkc4 : c4.kernel = k := (reads_reservation _ _ _ _ r4).trans hkc3
    cases rc2 with
    | failed failure =>
      cases h4
      exact ⟨hkc4 ▸ noKvm, hkc4 ▸ noRes,
        .inl ⟨errno_result_msb _, errno_result_low32_msb _, hkc4 ▸ .refl _, .inl hkc4⟩⟩
    | reserved wrEnd =>
      have hlow : ∀ init ft, k.task? pid1 = some init → k.fileTable? init.fileTable = some ft →
          ft.occupied rdEnd.descriptor = false ∧ (∀ d < rdEnd.descriptor, ft.occupied d = true) ∧
          (ft.insert rdEnd.descriptor ⟨k.freshOpenFile, raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC != 0⟩).occupied wrEnd.descriptor = false ∧
          (∀ d < wrEnd.descriptor, (ft.insert rdEnd.descriptor ⟨k.freshOpenFile, raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC != 0⟩).occupied d = true) := by
        intro init ft hi hft
        have hftEq : ft = tbl := Option.some.inj (by
          simpa [KernelData.currentFileTable?, KernelData.currentTask?, cur, hi, hft] using htblCur)
        subst hftEq
        have hl1 := lowestFree_spec (DescriptorReservation.lowest rdEnd)
        have hl2 := lowestFree_spec (DescriptorReservation.lowest wrEnd)
        have hfresh : c3.kernel.freshOpenFile = k.freshOpenFile := by rw [hkc3]
        exact ⟨hl1.1, hl1.2, by simpa only [hfresh] using hl2.1, by simpa only [hfresh] using hl2.2⟩
      have hne : rdEnd.descriptor ≠ wrEnd.descriptor := by
        have hl2 := (lowestFree_spec (DescriptorReservation.lowest wrEnd)).1
        rw [occupied_insert] at hl2
        intro eq; rw [← eq] at hl2; simp at hl2
      obtain ⟨ok, c5, r5, h5⟩ := run_bind_ok h4
      have hlen : (littleEndianBytes rdEnd.descriptor (Pipe.resultSize / 2) ++
          littleEndianBytes wrEnd.descriptor (Pipe.resultSize / 2)).length = 8 := by
        simp [Pipe.resultSize, littleEndianBytes]
      have hwb := writeUserBytes_effect r5
      rw [hkc4] at hwb
      cases ok with
      | false =>
        cases h5
        rcases hwb with ⟨_, hk5⟩ | ⟨cnt, hle, hcp, hok⟩
        · exact ⟨hk5 ▸ noKvm, hk5 ▸ noRes,
            .inl ⟨errno_result_msb _, errno_result_low32_msb _, hk5 ▸ .refl _, .inl hk5⟩⟩
        · have hlt : cnt < 8 := by
            rw [hlen] at hle hok
            have : cnt ≠ 8 := by intro eq; rw [eq] at hok; simp at hok
            omega
          have hmf := Procs.MemoryFrame.copy hcp
          have hf := memoryFrame_fields hmf
          have hfds5 : Pid1FdsEq k midCtx.kernel := Pid1FdsEq.of_memory hmf
          have hnoKvm5 : VM.NoKvm midCtx.kernel := ⟨hf.2.2.1 ▸ noKvm.files, hf.2.2.2.1 ▸ noKvm.vms⟩
          have hnr5 : ∀ init ft, midCtx.kernel.task? pid1 = some init →
              midCtx.kernel.fileTable? init.fileTable = some ft → ft.reserved = ∅ := by
            intro init ft hi hft
            exact noRes init ft (by simpa [KernelData.task?, hf.1] using hi)
              (by simpa [KernelData.fileTable?, hf.2.1] using hft)
          exact ⟨hnoKvm5, hnr5, .inl ⟨errno_result_msb _, errno_result_low32_msb _, hfds5,
            .inr ⟨rdEnd.descriptor, wrEnd.descriptor, cnt, hlt, hlow, hcp⟩⟩⟩
      | true =>
        rcases hwb with ⟨hbad, _⟩ | ⟨cnt, hle, hcp, hok⟩
        · cases hbad
        · rw [hlen] at hle hok
          have hcnt : cnt = 8 := by simpa using hok.symm
          subst hcnt
          have htake : (littleEndianBytes rdEnd.descriptor 4 ++ littleEndianBytes wrEnd.descriptor 4).take 8 =
              littleEndianBytes rdEnd.descriptor 4 ++ littleEndianBytes wrEnd.descriptor 4 :=
            List.take_of_length_le (by simp [littleEndianBytes])
          change k.copyToUser raw.arg1.toNat
            ((littleEndianBytes rdEnd.descriptor 4 ++ littleEndianBytes wrEnd.descriptor 4).take 8) = some c5.kernel at hcp
          rw [htake] at hcp
          have hmf := Procs.MemoryFrame.copy hcp
          have hf := memoryFrame_fields hmf
          have hfds5 : Pid1FdsEq k c5.kernel := Pid1FdsEq.of_memory hmf
          have hnoKvm5 : VM.NoKvm c5.kernel := ⟨hf.2.2.1 ▸ noKvm.files, hf.2.2.2.1 ▸ noKvm.vms⟩
          obtain ⟨caller, c6, r6, h6⟩ := run_bind_ok h5
          obtain ⟨hc6, hct5⟩ := run_getCurrentTask r6
          rw [hc6] at h6
          have h6' := Transfers.run_get_bind h6
          obtain ⟨hv0, k1, k2, hk1, hk2, hk3⟩ := run_pipe2_forIn h6'
          have hinit5 : c5.kernel.task? pid1 = some caller := by
            simpa [KernelData.currentTask?, hf.2.2.2.2.1, cur] using hct5
          have hinit0 : k.task? pid1 = some caller := by
            simpa [KernelData.task?, hf.1] using hinit5
          have htbl0 : k.fileTable? caller.fileTable = some tbl := by
            simpa [KernelData.currentFileTable?, KernelData.currentTask?, cur, hinit0] using htblCur
          have htbl5 : c5.kernel.fileTable? caller.fileTable = some tbl := by
            simpa [KernelData.fileTable?, hf.2.1] using htbl0
          obtain ⟨hnoKvm3, hnr3, hsp, hbk, htk, hfs, hdescRd, hdescWr, heq3⟩ :=
            pipe2_compose (flags := raw.arg2.setWidth 32) (id := c5.kernel.freshPipe)
              hinit0 htbl0 hinit5 htbl5 hnoKvm5 hfds5 noRes hne hk1 hk2 hk3
          exact ⟨hnoKvm3, hnr3, .inr ⟨hv0, rdEnd.descriptor, wrEnd.descriptor, c5.kernel.freshPipe, c5.kernel,
            hlow, hne, hcp, hsp, hbk, htk, hfs, hdescRd, hdescWr, heq3⟩⟩

/-- Exact effect of PID 1's `pipe2` (293) on `Syscalls.execute` when the 8-byte output buffer
`[raw.arg1, raw.arg1 + 8)` lies inside PID 1's writable BSS. -/
theorem pid1_pipe2_execute {h s w} {raw answers cpu r}
    (inv : Invariant installed h s w)
    (cur : s.external.current = some pid1)
    (noKvm : VM.NoKvm s.external) (noRes : Pid1NoReserved s)
    (inBss : ∀ j < 8, Pid1BssAddress (raw.arg1.toNat + j))
    (ran : Syscalls.execute s.external 293 raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ VM.NoKvm r.kernel ∧ Pid1NoReserved {s with external := r.kernel} ∧
      ((v.msb = true ∧ (v.setWidth 32).msb = true ∧ Pid1FdsEq s.external r.kernel ∧
        (r.kernel = s.external ∨
         ∃ rd wr count, count < 8 ∧
          (∀ init tbl, s.external.task? pid1 = some init → s.external.fileTable? init.fileTable = some tbl →
            tbl.occupied rd = false ∧ (∀ c < rd, tbl.occupied c = true) ∧
            (tbl.insert rd ⟨s.external.freshOpenFile, raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC != 0⟩).occupied wr = false ∧
            (∀ c < wr, (tbl.insert rd ⟨s.external.freshOpenFile, raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC != 0⟩).occupied c = true)) ∧
          s.external.copyToUser raw.arg1.toNat ((littleEndianBytes rd 4 ++ littleEndianBytes wr 4).take count) = some r.kernel)) ∨
       (v = 0 ∧ ∃ rd wr id mid,
          (∀ init tbl, s.external.task? pid1 = some init → s.external.fileTable? init.fileTable = some tbl →
            tbl.occupied rd = false ∧ (∀ c < rd, tbl.occupied c = true) ∧
            (tbl.insert rd ⟨s.external.freshOpenFile, raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC != 0⟩).occupied wr = false ∧
            (∀ c < wr, (tbl.insert rd ⟨s.external.freshOpenFile, raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC != 0⟩).occupied c = true)) ∧
          rd ≠ wr ∧
          s.external.copyToUser raw.arg1.toNat (littleEndianBytes rd 4 ++ littleEndianBytes wr 4) = some mid ∧
          r.kernel.spaces = mid.spaces ∧ r.kernel.backing = mid.backing ∧
          r.kernel.tasks = mid.tasks ∧ r.kernel.fileSystem = mid.fileSystem ∧
          descriptorFile? {s with external := r.kernel} pid1 rd =
            some ⟨.pipe id, 0, OpenFlags.O_RDONLY ||| ((raw.arg2.setWidth 32) &&& OpenFlags.O_NONBLOCK)⟩ ∧
          descriptorFile? {s with external := r.kernel} pid1 wr =
            some ⟨.pipe id, 0, OpenFlags.O_WRONLY ||| ((raw.arg2.setWidth 32) &&& OpenFlags.O_NONBLOCK)⟩ ∧
          Pid1FdsEqExcept (fun n => n = rd ∨ n = wr) s.external r.kernel)) := by
  have which : catalog.lookup 293 = some (Handler.returning fun raw =>
      growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) := rfl
  obtain ⟨v, last, space, post, bodyG, out, sweep, eq⟩ := Files.dispatch_return which ran
  obtain ⟨midCtx, body, hkerLast⟩ := growing_direct (pipe2_noGrow inv cur inBss) bodyG
  have hbody := pipe2_direct cur noKvm noRes body
  rw [hkerLast] at hbody
  obtain ⟨hk, hnr, hres⟩ := hbody
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ hk.allKvmReferenced] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [eq]
  refine ⟨v, out, hk, hnr, ?_⟩
  rcases hres with herr | ⟨hv, rd, wr, id, mid, hlow, hne, hcp, hsp, hbk, htk, hfs, hrd, hwr, heq⟩
  · exact .inl herr
  · exact .inr ⟨hv, rd, wr, id, mid, hlow, hne, hcp, hsp, hbk, htk, hfs, hrd, hwr, heq⟩

/-- `growing_result` for a body read from the caller's own context: a retried context differs
from it only in the kernel, the answers and the failed growths. -/
private theorem growing_result_at {α : Type} {op : SysM α} {P : KernelData → Prop}
    {Q : α → KernelData → Prop} {ctx last : Context} {v : α}
    (grow : ∀ k spId start count perm kind, P k → P (StackGrowth.grow k spId start count perm kind))
    (body : ∀ {state answers last v}, P state →
      op.run { ctx with kernel := state, answers := answers, failedGrowths := some [] } =
        .ok (v, last) → Q v last.kernel)
    (hP : P ctx.kernel) (ran : (growingStacks op).run ctx = .ok (v, last)) :
    Q v last.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran hP
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ (grow _ _ _ _ _ _ hP) _ ran
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, hlast⟩ := Prod.mk.inj (Except.ok.inj ran)
      have hker : last.kernel = mid.kernel := by rw [← hlast]
      rw [hker]
      exact body hP accepted
    · contradiction

/-- Effect of PID 1's `pipe2` (293) on its own descriptor table, wherever the output buffer
lies. A failure keeps the table. A success installs the read end in the lowest free slot and the
write end in the next lowest, both ends of one pipe, and keeps every other slot. -/
theorem pid1_pipe2_fds {s : KernelState} {raw answers cpu r}
    (cur : s.external.current = some pid1)
    (noKvm : VM.NoKvm s.external) (noRes : Pid1NoReserved s)
    (ran : Syscalls.execute s.external 293 raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ Pid1NoReserved {s with external := r.kernel} ∧
      ((v.msb = true ∧ Pid1FdsEq s.external r.kernel) ∨
       (v = 0 ∧ ∃ rd wr id,
          (∀ init tbl, s.external.task? pid1 = some init →
            s.external.fileTable? init.fileTable = some tbl →
            tbl.occupied rd = false ∧ (∀ c < rd, tbl.occupied c = true) ∧
            tbl.occupied wr = false ∧ ∀ c < wr, c = rd ∨ tbl.occupied c = true) ∧
          rd ≠ wr ∧
          descriptorFile? {s with external := r.kernel} pid1 rd =
            some ⟨.pipe id, 0, OpenFlags.O_RDONLY ||| ((raw.arg2.setWidth 32) &&& OpenFlags.O_NONBLOCK)⟩ ∧
          descriptorFile? {s with external := r.kernel} pid1 wr =
            some ⟨.pipe id, 0, OpenFlags.O_WRONLY ||| ((raw.arg2.setWidth 32) &&& OpenFlags.O_NONBLOCK)⟩ ∧
          Pid1FdsEqExcept (fun n => n = rd ∨ n = wr) s.external r.kernel)) := by
  have which : catalog.lookup 293 = some (Handler.returning fun raw =>
      growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) := rfl
  obtain ⟨v, last, space, post, bodyG, out, sweep, eq⟩ := Files.dispatch_return which ran
  let P (k : KernelData) : Prop :=
    Pid1FdsEq s.external k ∧ VM.NoKvm k ∧ k.current = some pid1 ∧
      Pid1NoReserved {s with external := k}
  let Q (val : BitVec 64) (k : KernelData) : Prop :=
    VM.NoKvm k ∧ Pid1NoReserved {s with external := k} ∧
      ((val.msb = true ∧ Pid1FdsEq s.external k) ∨
       (val = 0 ∧ ∃ rd wr id,
          (∀ init tbl, s.external.task? pid1 = some init →
            s.external.fileTable? init.fileTable = some tbl →
            tbl.occupied rd = false ∧ (∀ c < rd, tbl.occupied c = true) ∧
            tbl.occupied wr = false ∧ ∀ c < wr, c = rd ∨ tbl.occupied c = true) ∧
          rd ≠ wr ∧
          descriptorFile? {s with external := k} pid1 rd =
            some ⟨.pipe id, 0, OpenFlags.O_RDONLY ||| ((raw.arg2.setWidth 32) &&& OpenFlags.O_NONBLOCK)⟩ ∧
          descriptorFile? {s with external := k} pid1 wr =
            some ⟨.pipe id, 0, OpenFlags.O_WRONLY ||| ((raw.arg2.setWidth 32) &&& OpenFlags.O_NONBLOCK)⟩ ∧
          Pid1FdsEqExcept (fun n => n = rd ∨ n = wr) s.external k))
  have hbody : Q v last.kernel := by
    refine growing_result_at (P := P) (Q := Q) ?_ ?_ ⟨.refl _, noKvm, cur, noRes⟩ bodyG
    · intro k spId start count perm kind ⟨hp, hk, hcur, hnr⟩
      refine ⟨hp.trans (Pid1FdsEq.grow k spId start count perm kind), ?_, ?_, ?_⟩
      · unfold StackGrowth.grow; split <;> exact ⟨hk.files, hk.vms⟩
      · unfold StackGrowth.grow; split <;> exact hcur
      · unfold StackGrowth.grow; split <;> exact hnr
    · intro state answers' l val ⟨hp, hk, hcur, hnr⟩ hrun
      obtain ⟨hk', hnr', hres⟩ := pipe2_direct hcur hk hnr hrun
      refine ⟨hk', hnr', ?_⟩
      rcases hres with ⟨neg, _, same, _⟩ |
        ⟨zero, rd, wr, id, mid, low, ne, _, _, _, _, _, hrd, hwr, exc⟩
      · exact .inl ⟨neg, hp.trans same⟩
      · refine .inr ⟨zero, rd, wr, id, ?_, ne, hrd, hwr, Pid1FdsEqExcept.fdsEq_trans hp exc⟩
        intro init tbl hi hft
        obtain ⟨init', hi', hft', _⟩ := hp.task init hi
        obtain ⟨tbl', htbl', hd', hr'⟩ := hp.table init tbl hi hft
        obtain ⟨freeRd, belowRd, freeWr, belowWr⟩ := low init' tbl' hi' (hft'.symm ▸ htbl')
        have occ : ∀ c, tbl'.occupied c = tbl.occupied c := fun c => by
          unfold FileTable.occupied; rw [hd']
        rw [occupied_insert] at freeWr
        simp only [Bool.or_eq_false_iff] at freeWr
        refine ⟨(occ rd).symm.trans freeRd, fun c lt => (occ c).symm.trans (belowRd c lt),
          (occ wr).symm.trans freeWr.2, fun c lt => ?_⟩
        have h := belowWr c lt
        rw [occupied_insert] at h
        by_cases at_ : c = rd
        · exact .inl at_
        · simp only [at_, decide_false, Bool.false_or] at h
          exact .inr ((occ c).symm.trans h)
  obtain ⟨hk, hnr, hres⟩ := hbody
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ hk.allKvmReferenced] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [eq]
  exact ⟨v, out, hnr, hres⟩

end ProvableZdr.Gate.Proof.ForkHistory
