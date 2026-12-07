import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.Receive.WeightsRowsA
import ProvableZdr.Gate.Contracts.Receive.WeightsRowsB
import ProvableZdr.Gate.Contracts.Receive.WeightsReplyKernel
import ProvableZdr.Gate.Proof.ReceiveWeightsOrigin
import ProvableZdr.Gate.Proof.ReceiveWeightsWord
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Proof.ReceiveCertified
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto
import ProvableZdr.Gate.Contracts.CallSetup.ImageWipe
import X86Proofs.Program.ReadWrite.Bytes
import ProvableZdr.Gate.LinuxLemmas.Fvpl
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Supporting definitions and lemmas for the WEIGHTS receive site

Provides:
* `WeightsEntry` (the entry invariant at `0x400da8`, analogous to `LoadEntry`)
* `weightsJumps` (all 53 relative JMP/Jcc instructions in WEIGHTS) and `jumpForm_step_exact`
* Preservation of `VM.FileWriteInvariant`, `Files.WeightsStorage 222`, `descriptorFile?`,
  `bytesAt`, `memLoad`, and `monAt` across user-mode `applyByteStores`, `Solo` non-run steps,
  `LiveCrypto` steps, and pending-syscall non-reply steps
* Indirect calls `0x40313f -> 0x4066d0` (`memset`) and `0x4031bd -> 0x406720` (`memcmp`)
* Syscall issue at `0x40016e` (`write`) and `0x400232` (`close`)
* Pure `Llama2c.header` reconstruction and `memcmp` 6-step mismatch proof
* `weights_no_child_at_entry` ruling out `outstandingChild pre = some tid` at `0x400da8` -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.EngineProjection
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge

/-! ### Entry invariant at `0x400da8` (`WeightsEntry`) -/

/-- Entry invariant at `0x400da8` (`readFrame` + prior `LOAD`/`WEIGHTS` chunks,
exact analogue of `LoadEntry`): when PID 1 enters the WEIGHTS site at `0x400da8`, SESSION holds
the weights key, current chunk index `j < chunkCount`, the received chunk payload of size
`chunkSize j + 16` (with `r14 = chunk.size`), and a writable regular-file descriptor to inode 7
at offset `j * chunkSize 0` with `FileWriteInvariant` and `WeightsStorage 222`; and whenever
`openChunk kw j chunk = some plain`, the monitor has already transitioned into `.writing kw keys j`
with `fileBytes = 0` and `.writeModel j plain (j + 1 == chunkCount)` at the back of `actions`. -/
def WeightsEntry : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400da8 →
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

/-! ### All 53 relative JMP/Jcc instructions in WEIGHTS + exact conditional stepping -/

def weightsJumps : List (BitVec 64 × JumpForm) := [
  (0x400dc8, .jcc8 4 0x50),
  (0x400dd8, .jcc8 4 0x0b),
  (0x400de3, .jcc8 5 0xf5),
  (0x400de9, .jcc8 2 0x2f),
  (0x400e18, .jcc8 5 0xd8),
  (0x400e1d, .jcc32 8 0x00000328),
  (0x400e2a, .jcc32 5 0x0000025a),
  (0x4010e6, .jcc8 5 0xa9),
  (0x4010ed, .jcc8 4 0x50),
  (0x4010fd, .jcc8 4 0x0b),
  (0x401108, .jcc8 5 0xf5),
  (0x40110e, .jcc8 2 0x2f),
  (0x40113d, .jcc8 5 0xd8),
  (0x401146, .jmp32 0xfffffa12),
  (0x4011ba, .jcc32 7 0x000000ed),
  (0x401341, .jcc32 3 0x000043de),
  (0x401367, .jcc32 2 0x00004470),
  (0x4013a2, .jcc32 4 0x00001d69),
  (0x4013b2, .jcc8 4 0x17),
  (0x4013c9, .jcc8 5 0xf5),
  (0x4013f6, .jcc8 5 0xd8),
  (0x4013f8, .jmp32 0x000043e0),
  (0x402bda, .jmp32 0x00002c05),
  (0x40311d, .jcc8 4 0x0e),
  (0x403122, .jcc32 5 0x000000a3),
  (0x403128, .jmp32 0x000000e7),
  (0x4031a7, .jcc32 6 0x00002bed),
  (0x4031c5, .jcc32 5 0x00002612),
  (0x4031f2, .jcc8 4 0xec),
  (0x4031f7, .jcc32 14 0x000025e0),
  (0x403200, .jcc32 2 0x000025d7),
  (0x40320c, .jcc8 5 0xd2),
  (0x403221, .jcc32 5 0xfffff9b1),
  (0x4032ab, .jcc8 8 0x0e),
  (0x4032b5, .jcc32 8 0x00002522),
  (0x4032c2, .jmp32 0xfffff911),
  (0x40673f, .jcc8 4 0x41),
  (0x406771, .jcc8 5 0x1d),
  (0x40677a, .jcc8 5 0xd4),
  (0x40678e, .jmp8 0x53),
  (0x406793, .jcc8 5 0x0b),
  (0x406798, .jcc8 4 0x3c),
  (0x4067a2, .jcc8 5 0x0d),
  (0x4067af, .jcc8 4 0x25),
  (0x4067b4, .jcc8 5 0x0a),
  (0x4067be, .jcc8 4 0x16),
  (0x4067c3, .jcc8 5 0x15),
  (0x4067d4, .jcc8 5 0x04),
  (0x4067d8, .jmp8 0x09),
  (0x40682e, .jcc8 4 0x30),
  (0x40686e, .jcc8 4 0x2f),
  (0x4068a6, .jcc8 4 0x38),
  (0x4068e5, .jcc32 4 0x000000a3)
]

set_option maxRecDepth 32768 in
private theorem weightsJumps_valid :
    weightsJumps.all (fun p =>
      decide (0x400000 ≤ p.1.toNat) && decide (p.1.toNat < 0x407000) && p.2.check p.1) = true := by
  decide +kernel

/-- Exact stepping lemma for any `JumpForm`, including exact conditional branch direction
and preservation of `GPR`, `external`, and `es = []`. -/
theorem jumpForm_step_exact {h s i u es} (f : JumpForm) (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (checked : f.check s.RIP = true) (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ u.external = s.external ∧ u.GPR = s.GPR ∧
      match f with
      | .jmp8 _ | .jmp32 _ => u.RIP = f.target s.RIP
      | .jcc8 cc _ | .jcc32 cc _ =>
          u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
            then f.target s.RIP else BitVec.add s.RIP (BitVec.ofNat 64 f.length) := by
  obtain ⟨bytes, chunk, bounds, place, single, free, short, target, _, _⟩ :=
    of_decide_eq_true (show decide _ = true from checked)
  obtain ⟨ref, user, _⟩ := m.user active
  have ready := (m.gateAt active lo hi).ready single i
  have code := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ _ bytes chunk bounds place)
  obtain ⟨fetched, low⟩ := codeAt_of_codeIn code (refusalFree_ne_nil free) short
  have allowed := refusal_of_codeAt s f.bytes free fetched low
  letI := Platform.Profile.bindings i.tsc
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  have one {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect}
      (model : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange s.RIP f.bytes) eff)
      (exactModel : StepExactAt i.tsc i.pageFaultPresent pre (codeRange s.RIP f.bytes) eff)
      (guard : pre (attemptState s i.bits))
      (empty : (eff (attemptState s i.bits)).writes = [])
      (components : (eff (attemptState s i.bits)).components = [.rip]) :
      es = [] ∧ u.external = s.external ∧ u.GPR = s.GPR ∧
        u.RIP = (eff (attemptState s i.bits)).rip := by
    obtain ⟨v, ran, _, hold, mem⟩ := engineStep_of_stepExact s pid1 ref i user ready model exactModel code guard allowed
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (run.symm.trans ran)
    refine ⟨rfl, by simpa only [empty, applyWrites, List.foldl_nil] using mem, ?_, hold.rip⟩
    apply Vector.ext
    intro j hj
    have gr := hold.agrees.agree (.reg (BitVec.ofNat 5 j)) (by simp [components]) rfl
    change u.GPR[gprIndex (BitVec.ofNat 5 j)] = s.GPR[gprIndex (BitVec.ofNat 5 j)] at gr
    simpa [gprIndex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 32 by omega)] using gr
  cases f with
  | jmp8 d =>
    exact one (jmp_rel8_effect_step_data s.RIP d target)
      (jmp_rel8_effect_exact_data s.RIP d target) rfl rfl rfl
  | jmp32 d =>
    exact one (jmp_rel32_effect_step_data s.RIP d target)
      (jmp_rel32_effect_exact_data s.RIP d target) rfl rfl rfl
  | jcc8 cc d =>
    exact one (jcc_rel8_effect_step s.RIP cc d)
      (jcc_rel8_effect_exact s.RIP cc d) ⟨rfl, fun _ => target⟩ rfl rfl
  | jcc32 cc d =>
    exact one (jcc_rel32_effect_step s.RIP cc d)
      (jcc_rel32_effect_exact s.RIP cc d) ⟨rfl, fun _ => target⟩ rfl rfl

theorem weights_jcc_exact {pc : BitVec 64} {f : JumpForm}
    (mem : (pc, f) ∈ weightsJumps)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = pc) (step : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.GPR = s.GPR ∧ u.external = s.external ∧
      match f with
      | .jmp8 _ | .jmp32 _ => u.RIP = f.target pc
      | .jcc8 cc _ | .jcc32 cc _ =>
          u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
            then f.target pc else BitVec.add pc (BitVec.ofNat 64 f.length) := by
  have ok := List.all_eq_true.mp weightsJumps_valid (pc, f) mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨lo, hi⟩, checked⟩ := ok
  obtain ⟨esNil, ext, regs, dest⟩ := jumpForm_step_exact f m active (atPC ▸ lo) (atPC ▸ hi) (atPC ▸ checked) step
  refine ⟨esNil, by simpa only [Control.selected, ext] using active, regs, ext, ?_⟩
  cases f with
  | jmp8 _ | jmp32 _ => exact atPC ▸ dest
  | jcc8 cc _ | jcc32 cc _ => simpa only [atPC] using dest

theorem weights_jump_step {pc : BitVec 64} {f : JumpForm}
    (mem : (pc, f) ∈ weightsJumps)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = pc) (step : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.GPR = s.GPR ∧ u.external = s.external ∧
      (u.RIP = f.target pc ∨ (f.conditional = true ∧ u.RIP = BitVec.add pc (BitVec.ofNat 64 f.length))) := by
  have ⟨esNil, sel, regs, ext, dest⟩ := weights_jcc_exact mem m active atPC step
  refine ⟨esNil, sel, regs, ext, ?_⟩
  cases f with
  | jmp8 _ | jmp32 _ => exact .inl dest
  | jcc8 cc _ | jcc32 cc _ =>
    dsimp only at dest
    split at dest
    · exact .inl dest
    · exact .inr ⟨rfl, dest⟩

/-! ### Preservation of `FileWriteInvariant`, `WeightsStorage`, `descriptorFile?`, `monAt`, `gateByte` -/

private theorem writeByte_nextPage (sp : AddressSpace) (b : BackingStore) (a : Nat) (v : UInt8) :
    (LinuxUserProofs.Memory.writeByte sp b a v).nextPage = b.nextPage := by
  unfold LinuxUserProofs.Memory.writeByte LinuxUserProofs.Memory.location
  cases sp.resolve a with
  | none => rfl
  | some tup => rfl

private theorem writeByte_read_other {sp : AddressSpace} {b : BackingStore} {a : Nat} {v : UInt8}
    {p off : Nat} (hoff : off < BackingStore.pageSize) (away : VM.backingPage sp a ≠ some p) :
    (LinuxUserProofs.Memory.writeByte sp b a v).read p off = b.read p off := by
  unfold LinuxUserProofs.Memory.writeByte
  rw [VM.location_eq_backingPage]
  cases hbp : VM.backingPage sp a with
  | none => rfl
  | some p' =>
    have hne : p' ≠ p := fun heq => away (hbp.trans (congrArg some heq))
    simpa [LinuxUserProofs.Memory.read_write _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) hoff, hne]

theorem applyByteStores_nextPage (sp : AddressSpace) (b : BackingStore) (xs : List (Nat × UInt8)) :
    (Cleanup.applyByteStores sp b xs).nextPage = b.nextPage := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => exact (ih _).trans (writeByte_nextPage sp b x.1 x.2)

theorem applyByteStores_read_apart {sp : AddressSpace} {b : BackingStore} {xs : List (Nat × UInt8)}
    {p off : Nat} (hoff : off < BackingStore.pageSize) (away : ∀ a, VM.backingPage sp a ≠ some p) :
    (Cleanup.applyByteStores sp b xs).read p off = b.read p off := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => exact ih.trans (writeByte_read_other hoff (away x.1))

/-- Any user-mode store sequence into the current address space preserves both `VM.FileWriteInvariant`
for file 7 and `Files.WeightsStorage 222`, because every mapped page is `ApartFromFile` from file 7. -/
theorem fileWriteInv_of_applyByteStores {s u : KernelState} {sz ps xs}
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    (old : VM.FileWriteInvariant s.external 7 sz ps)
    (stor : Files.WeightsStorage 222 s.external) :
    VM.FileWriteInvariant u.external 7 sz ps ∧ Files.WeightsStorage 222 u.external := by
  have hnext : u.external.backing.nextPage = s.external.backing.nextPage := by
    rw [ext]; exact applyByteStores_nextPage _ _ _
  have hapart : ∀ a (i : Nat) (p : BackingStore.PageId),
      ps[i]? = some p → VM.backingPage (LinuxUserProofs.Memory.space s.external) a ≠ some p := by
    intro a i p hpi hbp
    unfold LinuxUserProofs.Memory.space at hbp
    cases hcs : s.external.currentSpace? with
    | none =>
      rw [hcs, Option.getD_none] at hbp
      simp [VM.backingPage, AddressSpace.mappingAt?, AddressSpace.mapping?] at hbp
    | some sp =>
      rw [hcs, Option.getD_some] at hbp
      unfold KernelData.currentSpace? at hcs
      cases hct : s.external.currentTask? with
      | none => simp [hct] at hcs
      | some t =>
        simp only [hct, Option.bind_some] at hcs
        exact (old.mapped t.space sp hcs a p hbp).2 i hpi
  have hread : ∀ (i : Nat) (p : BackingStore.PageId) (off : Nat), off < BackingStore.pageSize →
      ps[i]? = some p → u.external.backing.read p off = s.external.backing.read p off := by
    intro i p off hoff hpi
    rw [ext]
    exact applyByteStores_read_apart hoff (fun a => hapart a i p hpi)
  have hbyte : ∀ q, FileContents.byte ps u.external.backing q = FileContents.byte ps s.external.backing q := by
    intro q
    unfold FileContents.byte
    cases hq : ps.get? (q / BackingStore.pageSize) with
    | none => rfl
    | some p =>
      rw [Std.TreeMap.get?_eq_getElem?] at hq
      exact hread _ p _ (Nat.mod_lt _ (by decide)) hq
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [ext]; exact old.contents
  · exact {old.layout with allocated := fun h => hnext ▸ old.layout.allocated h}
  · intro q hq; rw [hbyte q]; exact old.canonical q hq
  · intro f hne n ps' hget i p hpi
    have h0 := old.other f hne n ps' (by simpa [ext] using hget) hpi
    exact ⟨hnext ▸ h0.1, h0.2⟩
  · intro sid sp hsp a p hbp
    have h0 := old.mapped sid sp (by simpa [ext, KernelData.space?] using hsp) a p hbp
    exact ⟨hnext ▸ h0.1, h0.2⟩
  · simpa [VM.NoFileMappings, ext] using old.unmapped
  · rw [hnext]; exact stor.cursor
  · intro size pages hget; exact stor.contents size pages (by simpa [ext] using hget)

theorem fileWriteInv_of_applyWrites {s u : KernelState} {sz ps ws}
    (ext : u.external = (applyWrites s ws).external)
    (old : VM.FileWriteInvariant s.external 7 sz ps)
    (stor : Files.WeightsStorage 222 s.external) :
    VM.FileWriteInvariant u.external 7 sz ps ∧ Files.WeightsStorage 222 u.external :=
  fileWriteInv_of_applyByteStores (ext.trans (applyWrites_byteStores s ws)) old stor

theorem monAt_snoc_silent {h : List Edge} {e : Edge}
    (noCall : e.call = none)
    (outNil : e.events.filterMap installed.vsock.output = [])
    (nsmNil : installed.nsm.observe e = ([], [])) :
    (monAt installed (h ++ [e])).session = (monAt installed h).session ∧
    (monAt installed (h ++ [e])).fileBytes = (monAt installed h).fileBytes := by
  have fold : monAt installed (h ++ [e]) = {observe installed (monAt installed h) e with
      pos := (monAt installed h).pos + 1} := by
    simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have obs : observe installed (monAt installed h) e = monAt installed h := by
    unfold observe
    simp [Id.run, noCall, outNil, nsmNil]; rfl
  rw [fold, obs]; exact ⟨rfl, rfl⟩

theorem nsm_silent_of_eq {e : Edge} (eq : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    installed.nsm.observe e = ([], []) :=
  nsm_silent eq

theorem descriptorFile?_of_tables {s u : KernelState} {tid fd}
    (tables : KernelTables s u) :
    descriptorFile? u tid fd = descriptorFile? s tid fd := by
  have ht : u.external.tasks = s.external.tasks := tables.project KernelData.tasks (fun _ _ => rfl)
  have hft : u.external.fileTables = s.external.fileTables := tables.project KernelData.fileTables (fun _ _ => rfl)
  have hof : u.external.openFiles = s.external.openFiles := tables.project KernelData.openFiles (fun _ _ => rfl)
  simp only [descriptorFile?, KernelData.task?, KernelData.fileTable?, ht, hft, hof]

theorem metadata_of_tables {s u : KernelState} (tables : KernelTables s u) :
    u.external.fileSystem.metadata = s.external.fileSystem.metadata :=
  tables.project (fun k => k.fileSystem.metadata) (fun _ _ => rfl)

theorem nsm_of_tables {s u : KernelState} (tables : KernelTables s u) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests :=
  tables.project (fun k : KernelData => k.drivers.nsmRequests) (fun _ _ => rfl)

/-- Under `applyByteStores` with `SeparateBacking`, any address outside the written list keeps its
`Control.gateByte` value. -/
theorem gateByte_applyByteStores_outside {h : List Edge} {s u : KernelState} {xs : List (Nat × UInt8)}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    {a : Nat} (away : ∀ x ∈ xs, x.1 ≠ a) :
    Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  have hchosen : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, active.1, ht, hsp]
  have sep := m.separateBacking sp vm
  have go : ∀ (ys : List (Nat × UInt8)) (b : BackingStore), (∀ x ∈ ys, x.1 ≠ a) →
      sp.readByte? (Cleanup.applyByteStores sp b ys) .read a = sp.readByte? b .read a := by
    intro ys
    induction ys with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro b haway
      change sp.readByte? (Cleanup.applyByteStores sp (LinuxUserProofs.Memory.writeByte sp b y.1 y.2) ys) .read a = _
      rw [ih (LinuxUserProofs.Memory.writeByte sp b y.1 y.2)
        (fun x hx => haway x (List.mem_cons_of_mem _ hx))]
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
  have huTask : u.external.task? pid1 = some ref.task := by rw [ext]; exact ht
  have huSp : u.external.space? ref.task.space = some sp := by rw [ext]; exact hsp
  simp only [Control.gateByte, huTask, ht, huSp, hsp, bind, Option.bind]
  split
  · rw [ext, hchosen]; exact go xs s.external.backing away
  · rfl

theorem memLoad_of_gateByte_eq {h1 h2 : List Edge} {s u : KernelState} {a : BitVec 64} {n : Nat}
    (ms : Control.MachineControl h1 s) (activeS : Control.selected s)
    (mu : Control.MachineControl h2 u) (activeU : Control.selected u)
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + n / 8 ≤ 0x554728)
    (div8 : n % 8 = 0)
    (kept : ∀ i < n / 8, Control.gateByte u (a.toNat + i) = Control.gateByte s (a.toNat + i)) :
    memLoad u.external a n = memLoad s.external a n := by
  apply memLoad_eq_of_memByte div8
  intro i hi'
  have h1' := weights_bss_word_byte ms activeS a (memLoad s.external a n) rfl i hi' (by omega) (by omega)
  have h2' := weights_bss_word_byte mu activeU a (memLoad u.external a n) rfl i hi' (by omega) (by omega)
  rw [kept i hi'] at h2'
  have eq := Option.some.inj (h2'.symm.trans h1')
  rw [← storedByte_memLoad u.external a i hi', eq, storedByte_memLoad s.external a i hi']

/-- Any non-run decision under `Solo pid1` with `MachineInv` preserves `SameProcessView`,
`es = []`, `e.call = none`, `monAt.session`, `monAt.fileBytes`, `descriptorFile?` for `.file 7`,
`metadata.get? 7`, `VM.FileWriteInvariant`, and `Files.WeightsStorage 222`. -/
theorem solo_nonrun_preserves_weights {h : List Edge} {s u : KernelState} {d : Decision} {es : List Event}
    {fd : Nat} {opened : OpenFile} {md : FileMetadata} {sz : Nat} {ps : VM.FilePageMap}
    (mi : MachineInv s) (solo : Solo pid1 s) (nonrun : ∀ i, d ≠ .run i)
    (step : Engine.step P s d = .next u es)
    (fdOpen : descriptorFile? s pid1 fd = some opened) (target : opened.target = .file 7)
    (mdFound : s.external.fileSystem.metadata.get? 7 = some md)
    (fw : VM.FileWriteInvariant s.external 7 sz ps)
    (stor : Files.WeightsStorage 222 s.external) :
    SameProcessView s u ∧ es = [] ∧ (Edge.mk s d u es).call = none ∧
    (monAt installed (h ++ [⟨s, d, u, es⟩])).session = (monAt installed h).session ∧
    (monAt installed (h ++ [⟨s, d, u, es⟩])).fileBytes = (monAt installed h).fileBytes ∧
    descriptorFile? u pid1 fd = some opened ∧
    u.external.fileSystem.metadata.get? 7 = some md ∧
    VM.FileWriteInvariant u.external 7 sz ps ∧
    Files.WeightsStorage 222 u.external := by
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
      have mon := monAt_snoc_silent (h := h) (e := ⟨s, .schedule pid1, s, []⟩) rfl rfl (nsm_silent_of_eq rfl)
      exact ⟨SameProcessView.refl s, rfl, rfl, mon.1, mon.2, fdOpen, mdFound, fw, stor⟩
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
    have kept {α} (f : KernelState → α) : f (withoutNetworkObjects u) = f (withoutNetworkObjects s) :=
      congrArg f view
    have htasks : u.external.tasks = s.external.tasks := kept (·.external.tasks)
    have hspaces : u.external.spaces = s.external.spaces := kept (·.external.spaces)
    have hback : u.external.backing = s.external.backing := kept (·.external.backing)
    have hfs : u.external.fileSystem = s.external.fileSystem := kept (·.external.fileSystem)
    have hft : u.external.fileTables = s.external.fileTables := kept (·.external.fileTables)
    have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := kept (·.external.drivers.nsmRequests)
    obtain ⟨sock, hsock, henab⟩ := network_enabled_of_step step
    obtain ⟨huEq, _⟩ := network_step hsock henab step
    have hesNil : es = [] := network_no_events mi.sockets step
    have hfdU : descriptorFile? u pid1 fd = some opened := by
      unfold descriptorFile? at fdOpen ⊢
      simp only [KernelData.task?, KernelData.fileTable?, htasks, hft]
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at fdOpen ⊢
      obtain ⟨tk, htk, tab, htab, ent, hent, hofd⟩ := fdOpen
      refine ⟨tk, htk, tab, htab, ent, hent, ?_⟩
      rw [huEq]
      exact LinuxLemmas.Fvpl.networkResult_preserves (P := fun k => k.openFiles.openFiles.get? ent.openFileId = some opened)
        _ _ _ hofd (fun k sid' next prior =>
          LinuxLemmas.Fvpl.network_file k sid' next prior (fun ep => by simp [target, OpenTarget.testEpoll]))
    have mon := monAt_snoc_silent (h := h) (e := ⟨s, .network sid ev, u, es⟩) rfl (by rw [hesNil]; rfl) (nsm_silent_of_eq hnsm)
    refine ⟨spv, hesNil, rfl, mon.1, mon.2, hfdU,
      by rw [hfs]; exact mdFound, fw.congr hback (by rw [hfs]) hspaces,
      ⟨hback ▸ stor.cursor, fun sz' ps' hc => stor.contents sz' ps' (by rw [← hfs]; exact hc)⟩⟩

/-- When PID 1 has a pending syscall (`.syscall entry`) and no child exists (`ProcessDomain none`),
every non-reply step preserves the pending syscall, `SyscallSetup`, `ProcessorReady`, `ProcessDomain`,
open file 7, `FileWriteInvariant`, `WeightsStorage`, `bytesAt`, and `monAt`. -/
theorem pending_nonreply_preserves_weights {h : List Edge} {s u : KernelState} {d : Decision} {es : List Event}
    {task : Task} {entry : SyscallEntry} {fd : Nat} {opened : OpenFile} {md : FileMetadata}
    {sz : Nat} {ps : VM.FilePageMap}
    (mi : MachineInv s)
    (curS : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry)
    (setupS : VM.SyscallSetup s) (procReady : VM.ProcessorReady s)
    (noChild : ProcessDomain s.external none)
    (nonreply : ∀ answers, d ≠ .reply answers)
    (step : Engine.step P s d = .next u es)
    (fdOpen : descriptorFile? s pid1 fd = some opened) (target : opened.target = .file 7)
    (mdFound : s.external.fileSystem.metadata.get? 7 = some md)
    (fw : VM.FileWriteInvariant s.external 7 sz ps)
    (stor : Files.WeightsStorage 222 s.external) :
    u.external.current = some pid1 ∧ u.external.task? pid1 = some task ∧
    VM.SyscallSetup u ∧ VM.ProcessorReady u ∧ ProcessDomain u.external none ∧
    es = [] ∧ (Edge.mk s d u es).call = none ∧
    (∀ a, Control.gateByte u a = Control.gateByte s a) ∧
    u.external.tasks = s.external.tasks ∧ u.external.spaces = s.external.spaces ∧
    u.external.backing = s.external.backing ∧
    (monAt installed (h ++ [⟨s, d, u, es⟩])).session = (monAt installed h).session ∧
    (monAt installed (h ++ [⟨s, d, u, es⟩])).fileBytes = (monAt installed h).fileBytes ∧
    descriptorFile? u pid1 fd = some opened ∧
    u.external.fileSystem.metadata.get? 7 = some md ∧
    VM.FileWriteInvariant u.external 7 sz ps ∧
    Files.WeightsStorage 222 u.external := by
  cases d with
  | reply answers => exact (nonreply answers rfl).elim
  | run i =>
    have hnot : s.external.userExecution? pid1 = none := by
      cases hu : s.external.userExecution? pid1 with
      | none => rfl
      | some ue =>
        have h1 := TaskAt.lookup ue.toTaskAt
        rw [found] at h1; cases Option.some.inj h1
        have h2 := ue.user; rw [phaseS] at h2; cases h2
    simp [Engine.step, curS, hnot] at step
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
      have mon := monAt_snoc_silent (h := h) (e := ⟨s, .schedule pid1, s, []⟩) rfl rfl (nsm_silent_of_eq rfl)
      exact ⟨curS, found, setupS, procReady, noChild, rfl, rfl, fun _ => rfl, rfl, rfl, rfl,
        mon.1, mon.2, fdOpen, mdFound, fw, stor⟩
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
    have hspaces : u.external.spaces = s.external.spaces := kept (·.external.spaces)
    have hback : u.external.backing = s.external.backing := kept (·.external.backing)
    have hfs : u.external.fileSystem = s.external.fileSystem := kept (·.external.fileSystem)
    have hft : u.external.fileTables = s.external.fileTables := kept (·.external.fileTables)
    have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := kept (·.external.drivers.nsmRequests)
    obtain ⟨sock, hsock, henab⟩ := network_enabled_of_step step
    obtain ⟨huEq, _⟩ := network_step hsock henab step
    have hesNil : es = [] := network_no_events mi.sockets step
    have hfdU : descriptorFile? u pid1 fd = some opened := by
      unfold descriptorFile? at fdOpen ⊢
      simp only [KernelData.task?, KernelData.fileTable?, htasks, hft]
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at fdOpen ⊢
      obtain ⟨tk, htk, tab, htab, ent, hent, hofd⟩ := fdOpen
      refine ⟨tk, htk, tab, htab, ent, hent, ?_⟩
      rw [huEq]
      exact LinuxLemmas.Fvpl.networkResult_preserves (P := fun k => k.openFiles.openFiles.get? ent.openFileId = some opened)
        _ _ _ hofd (fun k sid' next prior =>
          LinuxLemmas.Fvpl.network_file k sid' next prior (fun ep => by simp [target, OpenTarget.testEpoll]))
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
    have mon := monAt_snoc_silent (h := h) (e := ⟨s, .network sid ev, u, es⟩) rfl (by rw [hesNil]; rfl) (nsm_silent_of_eq hnsm)
    refine ⟨hcur.trans curS, by rw [KernelData.task?, htasks]; exact found,
      hsetupU, hprocU, hdomU, hesNil, rfl,
      fun a => by simp only [Control.gateByte, KernelData.task?, KernelData.space?, htasks, hspaces, hback],
      htasks, hspaces, hback, mon.1, mon.2, hfdU, by rw [hfs]; exact mdFound,
      fw.congr hback (by rw [hfs]) hspaces,
      ⟨hback ▸ stor.cursor, fun sz' ps' hc => stor.contents sz' ps' (by rw [← hfs]; exact hc)⟩⟩

/-! ### `memset` `rep stos` steps and generic register-preserving `ret` -/

inductive WeightsMemsetRep where
  | align | words | tail

def WeightsMemsetRep.pc : WeightsMemsetRep → BitVec 64
  | .align => 0x406704 | .words => 0x406709 | .tail => 0x40670f
def WeightsMemsetRep.width : WeightsMemsetRep → Nat
  | .words => 8 | _ => 1
def WeightsMemsetRep.code : WeightsMemsetRep → List UInt8
  | .words => [0xf3, 0x48, 0xab] | _ => [0xf3, 0xaa]

local macro "w_stos_site " offset:num "," count:num "," block:num "," idx:num "," body:ident "," s:ident "," pc:ident "," i:ident "," gate:ident : tactic =>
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

private theorem w_stos_site_facts (p : WeightsMemsetRep) {s : KernelState} (i : StepInputs)
    (gate : Control.GateInstruction s) (pc : s.RIP = p.pc) :
    (∀ x ∈ codeRange p.pc p.code, x ∈ Img.code) ∧
    ForAllInputs (RepStosStepPre p.pc p.width) (attemptState s i.bits) ∧
    pid1Stores s i = ((repStosStepEffect (8 * p.width) p.pc p.code.length (attemptState s i.bits)).writes).flatMap writeBytes := by
  cases p with
  | align => w_stos_site 0x6704, 2, 1, 14, Img.Fn.f_4066d0.b1, s, pc, i, gate
  | words => w_stos_site 0x6709, 3, 3, 16, Img.Fn.f_4066d0.b3, s, pc, i, gate
  | tail => w_stos_site 0x670f, 2, 5, 18, Img.Fn.f_4066d0.b5, s, pc, i, gate

theorem weights_memset_stos_step {h s u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (p : WeightsMemsetRep) (pc : s.RIP = p.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧
    (repStosStepEffect (8 * p.width) p.pc p.code.length (attemptState s i.bits)).Holds (clearRep s) (clearRep u) ∧
    u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} ∧
    pid1Stores s i = ((repStosStepEffect (8 * p.width) p.pc p.code.length (attemptState s i.bits)).writes).flatMap writeBytes := by
  have gate := m.gateAt active (by rw [pc]; cases p <;> decide) (by rw [pc]; cases p <;> decide)
  obtain ⟨task, exec, _⟩ := m.user active
  obtain ⟨text, guard, stores⟩ := w_stos_site_facts p i gate pc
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

/-- Executing `ret` at any WEIGHTS return site (`0x400170`, `0x400234`, `0x406714`, `0x4067ef`,
`0x40698e`) pops the return address from `[rsp]`, advances `rsp` by 8, keeps `external` and all
non-`rsp` GPRs unchanged, and emits `es = []`. -/
theorem weights_ret_regs {h s u i es} {retPC : BitVec 64}
    (which : retPC ∈ ([0x400170, 0x400234, 0x406714, 0x4067ef, 0x40698e] : List (BitVec 64)))
    (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = retPC) (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧
    u.RIP = memLoad s.external (s.regValue .rsp) 64 ∧
    u.regValue .rsp = s.regValue .rsp + 8 ∧
    u.external = s.external ∧
    (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
    callStack (h ++ [⟨s, .run i, u, es⟩]) = (callStack h).tail := by
  have lo : 0x400000 ≤ s.RIP.toNat := by
    rw [pc]; simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl | rfl <;> decide
  have hi : s.RIP.toNat < 0x407000 := by
    rw [pc]; simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl | rfl <;> decide
  have gate := m.gateAt active lo hi
  have site : s.RIP ∈ retGuardRows.map RetGuardRow.pc := by
    rw [pc]; simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨r, _, atPC⟩ := List.mem_map.mp site
  have pre := r.pre gate atPC.symm i
  obtain ⟨task, live, _⟩ := m.user active
  have text : ∀ x ∈ codeRange s.RIP [0xc3], x ∈ Img.code := by
    rw [pc]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl | rfl
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x170 1 <;> decide +kernel
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x234 1 <;> decide +kernel
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6714 1 <;> decide +kernel
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x67ef 1 <;> decide +kernel
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x698e 1 <;> decide +kernel
  have fetch := m.fetch active text
  obtain ⟨code, low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  have single : s.RIP.toNat ∉ ReleasePC.repeatString := by
    rw [pc]; simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready single i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
    (refusal_of_codeAt s [0xc3] (by decide) code low)
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have ord : Ordinary pid1 s i v := ordinary_of_accepted_effect task live (gate.ready single i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    fetch pre (refusal_of_codeAt s [0xc3] (by decide) code low) step
  have pops : gatePopsFrame s.RIP.toNat = true := by
    rw [pc]; simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have stkU : callStack (h ++ [⟨s, .run i, v, []⟩]) = (callStack h).tail := by
    rw [callStack_snoc, stackChange_of_retPC active ord pops]; rfl
  have extEq : v.external = s.external := by
    simpa [retEffect, applyWrites, Write.apply, Operand.write] using back
  refine ⟨rfl, ⟨by rw [extEq]; exact active.1, by rw [extEq]; exact active.2⟩,
    holds.rip, holds.writes, extEq, fun r hr => ?_, stkU⟩
  exact holds.agrees.agree (.reg r) (by
    simp only [retEffect, Effect.components, List.map, Write.component, Operand.component,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h)
    · exact hr (Component.reg.inj h)
    · cases h) rfl

/-! ### Indirect calls `0x40313f -> 0x4066d0` (`memset`) and `0x4031bd -> 0x406720` (`memcmp`) -/

private def weightsMemsetCallBytes := encodeCallM64 (.rip 0x41b3)
private def weightsMemsetCallEff := @callEffect KernelData (callMemPtr 0x40313f (.rip 0x41b3)) (0x40313f + 6)

private theorem weights_memset_call_guard {s : KernelState} (i : StepInputs)
    (gate : Control.GateInstruction s) (pc : s.RIP = 0x40313f) :
    (∀ x ∈ codeRange 0x40313f weightsMemsetCallBytes, x ∈ Img.code) ∧
    ForAllInputs (DataCallMemPre 0x40313f (.rip 0x41b3)) (attemptState s i.bits) ∧
    (weightsMemsetCallEff (attemptState s i.bits)).rip = 0x4066d0 ∧
    pid1Stores s i = (weightsMemsetCallEff (attemptState s i.bits)).writes.flatMap writeBytes := by
  let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 121, 1183, Img.Fn.f_4011a0.b121 Img.place_f_4011a0⟩
  have ip : s.RIP = Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 1183 := pc
  have found : Control.locate (Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 1183) = some loc := by kernel_rfl
  have guards := gate.pre (ip.symm ▸ found) i
  have exec := (guards.2.2.2.2.2.2.2.2.2.1 ip).1
  refine ⟨?_, exec.1, exec.2, ?_⟩
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x313f 6 <;> decide +kernel
  · unfold pid1Stores; rw [ip, found]; rfl

theorem weights_memset_call {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x40313f) (i : StepInputs) (ran : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.RIP = 0x4066d0 ∧
    (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
    u.regValue .rsp = s.regValue .rsp - 8 ∧ memLoad u.external (s.regValue .rsp - 8) 64 = 0x403145 ∧
    u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} ∧
    (∀ x ∈ pid1Stores s i, x ∈ writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), (0x403145 : BitVec 64)⟩) ∧
    callStack (h ++ [⟨s, .run i, u, es⟩]) = ⟨⟨s, .run i, u, []⟩, 6⟩ :: callStack h := by
  have gate := m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)
  have ready := gate.ready (by rw [pc]; decide) i
  obtain ⟨task, exec, _⟩ := m.user active
  obtain ⟨text, guard, target, stores⟩ := weights_memset_call_guard i gate pc
  have fetch := m.fetch active text
  have free : refusalFree weightsMemsetCallBytes = true := by decide
  obtain ⟨placed, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP weightsMemsetCallBytes) s by rw [pc]; exact fetch)
    (refusalFree_ne_nil free) (by decide)
  have allow := refusal_of_codeAt s _ free placed low
  obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i exec ready
    (StepEffectAt.of_models (fun _ => call_m64_effect_step_data 0x40313f (.rip 0x41b3) (by decide) (by rfl) (by rfl)) _ _)
    (StepExactAt.of_models (fun _ => call_m64_effect_exact_data 0x40313f (.rip 0x41b3) (by decide) (by rfl) (by rfl)) _ _)
    fetch guard allow
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have ord : Ordinary pid1 s i v := ordinary_of_accepted_effect task exec ready
    (StepEffectAt.of_models (fun _ => call_m64_effect_step_data 0x40313f (.rip 0x41b3) (by decide) (by rfl) (by rfl)) _ _)
    fetch guard allow step
  have frame : v.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} :=
    back.trans ((applyWrites_byteStores ..).trans (by rw [stores]; rfl))
  have selV : Control.selected v := ⟨by rw [frame]; exact active.1, by rw [frame]; exact active.2⟩
  refine ⟨rfl, selV, holds.rip.trans target, ?_, holds.writes.1, holds.writes.2, frame, ?_, ?_⟩
  · intro r hr
    exact holds.agrees.agree (.reg r) (by
      simp only [callEffect, pushEffect, Effect.components, List.map, Write.component, Operand.component,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((h | h) | h)
      · exact hr (Component.reg.inj h)
      · cases h
      · cases h) rfl
  · intro x mem
    rw [stores] at mem
    simp only [weightsMemsetCallEff, callEffect, pushEffect, List.flatMap_cons, List.flatMap_nil, List.append_nil] at mem
    rcases List.mem_append.mp mem with bad | good
    · cases bad
    · exact good
  · exact callStack_push active ord (by rw [pc]; decide +kernel)

private def weightsMemcmpCallBytes := encodeCallM64 (.rip 0x412d)
private def weightsMemcmpCallEff := @callEffect KernelData (callMemPtr 0x4031bd (.rip 0x412d)) (0x4031bd + 6)

private theorem weights_memcmp_call_guard {s : KernelState} (i : StepInputs)
    (gate : Control.GateInstruction s) (pc : s.RIP = 0x4031bd) :
    (∀ x ∈ codeRange 0x4031bd weightsMemcmpCallBytes, x ∈ Img.code) ∧
    ForAllInputs (DataCallMemPre 0x4031bd (.rip 0x412d)) (attemptState s i.bits) ∧
    (weightsMemcmpCallEff (attemptState s i.bits)).rip = 0x406720 ∧
    pid1Stores s i = (weightsMemcmpCallEff (attemptState s i.bits)).writes.flatMap writeBytes := by
  let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 123, 1199, Img.Fn.f_4011a0.b123 Img.place_f_4011a0⟩
  have ip : s.RIP = Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 1199 := pc
  have found : Control.locate (Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 1199) = some loc := by kernel_rfl
  have guards := gate.pre (ip.symm ▸ found) i
  have exec := (guards.2.2.2.2.2.2.2.1 ip).1
  refine ⟨?_, exec.1, exec.2, ?_⟩
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x31bd 6 <;> decide +kernel
  · unfold pid1Stores; rw [ip, found]; rfl

theorem weights_memcmp_call {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4031bd) (i : StepInputs) (ran : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.RIP = 0x406720 ∧
    (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
    u.regValue .rsp = s.regValue .rsp - 8 ∧ memLoad u.external (s.regValue .rsp - 8) 64 = 0x4031c3 ∧
    u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} ∧
    (∀ x ∈ pid1Stores s i, x ∈ writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), (0x4031c3 : BitVec 64)⟩) ∧
    callStack (h ++ [⟨s, .run i, u, es⟩]) = ⟨⟨s, .run i, u, []⟩, 6⟩ :: callStack h := by
  have gate := m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)
  have ready := gate.ready (by rw [pc]; decide) i
  obtain ⟨task, exec, _⟩ := m.user active
  obtain ⟨text, guard, target, stores⟩ := weights_memcmp_call_guard i gate pc
  have fetch := m.fetch active text
  have free : refusalFree weightsMemcmpCallBytes = true := by decide
  obtain ⟨placed, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP weightsMemcmpCallBytes) s by rw [pc]; exact fetch)
    (refusalFree_ne_nil free) (by decide)
  have allow := refusal_of_codeAt s _ free placed low
  obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i exec ready
    (StepEffectAt.of_models (fun _ => call_m64_effect_step_data 0x4031bd (.rip 0x412d) (by decide) (by rfl) (by rfl)) _ _)
    (StepExactAt.of_models (fun _ => call_m64_effect_exact_data 0x4031bd (.rip 0x412d) (by decide) (by rfl) (by rfl)) _ _)
    fetch guard allow
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have ord : Ordinary pid1 s i v := ordinary_of_accepted_effect task exec ready
    (StepEffectAt.of_models (fun _ => call_m64_effect_step_data 0x4031bd (.rip 0x412d) (by decide) (by rfl) (by rfl)) _ _)
    fetch guard allow step
  have frame : v.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} :=
    back.trans ((applyWrites_byteStores ..).trans (by rw [stores]; rfl))
  have selV : Control.selected v := ⟨by rw [frame]; exact active.1, by rw [frame]; exact active.2⟩
  refine ⟨rfl, selV, holds.rip.trans target, ?_, holds.writes.1, holds.writes.2, frame, ?_, ?_⟩
  · intro r hr
    exact holds.agrees.agree (.reg r) (by
      simp only [callEffect, pushEffect, Effect.components, List.map, Write.component, Operand.component,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((h | h) | h)
      · exact hr (Component.reg.inj h)
      · cases h
      · cases h) rfl
  · intro x mem
    rw [stores] at mem
    simp only [weightsMemcmpCallEff, callEffect, pushEffect, List.flatMap_cons, List.flatMap_nil, List.append_nil] at mem
    rcases List.mem_append.mp mem with bad | good
    · cases bad
    · exact good
  · exact callStack_push active ord (by rw [pc]; decide +kernel)

/-! ### Syscall issue at `0x40016e` (`write`) and `0x400232` (`close`) -/

private theorem syscall_code_at {pc : BitVec 64} (which : pc = 0x40016e ∨ pc = 0x400232) :
    ∀ x ∈ codeRange pc [0x0f, 0x05], x ∈ Img.code := by
  rcases which with rfl | rfl
  · apply Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
      (by simp [Img.sections]) 0x16e 2 <;> decide +kernel
  · apply Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
      (by simp [Img.sections]) 0x232 2 <;> decide +kernel

/-- Executing `syscall` at `0x40016e` (`write`) or `0x400232` (`close`) enters `.syscall entry`
with `es = []`, preserving all non-`rcx`/non-`r11` registers, `SyscallSetup`, `ProcessorReady`,
`ProcessDomain`, open files, `FileWriteInvariant`, `WeightsStorage`, `gateByte`, and `monAt`. -/
theorem weights_syscall_issue {h s u i es} {issuePC : BitVec 64}
    (which : issuePC = 0x40016e ∨ issuePC = 0x400232)
    (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = issuePC) (step : Engine.step P s (.run i) = .next u es) :
    ∃ (task : Task) (entry : SyscallEntry),
      es = [] ∧
      u.external = s.external.setTask pid1 task ∧
      u.external.current = some pid1 ∧
      u.external.task? pid1 = some task ∧
      task.phase = .syscall entry ∧
      VM.SyscallSetup u ∧ VM.ProcessorReady u ∧
      (∃ (issueBefore : KernelState) (jIn : StepInputs),
        ReadyToStepAt 0 true issueBefore ∧ issueBefore.RIP = issuePC ∧
        entry = Syscall.entryOf (attemptState issueBefore jIn.bits)) ∧
      Engine.syscallNumber entry.context = Engine.syscallNumber (Machine.ThreadContext.capture s) ∧
      Engine.syscallArguments entry.context = Engine.syscallArguments (Machine.ThreadContext.capture s) ∧
      (∀ reg : X86.Syntax.Reg, reg ≠ .rcx → reg ≠ .r11 → entry.context.get reg = s.regValue reg) ∧
      (∀ a, Control.gateByte u a = Control.gateByte s a) := by
  obtain ⟨caller, _, _⟩ := m.user active
  have user := caller.user
  have phUser : caller.task.phase = .user := by
    change caller.task.phase.isUser = true at user
    cases hp : caller.task.phase <;> simp [hp, Task.Phase.isUser] at user ⊢
  have setup := m.syscall active
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [atPC]; rcases which with rfl | rfl <;> decide
  have hi : s.RIP.toNat < 0x407000 := by rw [atPC]; rcases which with rfl | rfl <;> decide
  have single : s.RIP.toNat ∉ ReleasePC.repeatString := by rw [atPC]; rcases which with rfl | rfl <;> decide
  have ready := (m.gateAt active lo hi).ready single
  have code := (m.code active).mono (syscall_code_at which)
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
  refine ⟨saved, entry, rfl, by rw [huEq]; rfl, huEq ▸ hcur, huEq ▸ hfound, rfl, setupU, procR,
    ⟨s, i, ready {tsc := 0, pageFaultPresent := true}, atPC, rfl⟩, ?_, ?_, ?_, ?_⟩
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
  · intro reg hrcx hr11
    change (Syscall.afterSyscall (attemptState s i.bits)).GPR[reg.fin.val] = s.GPR[reg.fin.val]
    cases reg with
    | rcx => exact (hrcx rfl).elim
    | r11 => exact (hr11 rfl).elim
    | _ => exact gpr _ (by decide) (by decide)
  · intro a
    rw [huEq]
    have oldFound : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
    have htask : (Syscall.pending s pid1 caller.task i.bits).external.task? pid1 = some saved := hfound
    unfold Control.gateByte
    simp only [Option.bind_eq_bind, htask, oldFound, Option.bind_some]
    rfl

/-! ### Chunk index operand and nonce assembly (self-contained, no `LocalStores` dependency) -/

private def idxDigit (j k : Nat) : UInt8 := UInt8.ofNat (j / 256 ^ k % 256)

private theorem littleBytes_4_eq (j : Nat) : littleBytes 4 j =
    ⟨#[idxDigit j 0, idxDigit j 1, idxDigit j 2, idxDigit j 3]⟩ := by
  unfold littleBytes ByteArray.toList
  iterate 5 (rw [ByteArray.toList.loop]; simp only [be_size, Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, Nat.lt_irrefl])
  simp only [List.reverse_reverse, Standards.SECG.ECC.Encoding.natToOctets,
    ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, ite_true, Option.map_some, Option.getD_some, Nat.reduceLT, Nat.reduceSub, Nat.reducePow, Nat.div_one]
  simp [idxDigit, octets]

theorem weights_index_memLoad {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) {j : Nat} (bound : j < chunkCount)
    (counter : bytesAt s 0x5510d8 (littleBytes 4 j)) :
    memLoad s.external 0x5510d8 32 = BitVec.ofNat 32 j := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have pid := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have mapped : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  have small : j < 2 ^ 32 := by unfold chunkCount at bound; omega
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  change i < 4 at hi
  rw [littleBytes_4_eq] at counter
  have seen := observed_bytes_of_bytesAt pid mapped counter ⟨i, by simpa using hi⟩
  have actual := weights_bss_word_byte m active 0x5510d8 (memLoad s.external 0x5510d8 32) rfl i hi
    (by change 0x408000 ≤ 0x5510d8 + i; omega) (by change 0x5510d8 + i < 0x554728; omega)
  change Control.gateByte s (0x5510d8 + i) = _ at actual
  have eq := Option.some.inj (actual.symm.trans seen)
  rw [← storedByte_memLoad s.external 0x5510d8 i (n := 32) hi, eq]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> apply UInt8.toNat_inj.mp <;>
    simp [idxDigit, storedByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  change (UInt8.ofNat (j / 16777216 % 256)).toNat = _
  simp [UInt8.toNat_ofNat']

private theorem weights_nonce_encoding_local (j : Nat) (bound : j < chunkCount) :
    ((writeBytes ⟨.mem 0x447bb0, (0 : BitVec 32)⟩ ++
      writeBytes ⟨.mem 0x447bb4, bswapSpec (BitVec.ofNat 64 j)⟩).map Prod.snd) =
      (nonce 0 j).data.toList := by
  change (List.map Prod.snd (_ ++ _)) = _
  rw [List.map_append]
  simp only [nonce, ByteArray.data_append, Array.toList_append]
  rw [show (writeBytes ⟨.mem 0x447bb0, (0 : BitVec 32)⟩).map Prod.snd = (Hpke.be 4 0).data.toList by decide +kernel]
  apply congrArg (List.append ((Hpke.be 4 0).data.toList))
  simp only [writeBytes, List.map_map, Standards.SECG.ECC.Encoding.natToOctets,
      Array.toList_map, Array.toList_range]
  apply List.map_congr_left
  intro i mem
  have hi : i < 8 := List.mem_range.mp mem
  change storedByte (bswapSpec (BitVec.ofNat 64 j)) i = _
  rw [X86Proofs.storedByte_bswapSpec _ hi]
  have small : j < 2 ^ 64 := by unfold chunkCount at bound; omega
  apply UInt8.toNat_inj.mp
  simp [storedByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow,
    Nat.pow_mul, UInt8.toNat_ofNat', show 2 ^ 8 = 256 by decide]

theorem weights_nonce_from_words {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) {j : Nat} (bound : j < chunkCount)
    (lo4 : ∀ i < 4, Control.gateByte s (0x447bb0 + i) = some (storedByte (0 : BitVec 32) i))
    (hi8 : ∀ i < 8, Control.gateByte s (0x447bb4 + i) = some (storedByte (bswapSpec (BitVec.ofNat 64 j)) i)) :
    bytesAt s 0x447bb0 (nonce 0 j) := by
  let wordBytes {n : Nat} (x : BitVec n) := octets ((List.range (n / 8)).map (storedByte x))
  obtain ⟨ref, _, sid⟩ := m.user active
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have h1 : bytesAt s 0x447bb0 (wordBytes (0 : BitVec 32)) := by
    apply bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
    intro i
    have hi : i.val < 4 := by simpa [wordBytes, octets] using i.isLt
    change Control.gateByte s (0x447bb0 + i.val) = some (((List.range 4).map (storedByte (0 : BitVec 32)))[i.val]'(by simpa using hi))
    rw [List.getElem_map, List.getElem_range]
    exact lo4 i.val hi
  have h2 : bytesAt s 0x447bb4 (wordBytes (bswapSpec (BitVec.ofNat 64 j))) := by
    apply bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
    intro i
    have hi : i.val < 8 := by simpa [wordBytes, octets] using i.isLt
    change Control.gateByte s (0x447bb4 + i.val) = some (((List.range 8).map (storedByte (bswapSpec (BitVec.ofNat 64 j))))[i.val]'(by simpa using hi))
    rw [List.getElem_map, List.getElem_range]
    exact hi8 i.val hi
  have all := bytesAt_append h1 h2
  have encoded : wordBytes (0 : BitVec 32) ++ wordBytes (bswapSpec (BitVec.ofNat 64 j)) = nonce 0 j := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [← weights_nonce_encoding_local j bound, List.map_append]
    simp only [wordBytes, octets, ByteArray.data_append, Array.toList_append,
      writeBytes, List.map_map]
    rfl
  exact encoded ▸ all

/-! ### `Llama2c.header` reconstruction & `memcmp` 6-step bitvector narrowing -/

/-- Exact 256-byte specification of the Llama2c release header written by `0x40312d..0x403198`. -/
def expectedHeaderByte (k : Nat) : UInt8 :=
  if k < 8 then storedByte (0x2616b3432 : BitVec 64) k
  else if k < 16 then storedByte (0x2b0000001000 : BitVec 64) (k - 8)
  else if k < 24 then storedByte (0x2000000020 : BitVec 64) (k - 16)
  else if k < 32 then storedByte (0x7d0000000020 : BitVec 64) (k - 24)
  else if k < 36 then storedByte (0x1000 : BitVec 32) (k - 32)
  else if k = 37 then 0x40
  else 0

set_option maxRecDepth 32768 in
theorem expectedHeaderByte_eq_llama2c :
    (List.range 256).map expectedHeaderByte = Llama2c.header := by
  decide +kernel

/-- When two 64-bit little-endian words loaded from BSS agree, all 8 underlying bytes agree. -/
theorem memcmp_qword_eq_bytes {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {a b : BitVec 64} (eq : memLoad s.external a 64 = memLoad s.external b 64)
    (loA : 0x408000 ≤ a.toNat) (hiA : a.toNat + 8 ≤ 0x554728)
    (loB : 0x408000 ≤ b.toNat) (hiB : b.toNat + 8 ≤ 0x554728) :
    ∀ i < 8, Control.gateByte s (a.toNat + i) = Control.gateByte s (b.toNat + i) := by
  intro i hi
  have ha := weights_bss_word_byte m active a (memLoad s.external a 64) rfl i hi (by omega) (by omega)
  have hb := weights_bss_word_byte m active b (memLoad s.external b 64) rfl i hi (by omega) (by omega)
  rw [ha, hb, eq]

/-- Core `memcmp` mismatch arithmetic: if `(a ^^^ b) ||| (c ^^^ d) ≠ 0`, then `a ≠ b ∨ c ≠ d`. -/
theorem bv64_or_xor_ne_zero {a b c d : BitVec 64} (h : (a ^^^ b) ||| (c ^^^ d) ≠ 0) :
    a ≠ b ∨ c ≠ d := by
  by_cases hab : a = b
  · right; intro hcd; apply h; subst hab; subst hcd; simp
  · exact .inl hab

theorem bv64_shr32_ne {a b : BitVec 64} (hne : a ≠ b) (hlo : a.setWidth 32 = b.setWidth 32) :
    a >>> 32 ≠ b >>> 32 := by
  intro hhi
  apply hne
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  by_cases hi : i < 32
  · have := congrArg (fun v : BitVec 32 => v.getLsbD i) hlo
    simpa [BitVec.getLsbD_setWidth, hi] using this
  · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 32)) hhi
    simp only [BitVec.getLsbD_ushiftRight] at this
    have hadd : 32 + (i - 32) = i := by omega
    rw [hadd] at this
    exact this

theorem bv32_shr16_ne {a b : BitVec 32} (hne : a ≠ b) (hlo : a.setWidth 16 = b.setWidth 16) :
    a >>> 16 ≠ b >>> 16 := by
  intro hhi
  apply hne
  apply BitVec.eq_of_getLsbD_eq
  intro i hi32
  by_cases hi : i < 16
  · have := congrArg (fun v : BitVec 16 => v.getLsbD i) hlo
    simpa [BitVec.getLsbD_setWidth, hi] using this
  · have := congrArg (fun v : BitVec 32 => v.getLsbD (i - 16)) hhi
    simp only [BitVec.getLsbD_ushiftRight] at this
    have hadd : 16 + (i - 16) = i := by omega
    rw [hadd] at this
    exact this

theorem bv16_shr8_ne {a b : BitVec 16} (hne : a ≠ b) (hlo : a.setWidth 8 = b.setWidth 8) :
    a >>> 8 ≠ b >>> 8 := by
  intro hhi
  apply hne
  apply BitVec.eq_of_getLsbD_eq
  intro i hi16
  by_cases hi : i < 8
  · have := congrArg (fun v : BitVec 8 => v.getLsbD i) hlo
    simpa [BitVec.getLsbD_setWidth, hi] using this
  · have := congrArg (fun v : BitVec 16 => v.getLsbD (i - 8)) hhi
    simp only [BitVec.getLsbD_ushiftRight] at this
    have hadd : 8 + (i - 8) = i := by omega
    rw [hadd] at this
    exact this

theorem bv32_sub_zext8_ne_zero {a b : BitVec 8} (hne : a ≠ b) :
    a.setWidth 32 - b.setWidth 32 ≠ 0 := by
  intro h0
  have heq : a.setWidth 32 = b.setWidth 32 := by
    have := congrArg (· + b.setWidth 32) h0
    simpa [BitVec.sub_add_cancel] using this
  apply hne
  apply BitVec.toNat_inj.mp
  have h1 := congrArg BitVec.toNat heq
  simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)] using h1

/-! ### Ruling out `outstandingChild pre = some tid` at `0x400da8` -/

def weightsProloguePCs : List (BitVec 64) :=
  [0x400da8, 0x400daf, 0x400db6, 0x400dbb, 0x400dbe, 0x400014, 0x400016, 0x400019, 0x400020]

private theorem weights_prologue_run_step {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (inP : s.RIP ∈ weightsProloguePCs)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (u.RIP ∈ weightsProloguePCs ∨ u.RIP = 0x4011a0) := by
  simp only [weightsProloguePCs, List.mem_cons, List.not_mem_nil, or_false] at inP
  rcases inP with p | p | p | p | p | p | p | p | p
  · obtain ⟨sel, rip⟩ := WeightsRowsA.step400da8 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := WeightsRowsA.step400daf m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := WeightsRowsA.step400db6 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := WeightsRowsA.step400dbb m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨_, _, sel, rip, _, _, _⟩ :=
      direct_call_exec (dest := 0x400014) m active (by rw [p]; decide +kernel) (by rw [p]; decide +kernel) step
    exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400014 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400016 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400019 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨_, _, sel, rip, _, _, _⟩ :=
      direct_call_exec (dest := 0x4011a0) m active (by rw [p]; decide +kernel) (by rw [p]; decide +kernel) step
    exact ⟨sel, .inr rip⟩

theorem no_child_at_weights_origin
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {pre mid : List Edge} {s w} {tid : Tid}
    (inv : Invariant installed (pre ++ mid) s w)
    (child : outstandingChild pre = some tid)
    (init : ∀ s0, DispatcherPath s0 mid s →
      ∃ ctx, Control.scrubContext s0 = some ctx ∧ ctx.RIP ∈ weightsProloguePCs)
    (endHidden : Control.scrubContext s = none) : False :=
  no_child_at_prologue visibleKept machine (outside := 0x4011a0) (by decide +kernel)
    weights_prologue_run_step inv child init endHidden

end ProvableZdr.Gate.Proof.Receive
