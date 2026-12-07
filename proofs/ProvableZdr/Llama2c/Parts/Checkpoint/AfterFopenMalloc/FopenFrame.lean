import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileMalloc
import ProvableZdr.Llama2c.ReadCheckpoint.OpenedHeap
import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry
import ProvableZdr.Llama2c.Main.Cleanup.ClosePipes
import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerSpec
import ProvableZdr.Llama2c.Musl.Stdio.FdopenRetained
import ProvableZdr.Mallocng.ScratchDepth.DedicatedFrame
import LinuxUserProofs.VM.LoadStack

/-! # Frame preservation across checkpoint `fopen` (`afterFopen`, `afterFopenNull`)

Proves a uniform `FopenRegionFrame` across all three outcomes of
`Fopen.timerSpec` (`denied`, `failed`, `opened`) and derives `ReaderKept`,
`ReaderStatics`, `ExitFileTable []` (null branch), `PipeStdioInv` (non-null
branch), `HeapAt`, descriptor table bounds, and `B16CloseSite`.
-/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.FopenFrame

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.FileReader ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Mallocng

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-! ## 1. Basic `TimersExpired` / `PhaseChanged` / `OpenEntry` / `CloseOutcome` helpers -/

theorem timersExpired_trans {a b c : KernelData}
    (h1 : TimersExpired a b) (h2 : TimersExpired b c) : TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm hf ht ha _ ih => exact .expire tm hf ht ha (ih h2)

theorem timers_pipes {a b : KernelData} (h : TimersExpired a b) : b.pipes = a.pipes := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem timers_currentSpace {a b : KernelData} (h : TimersExpired a b) : b.currentSpace? = a.currentSpace? :=
  h.memory.1

theorem timers_space {a b : KernelData} (h : TimersExpired a b) : Memory.space b = Memory.space a :=
  congrArg (·.getD {}) h.memory.1

theorem timers_backing {a b : KernelData} (h : TimersExpired a b) : b.backing = a.backing :=
  h.memory.2.1

theorem timers_current {a b : KernelData} (h : TimersExpired a b) : b.current = a.current := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem timers_currentProcess {a b : KernelData} (h : TimersExpired a b) :
    b.currentProcess? = a.currentProcess? := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem phase_pipes {a b : KernelData} {tid : Tid} (h : PhaseChanged a b tid) : b.pipes = a.pipes := by
  have hp := congrArg KernelData.pipes h.eq_tasks
  exact hp

theorem phase_openFiles {a b : KernelData} {tid : Tid} (h : PhaseChanged a b tid) : b.openFiles = a.openFiles := by
  have hp := congrArg KernelData.openFiles h.eq_tasks
  exact hp

theorem phase_currentSpace {a b : KernelData} {tid : Tid} (h : PhaseChanged a b tid) (cur : a.current = some tid) :
    b.currentSpace? = a.currentSpace? :=
  (h.memory cur).1

theorem phase_space {a b : KernelData} {tid : Tid} (h : PhaseChanged a b tid) (cur : a.current = some tid) :
    Memory.space b = Memory.space a :=
  congrArg (·.getD {}) (h.memory cur).1

theorem phase_backing {a b : KernelData} {tid : Tid} (h : PhaseChanged a b tid) (cur : a.current = some tid) :
    b.backing = a.backing :=
  (h.memory cur).2

theorem keptBytes_pipes {a b : KernelData} {W} (h : KeptBytes a b W) : b.pipes = a.pipes := by
  obtain ⟨_, eq⟩ := h.eq; rw [eq]

theorem keptBytes_current {a b : KernelData} {W} (h : KeptBytes a b W) : b.current = a.current := by
  obtain ⟨_, eq⟩ := h.eq; rw [eq]

theorem keptBytes_currentFileTable {a b : KernelData} {W} (h : KeptBytes a b W) :
    b.currentFileTable? = a.currentFileTable? := by
  obtain ⟨_, eq⟩ := h.eq; rw [eq]; rfl

theorem keptBytes_openFiles {a b : KernelData} {W} (h : KeptBytes a b W) :
    b.openFiles = a.openFiles := by
  obtain ⟨_, eq⟩ := h.eq; rw [eq]

theorem memByte_of_sameMem {a b : KernelData} (hs : b.currentSpace? = a.currentSpace?)
    (hb : b.backing = a.backing) (p : BitVec 64) : memByte b p = memByte a p := by
  simp only [memByte, PhysicalMemory.read, Machine.Platform.readByte, hs, hb]

theorem openReturned_same {k token ckpt tok raw dst}
    (ret : OpenEntry.Returned k token ckpt tok raw dst) :
    dst.pipes = k.pipes ∧ dst.currentSpace? = k.currentSpace? ∧ dst.backing = k.backing ∧
      dst.current = k.current := by
  rcases ret with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem timers_pipe_lookup {a b : KernelData} (h : TimersExpired a b) {id : OpenFileId}
    {opened : OpenFile} {p : PipeId} (found : a.openFiles.openFiles.get? id = some opened)
    (hp : opened.target = .pipe p) : b.openFiles.openFiles.get? id = some opened := by
  induction h with
  | refl => exact found
  | @expire _ _ file timer st dl tm hf ht _ _ ih =>
    apply ih
    have hne : file ≠ id := by
      intro heq; subst heq; rw [found] at hf; cases hf; rw [hp] at ht; cases ht
    have hcmp : compare file id ≠ .eq := by simpa using hne
    simp only [expiredKernel, KernelData.notifyReady, OpenFileTable.mapEpolls,
      Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map, Std.TreeMap.getElem?_modify,
      hcmp, ↓reduceIte]
    rw [Std.TreeMap.get?_eq_getElem?] at found
    simp only [found, Option.map_some, hp, OpenTarget.testEpoll]

theorem pipeOpen_of_openReturned {k token ckpt tok raw dst id f p}
    (ret : OpenEntry.Returned k token ckpt tok raw dst)
    (hget : k.openFiles.openFiles.get? id = some f) (_ht : f.target = .pipe p) :
    dst.openFiles.openFiles.get? id = some f := by
  rcases ret with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact hget
  · have hfresh := OpenLookup.freshDescription k
    have hne : k.freshOpenFile ≠ id := by
      intro heq; rw [← heq, hfresh] at hget; cases hget
    have hcmp : compare k.freshOpenFile id ≠ .eq := by simpa using hne
    change (k.openFiles.openFiles.insert k.freshOpenFile _).get? id = some f
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, ite_eq_right (fun h => (hcmp h).elim)]
    simpa [Std.TreeMap.get?_eq_getElem?] using hget

theorem pipeOpen_of_heapPost {c o H' depth req id f p}
    (hp : HeapPost c o H' depth req)
    (hget : c.call.mem.openFiles.openFiles.get? id = some f) (ht : f.target = .pipe p) :
    o.store.openFiles.openFiles.get? id = some f := by
  obtain ⟨_, _, _, k, _, _, times, eq, _⟩ := hp.frame.kernel
  have hopen : o.store.openFiles = k.openFiles := by
    have h := congrArg KernelData.openFiles eq; exact h
  rw [hopen]
  exact timers_pipe_lookup times hget ht

theorem closeOutcome_space {k dst args} (out : CloseOutcome k args 0 dst) (nk : NoKvm k) :
    dst.currentSpace? = k.currentSpace? ∧ dst.backing = k.backing ∧ dst.current = k.current := by
  obtain ⟨hcur, htasks, hspaces, hbk⟩ := out.kept nk
  have hsel : dst.currentTask? = k.currentTask? := by
    unfold KernelData.currentTask? KernelData.task?; rw [hcur, htasks]
  have hcs : dst.currentSpace? = k.currentSpace? := by
    unfold KernelData.currentSpace? KernelData.space?; rw [hsel, hspaces]
  exact ⟨hcs, hbk, hcur⟩

theorem heapInv_timers {E H a b} (h : HeapInv E a H) (t : TimersExpired a b) : HeapInv E b H := by
  induction t with
  | refl => exact h
  | expire tm _ _ _ _ ih => exact ih (CallLegs.heapAfterExpiry h _ _ _ tm)

theorem fileRep_timers {p kind a b} (h : FileRep a p kind) (t : TimersExpired a b) : FileRep b p kind := by
  induction t with
  | refl => exact h
  | expire _ _ _ _ _ ih =>
    exact ih (h.words h.readable h.writable h.bufRead h.bufWrite (fun _ _ _ => rfl))

private theorem linked_expiredKernel {m : KernelData} {file st dl tm} {prev head fs}
    (h : Linked m prev head fs) : Linked (expiredKernel m file st dl tm) prev head fs := by
  induction fs generalizing prev head with
  | nil => exact h
  | cons f fs ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem linked_timers {prev head fs a b} (h : Linked a prev head fs) (t : TimersExpired a b) :
    Linked b prev head fs := by
  induction t with
  | refl => exact h
  | expire _ _ _ _ _ ih => exact ih (linked_expiredKernel h)

theorem descriptorIs_timers {fd inode a b} (h : DescriptorIs a fd (.file inode)) (t : TimersExpired a b) :
    DescriptorIs b fd (.file inode) := by
  obtain ⟨tbl, ent, f, sel, slot, found, targ⟩ := h
  exact ⟨tbl, ent, f, (expiredSelection t).1.trans sel, slot,
    timers_static_lookup t found (.inl ⟨inode, targ⟩), targ⟩

theorem descriptorIs_phase {fd target a b tid} (h : DescriptorIs a fd target)
    (ph : PhaseChanged a b tid) (cur : a.current = some tid) :
    DescriptorIs b fd target := by
  obtain ⟨tbl, ent, f, sel, slot, found, targ⟩ := h
  have hopen := phase_openFiles ph
  exact ⟨tbl, ent, f, (Musl.Stdio.Close.phase_table ph cur).trans sel, slot, hopen ▸ found, targ⟩

theorem descriptorIs_kept {fd target a b W} (h : DescriptorIs a fd target)
    (fr : KeptBytes a b W) : DescriptorIs b fd target := by
  obtain ⟨_, eq⟩ := fr.eq; rw [eq]; exact h

theorem descriptorIs_heap {c o H' depth req fd inode}
    (hp : HeapPost c o H' depth req) (h : DescriptorIs c.call.mem fd (.file inode)) :
    DescriptorIs o.store fd (.file inode) := by
  obtain ⟨t, task, ph, k, cur, found, times, eq, _⟩ := hp.frame.kernel
  have hft : o.store.currentFileTable? = c.call.mem.currentFileTable? := by
    have h1 := hp.frame.kernel.fileTables
    obtain ⟨task', ph', hct0, hct1⟩ := hp.frame.kernel.currentTask
    unfold KernelData.currentFileTable? KernelData.fileTable?
    rw [hct1, hct0, h1]; rfl
  obtain ⟨tbl, ent, f, sel, slot, hget, targ⟩ := h
  refine ⟨tbl, ent, f, hft.trans sel, slot, ?_, targ⟩
  have hopen : o.store.openFiles = k.openFiles := by
    have h' := congrArg KernelData.openFiles eq; exact h'
  rw [hopen]
  exact timers_static_lookup times hget (.inl ⟨inode, targ⟩)

/-! ## 2. Stack foreign geometry & checkpoint expiry transport -/

private noncomputable abbrev launchStack (l : Launch) :=
  Loader.layout l.ok.loaded.choose input l.launch l.ok.loaded.choose_spec.choose

theorem readerSp_eq_top_sub {l ds0 H0} (cut : CutState l .checkpoint ds0 H0) :
    (readerSp l ds0).toNat = (reg (atPrefix l ds0) .rsp + 24 + 968).toNat - 992 := by
  have w0 := cut.extra.locals.heap.window
  have hsp : reg (atPrefix l ds0) .rsp = (reg (atPrefix l ds0) .rsp + 24 + 968) - BitVec.ofNat 64 992 := by bv_omega
  have h := w0.at_ (k := 992) (by decide)
  rw [← hsp] at h
  unfold readerSp
  exact h

theorem readerSp_floor_of_cut {l ds0 H0} (cut : CutState l .checkpoint ds0 H0) :
    0x419000 + 2304 ≤ (readerSp l ds0).toNat := by
  have w0 := cut.extra.locals.heap.window
  have hlow0 := w0.low
  have hb := cut.extra.locals.layout.stackBase
  have hsp0Nat := readerSp_eq_top_sub cut
  omega

theorem stackForeign_bounds {l ds0 H0} (cut : CutState l .checkpoint ds0 H0) :
    (launchStack l).bottom ≤ (readerSp l ds0 - 2304).toNat ∧
    (launchStack l).bottom ≤ (readerSp l ds0 - 48).toNat ∧
    (launchStack l).bottom ≤ (launchStack l).top ∧
    (launchStack l).top = readerStackTop l ∧
    (launchStack l).top ≤ AddressSpace.userAddressLimit ∧
    (BitVec.ofNat 64 (launchStack l).bottom).toNat = (launchStack l).bottom ∧
    (BitVec.ofNat 64 (launchStack l).bottom, (launchStack l).top - (launchStack l).bottom) ∈ (heapEnv l).foreign := by
  have hposs : l.ok.loaded.choose_spec.choose.Possible l.ok.loaded.choose :=
    l.ok.loaded.choose_spec.choose_spec.2.1
  have htopLim : (launchStack l).top ≤ AddressSpace.userAddressLimit := hposs.stackBelow
  have hmem : (BitVec.ofNat 64 (launchStack l).bottom, (launchStack l).top - (launchStack l).bottom) ∈ (heapEnv l).foreign := by
    simp [heapEnv, launchStack]
  have w0 := cut.extra.locals.heap.window
  have hlow0 := w0.low
  have hbase0 := cut.extra.locals.layout.stackBase
  have hsp0Nat := readerSp_eq_top_sub cut
  have h2304 : (readerSp l ds0 - 2304).toNat = (readerSp l ds0).toNat - 2304 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2304 ≤ (readerSp l ds0).toNat; omega))]; rfl
  have h48 : (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ (readerSp l ds0).toNat; omega))]; rfl
  obtain ⟨r, hr, rlo, rhi⟩ := cut.extra.locals.layout.stackForeign
  rw [w0.base] at rlo rhi
  change r ∈ ([(0x400000, 0x190), (0x401000, 0x11056), (0x413000, 0x2de8),
    (0x416fa0, 0x1220), (0x418060, 0x150),
    (BitVec.ofNat 64 (launchStack l).bottom, (launchStack l).top - (launchStack l).bottom)] : List Llama2c.Range) at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have hrStk : r = (BitVec.ofNat 64 (launchStack l).bottom, (launchStack l).top - (launchStack l).bottom) := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; change _ ≤ 0x400000 + 0x190 at rhi; omega
    · exfalso; change _ ≤ 0x401000 + 0x11056 at rhi; omega
    · exfalso; change _ ≤ 0x413000 + 0x2de8 at rhi; omega
    · exfalso; change _ ≤ 0x416fa0 + 0x1220 at rhi; omega
    · exfalso; change _ ≤ 0x418060 + 0x150 at rhi; omega
    · rfl
  subst hrStk
  change (BitVec.ofNat 64 (launchStack l).bottom).toNat ≤ _ at rlo
  change _ ≤ (BitVec.ofNat 64 (launchStack l).bottom).toNat + ((launchStack l).top - (launchStack l).bottom) at rhi
  have hbotLe : (launchStack l).bottom ≤ (launchStack l).top := by omega
  have hbotEq : (BitVec.ofNat 64 (launchStack l).bottom).toNat = (launchStack l).bottom := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have : AddressSpace.userAddressLimit < 2 ^ 64 := by decide
    omega
  rw [hbotEq] at rlo
  refine ⟨by omega, by omega, hbotLe, rfl, htopLim, hbotEq, hmem⟩

theorem readerProtected_foreign {l ds0 H0} (cut : CutState l .checkpoint ds0 H0) {addr : BitVec 64}
    (hp : ReaderProtected l ds0 addr) :
    FileHeap.Foreign (heapEnv l) addr 1 ∧ addr.toNat + 1 ≤ Memory.userLimit := by
  obtain ⟨_, hbot48, hbotLe, htopEq, htopLim, hbotEq, hmem⟩ := stackForeign_bounds cut
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  refine ⟨⟨(BitVec.ofNat 64 (launchStack l).bottom, (launchStack l).top - (launchStack l).bottom), hmem, ?_, ?_⟩, ?_⟩
  · change (BitVec.ofNat 64 (launchStack l).bottom).toNat ≤ addr.toNat
    rw [hbotEq]; exact Nat.le_trans hbot48 hp.1
  · change addr.toNat + 1 ≤ (BitVec.ofNat 64 (launchStack l).bottom).toNat + ((launchStack l).top - (launchStack l).bottom)
    rw [hbotEq]
    have hlt := hp.2.1; rw [← htopEq] at hlt; omega
  · have hlt := hp.2.1; rw [← htopEq] at hlt; omega

theorem readerWindow_foreign {l ds0 H0} (cut : CutState l .checkpoint ds0 H0)
    (_hfloor : 0x419000 + 2304 ≤ (readerSp l ds0).toNat) :
    FileHeap.Foreign (heapEnv l) (readerSp l ds0 - 96 - 2208) (2208 + 8) := by
  have w0 := cut.extra.locals.heap.window
  have hlow0 := w0.low
  have hsp0Nat := readerSp_eq_top_sub cut
  have hsub : readerSp l ds0 - 96 - 2208 = readerSp l ds0 - 2304 := by bv_omega
  have h2304 : (readerSp l ds0 - 2304).toNat = (readerSp l ds0).toNat - 2304 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2304 ≤ (readerSp l ds0).toNat; omega))]; rfl
  obtain ⟨r, hr, rlo, rhi⟩ := cut.extra.locals.layout.stackForeign
  rw [w0.base] at rlo rhi
  refine ⟨r, hr, ?_, ?_⟩
  · rw [hsub, h2304]; omega
  · rw [hsub, h2304]; omega

private theorem checkpointParts_oneExpiry {l ds0 H0} {s : KernelState} {file timer st dl tm}
    (found : s.external.openFiles.openFiles.get? file = some timer)
    (target : timer.target = .timerfd st)
    (armed : st.timer = .armed dl)
    (slot : CheckpointSlot l ds0 H0 s)
    (files : Concrete.StdioInv l s H0)
    (kernel : Concrete.KernelFacts l s)
    (reentry : Concrete.Reentry s)
    (safe : Spec.Llama2c.Safe l.initial s l.tid l.ports)
    (current : s.external.current = some l.tid) :
    let s1 : KernelState := { s with external := expiredKernel s.external file st dl tm }
    CheckpointSlot l ds0 H0 s1 ∧ Concrete.StdioInv l s1 H0 ∧
    Concrete.KernelFacts l s1 ∧ Concrete.Reentry s1 ∧
    Spec.Llama2c.Safe l.initial s1 l.tid l.ports ∧ s1.external.current = some l.tid := by
  let s1 : KernelState := { s with external := expiredKernel s.external file st dl tm }
  have hsafe1 : Spec.Llama2c.Safe l.initial s1 l.tid l.ports :=
    Llama2c.Main.BuildTokenizerSampler.safeAfterExpiry dl tm safe found target
  have hkf1 : Concrete.KernelFacts l s1 :=
    CallLegs.kernelAfterExpiry dl tm kernel safe found target armed
  have hfiles1 : Concrete.StdioInv l s1 H0 :=
    CallLegs.stdioAfterExpiry dl tm files found target
  have hproc1 : ProcessorReady s1 :=
    ⟨reentry.processor.efer, reentry.processor.cr4, reentry.processor.debug, reentry.processor.aet,
      reentry.processor.event, reentry.processor.active, reentry.processor.msr,
      @DecoderFeatures.of_sameControls (LinuxUserProofs.Platform.Profile.bindings 0) KernelData s s1
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ reentry.processor.features,
      reentry.processor.cr0Value, reentry.processor.cr4Value, reentry.processor.supported⟩
  have hre1 : Concrete.Reentry s1 :=
    ⟨reentry.cpl, reentry.thread, hproc1, ⟨reentry.syscall.lstar, reentry.syscall.sce⟩,
      fun img linked task htask => reentry.code img linked task htask⟩
  have hnoOut1 : NoOutputYet l s1 := ⟨slot.noOutput.sink, slot.noOutput.stdout, slot.noOutput.stderr⟩
  have hro1 : RodataAtLaunch s1.external := ⟨slot.rodata.access, slot.rodata.byte, slot.rodata.inj⟩
  have hslot1 : CheckpointSlot l ds0 H0 s1 :=
    { locals := CallLegs.localsAfterExpiry slot.locals file st dl tm
      transformer := slot.transformer
      steps := slot.steps
      seed := slot.seed
      options := slot.options
      mx := slot.mx
      gs := slot.gs
      noOutput := hnoOut1
      settings := slot.settings
      noHeapSinceLaunch := slot.noHeapSinceLaunch
      rodata := hro1
      gotFdopen := slot.gotFdopen
      singleSpace := slot.singleSpace
      space := slot.space
      modelPath := slot.modelPath
      path := slot.path
      freeFd := slot.freeFd
      unmapped := slot.unmapped
      inodesUnmapped := slot.inodesUnmapped
      modelUnmapped := slot.modelUnmapped
      zero := slot.zero }
  exact ⟨hslot1, hfiles1, hkf1, hre1, hsafe1, current⟩

/-- Transport all checkpoint-cut parts across `TimersExpired`. -/
theorem checkpointParts_expired {l ds0 H0} {s : KernelState} {k : KernelData}
    (hist : TimersExpired s.external k)
    (slot : CheckpointSlot l ds0 H0 s)
    (files : Concrete.StdioInv l s H0)
    (kernel : Concrete.KernelFacts l s)
    (reentry : Concrete.Reentry s)
    (safe : Spec.Llama2c.Safe l.initial s l.tid l.ports)
    (current : s.external.current = some l.tid) :
    let s' := { s with external := k }
    CheckpointSlot l ds0 H0 s' ∧ Concrete.StdioInv l s' H0 ∧
    Concrete.KernelFacts l s' ∧ Concrete.Reentry s' ∧
    Spec.Llama2c.Safe l.initial s' l.tid l.ports ∧ s'.external.current = some l.tid := by
  generalize hm0 : s.external = m0 at hist
  induction hist generalizing s slot files kernel reentry safe current with
  | refl =>
    subst hm0
    exact ⟨slot, files, kernel, reentry, safe, current⟩
  | @expire m1 m2 file timer st dl tm found target armed rest ih =>
    subst hm0
    have ⟨sl1, fi1, kf1, re1, sa1, cu1⟩ :=
      checkpointParts_oneExpiry (tm := tm) found target armed slot files kernel reentry safe current
    exact ih (s := { s with external := expiredKernel s.external file st dl tm }) sl1 fi1 kf1 re1 sa1 cu1 rfl

/-! ## 3. Uniform `FopenRegionFrame` across all `fopen` sub-steps -/

/-- Preserved static `.data` bytes: outside mallocng `ctx`, `errno`, and (when
    `keepHead = false`, i.e., `opened` branch) outside `ListAdd.head`. -/
def CleanDataAddr (keepHead : Bool) (x : Nat) : Prop :=
  0x416fa0 ≤ x ∧ x < 0x416fa0 + 0x1220 ∧
  ¬ (ctxAddr.toNat ≤ x ∧ x < ctxAddr.toNat + ctxSize) ∧
  ¬ ((errnoAddr 0x418078).toNat ≤ x ∧ x < (errnoAddr 0x418078).toNat + 4) ∧
  (keepHead = false → ¬ (ListAdd.head.toNat ≤ x ∧ x < ListAdd.head.toNat + 8))

/-- Uniform physical frame across `fopen` from `m` to `m'`. -/
structure FopenRegionFrame (l : Launch) (sp0 : BitVec 64) (keepHead : Bool)
    (m m' : KernelData) : Prop where
  sourcePipe : m'.pipe? l.ports.source = m.pipe? l.ports.source
  sinkPipe : m'.pipe? l.ports.sink = m.pipe? l.ports.sink
  inj : AllInjective m'
  zero : (Memory.space m').mappingAt? 0 = (Memory.space m).mappingAt? 0
  foreignMap : ∀ r ∈ (heapEnv l).foreign, ∀ x, r.1.toNat ≤ x → x < r.1.toNat + r.2 →
    (Memory.space m').mappingAt? x = (Memory.space m).mappingAt? x
  protectedByte : ∀ a : BitVec 64, (sp0 - 48).toNat ≤ a.toNat → a.toNat < readerStackTop l →
    memByte m' a = memByte m a
  rodataByte : ∀ a : BitVec 64, 0x413000 ≤ a.toNat → a.toNat < 0x413000 + 0x2de8 →
    memByte m' a = memByte m a
  dataByte : ∀ a : BitVec 64, CleanDataAddr keepHead a.toNat → memByte m' a = memByte m a

namespace FopenRegionFrame

theorem trans {l sp0 kh m₀ m₁ m₂}
    (h1 : FopenRegionFrame l sp0 kh m₀ m₁) (h2 : FopenRegionFrame l sp0 kh m₁ m₂) :
    FopenRegionFrame l sp0 kh m₀ m₂ :=
  ⟨h2.sourcePipe.trans h1.sourcePipe, h2.sinkPipe.trans h1.sinkPipe, h2.inj, h2.zero.trans h1.zero,
   fun r hr x hlo hhi => (h2.foreignMap r hr x hlo hhi).trans (h1.foreignMap r hr x hlo hhi),
   fun a hlo hhi => (h2.protectedByte a hlo hhi).trans (h1.protectedByte a hlo hhi),
   fun a hlo hhi => (h2.rodataByte a hlo hhi).trans (h1.rodataByte a hlo hhi),
   fun a hc => (h2.dataByte a hc).trans (h1.dataByte a hc)⟩

theorem dropHead {l sp0 m m'} (h : FopenRegionFrame l sp0 true m m') :
    FopenRegionFrame l sp0 false m m' :=
  ⟨h.sourcePipe, h.sinkPipe, h.inj, h.zero, h.foreignMap, h.protectedByte, h.rodataByte,
   fun a hc => h.dataByte a ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun hf => by cases hf⟩⟩

theorem ofSame {l sp0 kh m m'} (hinj : AllInjective m)
    (hpSrc : m'.pipe? l.ports.source = m.pipe? l.ports.source)
    (hpSnk : m'.pipe? l.ports.sink = m.pipe? l.ports.sink)
    (hcs : m'.currentSpace? = m.currentSpace?) (hb : m'.backing = m.backing) :
    FopenRegionFrame l sp0 kh m m' := by
  have hs : Memory.space m' = Memory.space m := congrArg (·.getD {}) hcs
  exact ⟨hpSrc, hpSnk, hinj.of_space hs, by rw [hs], fun _ _ _ _ _ => by rw [hs],
   fun a _ _ => memByte_of_sameMem hcs hb a,
   fun a _ _ => memByte_of_sameMem hcs hb a,
   fun a _ => memByte_of_sameMem hcs hb a⟩

theorem ofTimers {l sp0 kh m m'} (hinj : AllInjective m) (h : TimersExpired m m') :
    FopenRegionFrame l sp0 kh m m' :=
  ofSame hinj (by simp [KernelData.pipe?, timers_pipes h])
    (by simp [KernelData.pipe?, timers_pipes h]) (timers_currentSpace h) (timers_backing h)

theorem ofPhase {l sp0 kh m m' tid} (hinj : AllInjective m) (h : PhaseChanged m m' tid)
    (cur : m.current = some tid) :
    FopenRegionFrame l sp0 kh m m' :=
  ofSame hinj (by simp [KernelData.pipe?, phase_pipes h])
    (by simp [KernelData.pipe?, phase_pipes h]) (phase_currentSpace h cur) (phase_backing h cur)

/-- A `KeptBytes` step preserves `FopenRegionFrame` whenever every write range is
    numerically disjoint from protected stack, `.rodata`, and clean `.data`. -/
theorem ofKeptBytes {l ds0 H0 kh m m' W}
    (cut : CutState l .checkpoint ds0 H0)
    (hinj : AllInjective m)
    (fr : KeptBytes m m' W)
    (hW : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit ∧
      ((0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 - 48).toNat) ∨
       (w.1 = errnoAddr 0x418078 ∧ w.2 = 4) ∨
       (kh = false ∧ w.1 = ListAdd.head ∧ w.2 = 8) ∨
       (∀ r ∈ (heapEnv l).foreign, NumDisjoint r w))) :
    FopenRegionFrame l (readerSp l ds0) kh m m' := by
  have hsp : Memory.space m' = Memory.space m := fr.space
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  obtain ⟨_, hbot48, hbotLe, htopEq, htopLim, hbotEq, hstkMem⟩ := stackForeign_bounds cut
  have htopLimU : readerStackTop l ≤ Memory.userLimit := by rw [← htopEq]; omega
  have hbytes {a : BitVec 64} (hlim : a.toNat < Memory.userLimit)
      (hdisj : ∀ w ∈ W, a.toNat + 1 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ a.toNat) :
      memByte m' a = memByte m a :=
    fr.bytes a hlim (fun w hw => hinj.apart (by omega) (hW w hw).1 (hdisj w hw))
  have hfl : 0x419000 + 2304 ≤ (readerSp l ds0).toNat := readerSp_floor_of_cut cut
  have h48 : (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ (readerSp l ds0).toNat; omega))]; rfl
  refine ⟨by simp [KernelData.pipe?, keptBytes_pipes fr],
    by simp [KernelData.pipe?, keptBytes_pipes fr],
    hinj.of_space hsp, by rw [hsp], fun _ _ _ _ _ => by rw [hsp], ?_, ?_, ?_⟩
  · intro a hlo hhi
    apply hbytes (Nat.lt_of_lt_of_le hhi htopLimU)
    intro w hw
    rcases (hW w hw).2 with ⟨_, hhiW⟩ | ⟨hw1, hw2⟩ | ⟨_, hw1, hw2⟩ | hfor
    · exact .inr (Nat.le_trans hhiW hlo)
    · rw [hw1, hw2]; right; change (errnoAddr (0x418078 : Ptr)).toNat + 4 ≤ a.toNat
      have : (errnoAddr (0x418078 : Ptr)).toNat + 4 ≤ 0x419000 := by decide
      omega
    · rw [hw1, hw2]; right; change ListAdd.head.toNat + 8 ≤ a.toNat
      have : ListAdd.head.toNat + 8 ≤ 0x419000 := by decide
      omega
    · have hdisj := hfor _ hstkMem
      rw [← htopEq] at hhi
      rcases hdisj with hl | hr
      · left; change (BitVec.ofNat 64 (launchStack l).bottom).toNat + ((launchStack l).top - (launchStack l).bottom) ≤ w.1.toNat at hl
        rw [hbotEq] at hl; omega
      · right; change w.1.toNat + w.2 ≤ (BitVec.ofNat 64 (launchStack l).bottom).toNat at hr
        rw [hbotEq] at hr; omega
  · intro a hlo hhi
    apply hbytes (by change a.toNat < 0x800000000000; omega)
    intro w hw
    rcases (hW w hw).2 with ⟨hloW, _⟩ | ⟨hw1, hw2⟩ | ⟨_, hw1, hw2⟩ | hfor
    · left; omega
    · left; rw [hw1]; change a.toNat + 1 ≤ (errnoAddr (0x418078 : Ptr)).toNat
      have : 0x413000 + 0x2de8 ≤ (errnoAddr (0x418078 : Ptr)).toNat := by decide
      omega
    · left; rw [hw1]; change a.toNat + 1 ≤ ListAdd.head.toNat
      have : 0x413000 + 0x2de8 ≤ ListAdd.head.toNat := by decide
      omega
    · have hroMem : ((0x413000 : BitVec 64), 0x2de8) ∈ (heapEnv l).foreign := by simp [heapEnv]
      rcases hfor _ hroMem with hl | hr
      · left; change 0x413000 + 0x2de8 ≤ w.1.toNat at hl; omega
      · right; change w.1.toNat + w.2 ≤ 0x413000 at hr; omega
  · intro a hc
    obtain ⟨hlo, hhi, _, hnotErr, hnotHead⟩ := hc
    apply hbytes (by change a.toNat < 0x800000000000; omega)
    intro w hw
    rcases (hW w hw).2 with ⟨hloW, _⟩ | ⟨hw1, hw2⟩ | ⟨hkh, hw1, hw2⟩ | hfor
    · left; omega
    · rw [hw1, hw2]; omega
    · have hnh := hnotHead hkh
      rw [hw1, hw2]; omega
    · have hdaMem : ((0x416fa0 : BitVec 64), 0x1220) ∈ (heapEnv l).foreign := by simp [heapEnv]
      rcases hfor _ hdaMem with hl | hr
      · left; change 0x416fa0 + 0x1220 ≤ w.1.toNat at hl; omega
      · right; change w.1.toNat + w.2 ≤ 0x416fa0 at hr; omega

/-- A `HeapPost` preserves `FopenRegionFrame` with `keepHead = true` (malloc never writes `ListAdd.head`). -/
theorem ofHeapPost {l ds0 H0 c o H' depth req}
    (cut : CutState l .checkpoint ds0 H0)
    (hE : c.E = heapEnv l) (hOld : HeapWF c.E c.H) (hTp : c.tp = 0x418078)
    (hp : HeapPost c o H' depth req)
    (hScrLo : 0x419000 ≤ (scratchBase c depth).toNat)
    (hScrHi : (scratchBase c depth).toNat + depth ≤ (readerSp l ds0 - 48).toNat) :
    FopenRegionFrame l (readerSp l ds0) true c.call.mem o.store := by
  have offOfForeign {r : Llama2c.Range} (hr : r ∈ (heapEnv l).foreign) {x : Nat}
      (hlo : r.1.toNat ≤ x) (hhi : x < r.1.toNat + r.2) : OffHeap c.H H' x := by
    intro reg hreg ⟨rlo, rhi⟩
    have hdisj : NumDisjoint reg.range r := by
      rcases List.mem_append.mp hreg with hm | hm
      · exact hOld.regionsForeign reg hm r (hE ▸ hr)
      · exact hp.inv.1.regionsForeign reg hm r (hE ▸ hr)
    change reg.base.toNat + reg.len ≤ r.1.toNat ∨ r.1.toNat + r.2 ≤ reg.base.toNat at hdisj
    omega
  have hfl : 0x419000 + 2304 ≤ (readerSp l ds0).toNat := readerSp_floor_of_cut cut
  have h48 : (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ (readerSp l ds0).toNat; omega))]; rfl
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  obtain ⟨_, hbot48, hbotLe, htopEq, htopLim, hbotEq, hstkMem⟩ := stackForeign_bounds cut
  refine ⟨by simp [KernelData.pipe?, hp.frame.kernel.pipes],
    by simp [KernelData.pipe?, hp.frame.kernel.pipes], hp.inj, hp.mappingAt_pageZero hOld (by decide),
    fun r hr x hlo hhi => hp.frame.mappings x (offOfForeign hr hlo hhi), ?_, ?_, ?_⟩
  · intro a hlo hhi
    have hlim : a.toNat < Memory.userLimit := by rw [← htopEq] at hhi; omega
    have hoff : OffHeap c.H H' a.toNat := offOfForeign hstkMem (by dsimp only; rw [hbotEq]; omega)
      (by dsimp only; rw [hbotEq]; rw [← htopEq] at hhi; omega)
    apply hp.frame.bytes a hlim hoff
    intro w hw
    simp only [ownWrites, scratch, hTp, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have : ctxAddr.toNat + ctxSize ≤ 0x419000 := by decide
      dsimp only; omega
    · have : (errnoAddr (0x418078 : Ptr)).toNat + 4 ≤ 0x419000 := by decide
      dsimp only; omega
    · dsimp only; omega
  · intro a hlo hhi
    have hroMem : ((0x413000 : BitVec 64), 0x2de8) ∈ (heapEnv l).foreign := by simp [heapEnv]
    have hoff : OffHeap c.H H' a.toNat := offOfForeign hroMem hlo hhi
    apply hp.frame.bytes a (by change a.toNat < 0x800000000000; omega) hoff
    intro w hw
    simp only [ownWrites, scratch, hTp, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have : 0x413000 + 0x2de8 ≤ ctxAddr.toNat := by decide
      dsimp only; omega
    · have : 0x413000 + 0x2de8 ≤ (errnoAddr (0x418078 : Ptr)).toNat := by decide
      dsimp only; omega
    · dsimp only; omega
  · intro a hc
    obtain ⟨hlo, hhi, hnotCtx, hnotErr, _⟩ := hc
    have hdaMem : ((0x416fa0 : BitVec 64), 0x1220) ∈ (heapEnv l).foreign := by simp [heapEnv]
    have hoff : OffHeap c.H H' a.toNat := offOfForeign hdaMem hlo hhi
    apply hp.frame.bytes a (by change a.toNat < 0x800000000000; omega) hoff
    intro w hw
    simp only [ownWrites, scratch, hTp, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hnotCtx
    · exact hnotErr
    · dsimp only; omega

/-! ## 4. Derived preservation theorems from `FopenRegionFrame` -/

theorem readable_of_foreign {l sp0 kh m m'} (fr : FopenRegionFrame l sp0 kh m m')
    {a : BitVec 64} {n : Nat} (rd : Readable m a n)
    (hfor : FileHeap.Foreign (heapEnv l) a n) : Readable m' a n := by
  obtain ⟨r, hr, rlo, rhi⟩ := hfor
  refine ⟨rd.1, fun i hi => ?_⟩
  obtain ⟨mp, hmap, hperm⟩ := rd.2 i hi
  have hmap' := fr.foreignMap r hr (a.toNat + i) (by omega) (by omega)
  exact ⟨mp, hmap'.trans hmap, hperm⟩

theorem writable_of_foreign {l sp0 kh m m'} (fr : FopenRegionFrame l sp0 kh m m')
    {a : BitVec 64} {n : Nat} (wr : Writable Img.code m a n)
    (hfor : FileHeap.Foreign (heapEnv l) a n)
    (hcode : ∀ x ∈ Img.code, FileHeap.Foreign (heapEnv l) x.1 1) :
    Writable Img.code m' a n := by
  obtain ⟨r, hr, rlo, rhi⟩ := hfor
  refine ⟨wr.1, fun i hi => ?_, ?_⟩
  · obtain ⟨mp, hm, hp⟩ := wr.2.1 i hi
    exact ⟨mp, (fr.foreignMap r hr (a.toNat + i) (by omega) (by omega)).trans hm, hp⟩
  · intro x hx i hi j hj cell left right
    obtain ⟨rc, hrc, clo, chi⟩ := hcode x hx
    have hi0 : i = 0 := by omega
    subst hi0
    have heqC : Memory.location (Memory.space m') (x.1 + BitVec.ofNat 64 0).toNat =
        Memory.location (Memory.space m) (x.1 + BitVec.ofNat 64 0).toNat := by
      simp only [BitVec.add_zero, Memory.location, AddressSpace.resolve]
      rw [fr.foreignMap rc hrc x.1.toNat clo chi]
    have heqA : Memory.location (Memory.space m') (a + BitVec.ofNat 64 j).toNat =
        Memory.location (Memory.space m) (a + BitVec.ofNat 64 j).toNat := by
      have e := toNat_add_ofNat wr.1 hj
      rw [e, Memory.location, Memory.location, AddressSpace.resolve, AddressSpace.resolve,
        fr.foreignMap r hr (a.toNat + j) (by omega) (by omega)]
    rw [heqC] at left
    rw [heqA] at right
    exact wr.2.2 x hx 0 (by omega) j hj cell left right

theorem dataLoad {l sp0 kh m m'} (fr : FopenRegionFrame l sp0 kh m m')
    {a : BitVec 64} {bits : Nat} (hlim : a.toNat + bits / 8 ≤ Memory.userLimit)
    (hclean : ∀ i < bits / 8, CleanDataAddr kh (a.toNat + i)) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr
  intro i hi
  have e := toNat_add_ofNat hlim hi
  exact fr.dataByte (a + BitVec.ofNat 64 i) (e ▸ hclean i hi)

theorem cleanDataRange {kh : Bool} {a : BitVec 64} {n : Nat}
    (h : 0x416fa0 ≤ a.toNat ∧ a.toNat + n ≤ 0x416fa0 + 0x1220 ∧
         (a.toNat + n ≤ ctxAddr.toNat ∨ ctxAddr.toNat + ctxSize ≤ a.toNat) ∧
         (a.toNat + n ≤ (errnoAddr 0x418078).toNat ∨ (errnoAddr 0x418078).toNat + 4 ≤ a.toNat) ∧
         (a.toNat + n ≤ ListAdd.head.toNat ∨ ListAdd.head.toNat + 8 ≤ a.toNat)) :
    ∀ i < n, CleanDataAddr kh (a.toNat + i) := by
  intro i hi
  exact ⟨by omega, by omega, by omega, by omega, fun _ => by omega⟩

theorem readerKept_of_frame {l ds0 H0 kh m m'}
    (cut : CutState l .checkpoint ds0 H0)
    (kept : ReaderKept l ds0 m)
    (fr : FopenRegionFrame l (readerSp l ds0) kh m m') :
    ReaderKept l ds0 m' := by
  intro a hprot hmapped
  obtain ⟨⟨r, hr, rlo, rhi⟩, _⟩ := readerProtected_foreign cut hprot
  obtain ⟨hmap0, hbyte0⟩ := kept a hprot hmapped
  refine ⟨(fr.foreignMap r hr a.toNat rlo rhi).trans hmap0, ?_⟩
  exact (fr.protectedByte a hprot.1 hprot.2.1).trans hbyte0

theorem rodataAtLaunch_of_frame {l sp0 kh m m'}
    (ro : RodataAtLaunch m) (fr : FopenRegionFrame l sp0 kh m m') :
    RodataAtLaunch m' := by
  have hroMem : ((0x413000 : BitVec 64), 0x2de8) ∈ (heapEnv l).foreign := by simp [heapEnv]
  refine ⟨fun a n hlo hhi => readable_of_foreign fr (ro.access a n hlo hhi) ⟨_, hroMem, hlo, hhi⟩,
    fun a hlo hhi => (fr.rodataByte a hlo hhi).trans (ro.byte a hlo hhi), fr.inj⟩

theorem fileRep_data_of_frame {l sp0 kh m m' p kind}
    (fr : FopenRegionFrame l sp0 kh m m')
    (hcode : ∀ x ∈ Img.code, FileHeap.Foreign (heapEnv l) x.1 1)
    (rep : FileRep m p kind)
    (hpClean : ∀ i < Musl.Stdio.fileBytes, CleanDataAddr kh (p.toNat + i))
    (hbufFor : FileHeap.Foreign (heapEnv l) (kind.buffer p) kind.capacity) :
    FileRep m' p kind := by
  have hdaMem : ((0x416fa0 : BitVec 64), 0x1220) ∈ (heapEnv l).foreign := by simp [heapEnv]
  have hpFor : FileHeap.Foreign (heapEnv l) p Musl.Stdio.fileBytes := by
    have h0 := (hpClean 0 (by decide)).1
    have h231 := (hpClean 231 (by decide)).2.1
    exact ⟨_, hdaMem, by change 0x416fa0 ≤ p.toNat; omega, by change p.toNat + 232 ≤ 0x416fa0 + 0x1220; omega⟩
  have hfield : ∀ off bits, (off, bits) ∈ Musl.Stdio.repWords → field m' p off bits = field m p off bits := by
    intro off bits hmem
    obtain ⟨hpos, hfit⟩ := Musl.Stdio.repWordsFit (off, bits) hmem
    have haddr := toNat_add_ofNat rep.readable.1 (i := off) (by omega)
    apply dataLoad fr (by rw [haddr]; have := rep.readable.1; omega)
    intro i hi; rw [haddr, Nat.add_assoc]; exact hpClean (off + i) (by omega)
  exact rep.words (readable_of_foreign fr rep.readable hpFor)
    (writable_of_foreign fr rep.writable hpFor hcode)
    (readable_of_foreign fr rep.bufRead hbufFor)
    (writable_of_foreign fr rep.bufWrite hbufFor hcode) hfield

theorem readerStatics_of_frame {l ds0 H0 kh} {s s' : KernelState}
    (cut : CutState l .checkpoint ds0 H0)
    (st : ReaderStatics l ds0 s)
    (fr : FopenRegionFrame l (readerSp l ds0) kh s.external s'.external) :
    ReaderStatics l ds0 s' := by
  have hdaMem : ((0x416fa0 : BitVec 64), 0x1220) ∈ (heapEnv l).foreign := by simp [heapEnv]
  have hcode : ∀ x ∈ Img.code, FileHeap.Foreign (heapEnv l) x.1 1 :=
    cut.extra.locals.layout.instructions
  have hstderrPtr : Readable s'.external 0x416fc0 8 ∧ memLoad s'.external 0x416fc0 64 = Musl.Stdio.stderr :=
    ⟨readable_of_foreign fr st.stderrPtr.1 ⟨_, hdaMem, by decide, by decide⟩,
     (dataLoad fr (by decide) (cleanDataRange (by decide))).trans st.stderrPtr.2⟩
  have herrnoWr : Writable Img.code s'.external 0x4180ac 4 :=
    writable_of_foreign fr st.errnoWrite ⟨_, hdaMem, by decide, by decide⟩ hcode
  have htls : Readable s'.external 0x418078 8 ∧ memLoad s'.external 0x418078 64 = 0x418078 :=
    ⟨readable_of_foreign fr st.tls.1 ⟨_, hdaMem, by decide, by decide⟩,
     (dataLoad fr (by decide) (cleanDataRange (by decide))).trans st.tls.2⟩
  have hnoOut : NoOutputYet l s' := by
    have hp : Spec.Llama2c.pipeBytes s' l.ports.sink = Spec.Llama2c.pipeBytes s l.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, fr.sinkPipe]
    have h40o : memLoad s'.external (Musl.Stdio.stdout + 40) 64 = memLoad s.external (Musl.Stdio.stdout + 40) 64 :=
      dataLoad fr (by decide) (cleanDataRange (by decide))
    have h56o : memLoad s'.external (Musl.Stdio.stdout + 56) 64 = memLoad s.external (Musl.Stdio.stdout + 56) 64 :=
      dataLoad fr (by decide) (cleanDataRange (by decide))
    have h40e : memLoad s'.external (Musl.Stdio.stderr + 40) 64 = memLoad s.external (Musl.Stdio.stderr + 40) 64 :=
      dataLoad fr (by decide) (cleanDataRange (by decide))
    have h56e : memLoad s'.external (Musl.Stdio.stderr + 56) 64 = memLoad s.external (Musl.Stdio.stderr + 56) 64 :=
      dataLoad fr (by decide) (cleanDataRange (by decide))
    refine ⟨hp.trans st.noOutput.sink, ?_, ?_⟩
    · change (memLoad s'.external (Musl.Stdio.stdout + 40) 64).toNat - (memLoad s'.external (Musl.Stdio.stdout + 56) 64).toNat = 0
      rw [h40o, h56o]; exact st.noOutput.stdout
    · change (memLoad s'.external (Musl.Stdio.stderr + 40) 64).toNat - (memLoad s'.external (Musl.Stdio.stderr + 56) 64).toNat = 0
      rw [h40e, h56e]; exact st.noOutput.stderr
  have w := st.mainWindow
  have foreign := cut.extra.locals.layout.stackForeign
  have writable := w.foreignAt foreign (k := 32712) (n := 32712) (by decide) (by decide)
  exact ⟨hstderrPtr, herrnoWr, htls, hnoOut, rodataAtLaunch_of_frame st.rodata fr, fr.zero.trans st.zero,
    ⟨w.low, w.high, readable_of_foreign fr w.read foreign,
      writable_of_foreign fr w.write writable hcode, fr.inj⟩,
    st.floor, st.align, st.top⟩

theorem exitFileTable_nil_of_frame {l ds0 H0} {s : KernelState} {m' : KernelData}
    (cut : CutState l .checkpoint ds0 H0)
    (st0 : Concrete.StdioInv l s H0)
    (tab : Llama2c.Main.Exit.ExitFileTable [] s.external)
    (fr : FopenRegionFrame l (readerSp l ds0) true s.external m') :
    Llama2c.Main.Exit.ExitFileTable [] m' := by
  have hdaMem : ((0x416fa0 : BitVec 64), 0x1220) ∈ (heapEnv l).foreign := by simp [heapEnv]
  have hcode : ∀ x ∈ Img.code, FileHeap.Foreign (heapEnv l) x.1 1 :=
    cut.extra.locals.layout.instructions
  have hheadLoad : memLoad m' ListAdd.head 64 = memLoad s.external ListAdd.head 64 := by
    have hLH : ListAdd.head.toNat = 0x4177c0 := by decide
    have hCtx : ctxAddr.toNat + ctxSize = 0x4177a0 := by decide
    have hErr : (errnoAddr (0x418078 : Ptr)).toNat = 0x4180ac := by decide
    exact dataLoad fr (by decide) (fun i hi => ⟨by omega, by omega, by omega, by omega, fun hf => by cases hf⟩)
  have hheadFor : FileHeap.Foreign (heapEnv l) ListAdd.head 8 := ⟨_, hdaMem, by decide, by decide⟩
  have hrepIn := fileRep_data_of_frame fr hcode st0.staticIn (cleanDataRange (by decide)) ⟨_, hdaMem, by decide, by decide⟩
  have hrepOut := fileRep_data_of_frame fr hcode st0.staticOut (cleanDataRange (by decide)) ⟨_, hdaMem, by decide, by decide⟩
  have hrepErr := fileRep_data_of_frame fr hcode st0.staticErr (cleanDataRange (by decide)) ⟨_, hdaMem, by decide, by decide⟩
  have hstaticRep : ∀ p, Musl.Stdio.Exit.Represented [] p → ∃ kind, FileRep m' p kind := by
    rintro p (rfl | rfl | rfl | ⟨_, hmem, _⟩)
    · exact ⟨.stdin, hrepIn⟩
    · exact ⟨.stdout, hrepOut⟩
    · exact ⟨.stderr, hrepErr⟩
    · cases hmem
  refine
    { list := .inl rfl
      head := readable_of_foreign fr tab.head hheadFor
      headWritable := writable_of_foreign fr tab.headWritable hheadFor hcode
      links := by rw [hheadLoad]; exact tab.links
      refs := ?_
      flag := ⟨readable_of_foreign fr tab.flag.1 ⟨_, hdaMem, by decide, by decide⟩,
        (dataLoad fr (by decide) (cleanDataRange (by decide))).trans tab.flag.2⟩
      stderr := hrepErr
      objects := hstaticRep
      windows := ?_ }
  · intro r hr
    obtain ⟨rd, val⟩ := tab.refs r hr
    simp only [Musl.Stdio.Exit.refs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      exact ⟨readable_of_foreign fr rd ⟨_, hdaMem, by decide, by decide⟩,
        (dataLoad fr (by decide) (cleanDataRange (by decide))).trans val⟩
  · intro p hp
    obtain ⟨_, dr0, co0⟩ := tab.windows p hp
    obtain ⟨_, rep⟩ := hstaticRep p hp
    have hacc : FileAccess m' p := ⟨rep.readable, rep.writable, fun x y _ _ => fr.inj x y trivial trivial⟩
    rcases hp with rfl | rfl | rfl | ⟨_, hmem, _⟩
    · exact ⟨hacc,
        (dataLoad fr (by decide) (cleanDataRange (by decide))).trans (dr0.trans (dataLoad fr (by decide) (cleanDataRange (by decide))).symm),
        (dataLoad fr (by decide) (cleanDataRange (by decide))).trans (co0.trans (dataLoad fr (by decide) (cleanDataRange (by decide))).symm)⟩
    · exact ⟨hacc,
        (dataLoad fr (by decide) (cleanDataRange (by decide))).trans (dr0.trans (dataLoad fr (by decide) (cleanDataRange (by decide))).symm),
        (dataLoad fr (by decide) (cleanDataRange (by decide))).trans (co0.trans (dataLoad fr (by decide) (cleanDataRange (by decide))).symm)⟩
    · exact ⟨hacc,
        (dataLoad fr (by decide) (cleanDataRange (by decide))).trans (dr0.trans (dataLoad fr (by decide) (cleanDataRange (by decide))).symm),
        (dataLoad fr (by decide) (cleanDataRange (by decide))).trans (co0.trans (dataLoad fr (by decide) (cleanDataRange (by decide))).symm)⟩
    · cases hmem

/-! ## 5. Constructing `FopenRegionFrame` for `Fopen.TimerReply`, `denied`, `failed`, and `opened` -/

private theorem requestSpills_bounds {l ds0 H0} (cut : CutState l .checkpoint ds0 H0)
    (htop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    {c : Call} (hrsp : c.rsp = readerSp l ds0 - 96) :
    ∀ w ∈ StackWords.ranges c (OpenEntry.requestSpills c),
      w.1.toNat + w.2 ≤ Memory.userLimit ∧
      (0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 - 48).toNat) := by
  have hfl := readerSp_floor_of_cut cut
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have h48 : (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ (readerSp l ds0).toNat; omega))]; rfl
  intro w hw
  obtain ⟨⟨i, _⟩, hi, rfl⟩ := List.mem_map.mp hw
  have hrange : 1 ≤ i.val ∧ i.val ≤ 14 := by
    simp only [OpenEntry.requestSpills, OpenEntry.widen, OpenEntry.callSpills, OpenEntry.searched,
      OpenEntry.spills, OpenEntry.pushed, OpenEntry.flagsSpills, Fmode.stores,
      Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
      List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ⟨⟨j, _⟩, hj, hEq, _⟩ | ⟨⟨j, _⟩, hj, hEq, _⟩
    · have : i.val = j.val := by rw [← hEq]; unfold ModeSearch.deeper; simp
      rw [this]
      rcases hj with (((⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) |
        (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) | ⟨rfl, _⟩ <;> decide
    · have : i.val = 6 + j.val := by rw [← hEq]; unfold ModeSearch.deeper; simp
      rw [this]
      rcases hj with ((((⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) |
        (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) |
        (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) <;> decide
  have haddr : StackWords.slot c i = readerSp l ds0 - BitVec.ofNat 64 (96 + 8 * i.val) := by
    unfold StackWords.slot; rw [hrsp, BitVec.sub_sub, BitVec.ofNat_add]; rfl
  have hnat : (StackWords.slot c i).toNat = (readerSp l ds0).toNat - (96 + 8 * i.val) := by
    rw [haddr, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hnat, h48]
  omega

theorem ofTimerReply {l ds0 H0 a tid e raw m}
    (cut : CutState l .checkpoint ds0 H0)
    (htop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    (hrsp : a.caller.rsp = readerSp l ds0 - 96)
    (hinj : AllInjective a.caller.mem)
    (rep : Fopen.TimerReply a tid e raw m) :
    FopenRegionFrame l (readerSp l ds0) true a.caller.mem m := by
  have frIn : KeptBytes a.caller.mem (Fopen.input a.caller) (StackWords.ranges a.caller (OpenEntry.requestSpills a.caller)) :=
    StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
  have f0 : FopenRegionFrame l (readerSp l ds0) true a.caller.mem (Fopen.input a.caller) :=
    ofKeptBytes cut hinj frIn (fun w hw =>
      let ⟨h1, h2⟩ := requestSpills_bounds cut htop hrsp w hw; ⟨h1, .inl h2⟩)
  obtain ⟨start, exp, ph1⟩ := rep.before
  obtain ⟨k, ret, ph2⟩ := rep.result
  have f1 := f0.trans (ofTimers f0.inj exp)
  have f2 := f1.trans (ofPhase f1.inj ph1 (ph1.current.symm.trans rep.current))
  obtain ⟨hp, hcs, hb, hc⟩ := openReturned_same ret
  have f3 := f2.trans (ofSame f2.inj (by simp [KernelData.pipe?, hp]) (by simp [KernelData.pipe?, hp]) hcs hb)
  exact f3.trans (ofPhase f3.inj ph2 (hc.trans rep.current))

private theorem callSpills_bounds {l ds0 H0} (cut : CutState l .checkpoint ds0 H0)
    (htop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    {c : Call} (hrsp : c.rsp = readerSp l ds0 - 144) :
    ∀ w ∈ Fdopen.prefixRanges c,
      w.1.toNat + w.2 ≤ Memory.userLimit ∧
      (0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 - 48).toNat) := by
  have hfl := readerSp_floor_of_cut cut
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have h48 : (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ (readerSp l ds0).toNat; omega))]; rfl
  intro w hw
  obtain ⟨⟨i, _⟩, hi, rfl⟩ := List.mem_map.mp hw
  have hrange : 1 ≤ i.val ∧ i.val ≤ 9 := by
    simp only [OpenEntry.callSpills, OpenEntry.searched, OpenEntry.spills, OpenEntry.pushed,
      ↓reduceIte, Prod.mk.injEq,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (((⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩) |
      (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)) | ⟨rfl, _⟩ <;> decide
  have haddr : StackWords.slot c i = readerSp l ds0 - BitVec.ofNat 64 (144 + 8 * i.val) := by
    unfold StackWords.slot; rw [hrsp, BitVec.sub_sub, BitVec.ofNat_add]; rfl
  have hnat : (StackWords.slot c i).toNat = (readerSp l ds0).toNat - (144 + 8 * i.val) := by
    rw [haddr, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hnat, h48]
  omega

private theorem slot_sub (c : Call) {n : Nat} (i : Fin (n + 1)) {sp : BitVec 64} {k m : Nat}
    (hc : c.rsp = sp - BitVec.ofNat 64 k) (hm : k + 8 * i.val = m := by decide) :
    StackWords.slot c i = sp - BitVec.ofNat 64 m := by
  unfold StackWords.slot; rw [hc, BitVec.sub_sub, ← BitVec.ofNat_add, hm]

/-- Frame from `a.caller.mem` to `(a.wrap inner).heap vM` entry store (before `malloc`). -/
theorem toMallocEntry {l ds0 H0 a tid e m v inner}
    (cut : CutState l .checkpoint ds0 H0)
    (htop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    (hrsp : a.caller.rsp = readerSp l ds0 - 96)
    (hinj : AllInjective a.caller.mem)
    (rep : Fopen.TimerReply a tid e (Fopen.fd a.token) m)
    (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) :
    FopenRegionFrame l (readerSp l ds0) true a.caller.mem (OpenEntry.callMem inner true) := by
  have hfl := readerSp_floor_of_cut cut
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have h48 : (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ (readerSp l ds0).toNat; omega))]; rfl
  have fRep := ofTimerReply cut htop hrsp hinj rep
  have fChild : FopenRegionFrame l (readerSp l ds0) true m inner.mem := by
    apply ofKeptBytes cut fRep.inj child.frame
    intro w hw
    have hnat144 : (readerSp l ds0 - 144).toNat = (readerSp l ds0).toNat - 144 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 144 ≤ (readerSp l ds0).toNat; omega))]; rfl
    rcases List.mem_cons.mp hw with rfl | hw'
    · have heq : Llama2c.word v 4 - 8 = readerSp l ds0 - 144 := by
        rw [saved.sp, slot_sub a.caller 5 hrsp (m := 136)]; bv_omega
      dsimp only
      rw [heq, hnat144, h48]; exact ⟨by omega, .inl ⟨by omega, by omega⟩⟩
    · obtain rfl := List.mem_singleton.mp hw'
      have heq : StackWords.slot a.caller (6 : Fin 15) = readerSp l ds0 - 144 :=
        slot_sub a.caller (6 : Fin 15) hrsp (m := 144)
      dsimp only
      rw [heq, hnat144, h48]; exact ⟨by omega, .inl ⟨by omega, by omega⟩⟩
  have hInnerRsp : inner.rsp = readerSp l ds0 - 144 :=
    child.sp.trans (slot_sub a.caller 6 hrsp (m := 144))
  have fPref : FopenRegionFrame l (readerSp l ds0) true inner.mem (OpenEntry.callMem inner true) :=
    ofKeptBytes cut fChild.inj (Fdopen.prefixFrame inner) (fun w hw =>
      let ⟨h1, h2⟩ := callSpills_bounds cut htop hInnerRsp w hw; ⟨h1, .inl h2⟩)
  exact (fRep.trans fChild).trans fPref

/-- `FopenRegionFrame` with `keepHead = true` for ANY NULL return of `Fopen.timerSpec`. -/
theorem ofFopenNull {l ds0 H0 a o rs}
    (cut : CutState l .checkpoint ds0 H0)
    (htop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    (hE : a.E = heapEnv l) (hOld : HeapWF a.E a.H) (hTp : a.tp = 0x418078)
    (hrsp : a.caller.rsp = readerSp l ds0 - 96)
    (hfs : Llama2c.word a.caller.args 53 = 0x418078)
    (htls : memLoad a.caller.mem 0x418078 64 = 0x418078)
    (hinj : AllInjective a.caller.mem)
    (hSrcOpen : ∃ id f, a.caller.mem.openFiles.openFiles.get? id = some f ∧ f.target = .pipe l.ports.source)
    (hSnkOpen : ∃ id f, a.caller.mem.openFiles.openFiles.get? id = some f ∧ f.target = .pipe l.ports.sink)
    (res : Fopen.TimerResult a l.tid o rs)
    (hnull : Llama2c.word o.values 0 = 0) :
    FopenRegionFrame l (readerSp l ds0) true a.caller.mem o.store := by
  have hfl := readerSp_floor_of_cut cut
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have h48 : (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ (readerSp l ds0).toNat; omega))]; rfl
  cases res with
  | @denied e v m raw nominal rep _ _ saved _ normFr _ exp =>
    have fRep := ofTimerReply cut htop hrsp hinj rep
    have hv53 : Llama2c.word v 53 = 0x418078 := (congrArg Prod.fst saved.ctrl).trans hfs
    have hv4 : Llama2c.word v 4 = readerSp l ds0 - 136 :=
      saved.sp.trans (slot_sub a.caller 5 hrsp (m := 136))
    have hsp144 : Llama2c.word v 4 - 8 = readerSp l ds0 - 144 := by rw [hv4]; bv_omega
    have hnat144 : (readerSp l ds0 - 144).toNat = (readerSp l ds0).toNat - 144 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 144 ≤ (readerSp l ds0).toNat; omega))]; rfl
    have hspFr : KeptBytes m (Fopen.spilled v m) [(Llama2c.word v 4 - 8, 8)] := KeptBytes.store _ _ _
    have htlsSp : memLoad (Fopen.spilled v m) 0x418078 64 = 0x418078 := by
      have fSp : FopenRegionFrame l (readerSp l ds0) true m (Fopen.spilled v m) := by
        apply ofKeptBytes cut fRep.inj hspFr
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        dsimp only
        rw [hsp144, hnat144, h48]; exact ⟨by omega, .inl ⟨by omega, by omega⟩⟩
      have h1 := dataLoad (fRep.trans fSp) (a := 0x418078) (bits := 64) (by decide) (cleanDataRange (by decide))
      exact h1.trans htls
    have herrSlot : Musl.errnoSlot (Fopen.spilled v m) (Llama2c.word v 53) = errnoAddr 0x418078 := by
      unfold Musl.errnoSlot; rw [hv53, htlsSp]; rfl
    have fNorm : FopenRegionFrame l (readerSp l ds0) true m nominal := by
      apply ofKeptBytes cut fRep.inj normFr
      intro w hw
      simp only [Fopen.normRanges, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · dsimp only; rw [hsp144, hnat144, h48]; exact ⟨by omega, .inl ⟨by omega, by omega⟩⟩
      · have h160 : Llama2c.word v 4 - 8 - 16 = readerSp l ds0 - 160 := by rw [hv4]; bv_omega
        have hn160 : (readerSp l ds0 - 160).toNat = (readerSp l ds0).toNat - 160 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 160 ≤ (readerSp l ds0).toNat; omega))]; rfl
        dsimp only; rw [h160, hn160, h48]; exact ⟨by omega, .inl ⟨by omega, by omega⟩⟩
      · have h176 : Llama2c.word v 4 - 8 - 32 = readerSp l ds0 - 176 := by rw [hv4]; bv_omega
        have hn176 : (readerSp l ds0 - 176).toNat = (readerSp l ds0).toNat - 176 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 176 ≤ (readerSp l ds0).toNat; omega))]; rfl
        dsimp only; rw [h176, hn176, h48]; exact ⟨by omega, .inl ⟨by omega, by omega⟩⟩
      · rw [herrSlot]
        exact ⟨by decide, .inr (.inl ⟨rfl, rfl⟩)⟩
    exact (fRep.trans fNorm).trans (ofTimers fNorm.inj exp)
  | opened _ _ _ _ nz eqAx _ =>
    exact (nz (eqAx.symm.trans hnull)).elim
  | @failed e m v inner mid rsM close nominal rep saved child fdPost zeroMid closed _ exp =>
    have fToM := toMallocEntry cut htop hrsp hinj rep saved child
    obtain ⟨nomFd, ⟨_, _, hdescNom, vM, mM, H', hliveM, hheapM, _, _, _, failOrFin⟩, expFd, sameMid⟩ := fdPost
    have hzeroNom : Llama2c.word nomFd.values 0 = 0 := by
      have := congrArg (fun x : Fdopen.Out => Llama2c.word x.values 0) sameMid
      exact this.symm.trans zeroMid
    have hnomStore : nomFd.store = mM.store := by
      rcases failOrFin with ⟨_, _, hst⟩ | ⟨_, _, hopened, _⟩
      · exact hst
      · exact (hopened.rep.nonnull hzeroNom).elim
    have hInnerRsp : inner.rsp = readerSp l ds0 - 144 :=
      child.sp.trans (slot_sub a.caller 6 hrsp (m := 144))
    have hcallRsp : ((a.wrap inner).heap vM).call.rsp = readerSp l ds0 - 192 :=
      hliveM.stack.trans (slot_sub inner 6 hInnerRsp (m := 192))
    have hscrBase : scratchBase ((a.wrap inner).heap vM) stackScratch = readerSp l ds0 - 1216 := by
      unfold scratchBase stackScratch; rw [hcallRsp]; bv_omega
    have hscrNat : (scratchBase ((a.wrap inner).heap vM) stackScratch).toNat = (readerSp l ds0).toNat - 1216 := by
      rw [hscrBase, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1216 ≤ (readerSp l ds0).toNat; omega))]; rfl
    have fHeap : FopenRegionFrame l (readerSp l ds0) true (OpenEntry.callMem inner true) mM.store :=
      ofHeapPost cut hE hOld hTp hheapM (by rw [hscrNat]; omega)
        (by rw [hscrNat, h48]; change _ + 1024 ≤ _; omega)
    have fMid : FopenRegionFrame l (readerSp l ds0) true a.caller.mem mid.store :=
      (fToM.trans fHeap).trans (ofTimers fHeap.inj (hnomStore ▸ expFd))
    obtain ⟨stC, expC, phB⟩ := closed.before
    obtain ⟨argsC, kC, harg1C, effC, phA⟩ := closed.effect
    have hnkMid : NoKvm mid.store :=
      expiredNoKvm expFd (hnomStore.symm ▸ hheapM.sys.ready.kvm)
    have hfdEq : (argsC.arg1.setWidth 32).toNat = a.kind.fd := by
      rw [harg1C]; cases ht : a.token <;> simp [ht, Fopen.Context.kind, Fopen.fd, FileKind.fd]
    have hcurClose : close.1.external.current = some l.tid := by
      obtain ⟨ans, call, _, hcomp, hok, _⟩ := closed.completed
      rw [← hok.1]
      cases hcur : close.1.external.current with
      | none => simp [Ladder.completedSyscall, hcur] at hcomp
      | some tid' =>
        simp only [Ladder.completedSyscall, hcur, Option.bind_eq_bind, Option.bind_some] at hcomp
        obtain ⟨t_, _, hcomp⟩ := Option.bind_eq_some_iff.mp hcomp
        repeat' (split at hcomp <;> try contradiction)
        all_goals exact congrArg (fun c : Ladder.Syscall => some c.tid) (Option.some.inj hcomp)
    have hcurStC : stC.current = some l.tid := phB.current.symm.trans hcurClose
    have hnkCl : NoKvm close.1.external := phB.noKvm (expiredNoKvm expC hnkMid)
    have hdescCl : DescriptorIs close.1.external (argsC.arg1.setWidth 32).toNat (.file a.inode) := by
      rw [hfdEq]
      exact descriptorIs_phase (descriptorIs_timers hdescNom (timersExpired_trans expFd expC)) phB hcurStC
    have pipeAtClose {p : PipeId}
        (hopen0 : ∃ id f, a.caller.mem.openFiles.openFiles.get? id = some f ∧ f.target = .pipe p) :
        ∃ id f, close.1.external.openFiles.openFiles.get? id = some f ∧ f.target = .pipe p := by
      obtain ⟨id, f, h0, ht⟩ := hopen0
      have frIn := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
      have h1 : (Fopen.input a.caller).openFiles.openFiles.get? id = some f := by rw [keptBytes_openFiles frIn]; exact h0
      obtain ⟨st1, ex1, ph1⟩ := rep.before
      obtain ⟨k1, ret1, ph2⟩ := rep.result
      have h2 := timers_pipe_lookup ex1 h1 ht
      have h3 : e.1.external.openFiles.openFiles.get? id = some f := by rw [phase_openFiles ph1]; exact h2
      have h4 := pipeOpen_of_openReturned ret1 h3 ht
      have h5 : m.openFiles.openFiles.get? id = some f := by rw [phase_openFiles ph2]; exact h4
      have h6 : inner.mem.openFiles.openFiles.get? id = some f := by rw [keptBytes_openFiles child.frame]; exact h5
      have h7 : (OpenEntry.callMem inner true).openFiles.openFiles.get? id = some f := by
        rw [keptBytes_openFiles (Fdopen.prefixFrame inner)]; exact h6
      have h8 := pipeOpen_of_heapPost hheapM h7 ht
      have h9 := timers_pipe_lookup (timersExpired_trans (hnomStore ▸ expFd) expC) h8 ht
      exact ⟨id, f, by rw [phase_openFiles phB]; exact h9, ht⟩
    have hClDesc := Llama2c.Main.Cleanup.Close.descriptions hnkCl hdescCl effC
    obtain ⟨idS, fS, hS1, hS2⟩ := pipeAtClose hSrcOpen
    obtain ⟨idK, fK, hK1, hK2⟩ := pipeAtClose hSnkOpen
    have hpSrc : kC.pipe? l.ports.source = close.1.external.pipe? l.ports.source := hClDesc.queue idS fS l.ports.source hS1 hS2
    have hpSnk : kC.pipe? l.ports.sink = close.1.external.pipe? l.ports.sink := hClDesc.queue idK fK l.ports.sink hK1 hK2
    have f1 := fMid.trans (ofTimers fMid.inj expC)
    have f2 := f1.trans (ofPhase f1.inj phB hcurStC)
    obtain ⟨hcsCl, hbCl, hcCl⟩ := closeOutcome_space effC hnkCl
    have f3 := f2.trans (ofSame f2.inj hpSrc hpSnk hcsCl hbCl)
    have f4 := f3.trans (ofPhase f3.inj phA (hcCl.trans hcurClose))
    exact f4.trans (ofTimers f4.inj exp)

/-- `FopenRegionFrame` with `keepHead = false` on the non-null (`opened`) branch
    anchored at the exact `FileMalloc l` witness `p`. -/
theorem ofFopenOpened {l ds0 H0} {p : FileMalloc l} {nom : Fdopen.Out} {o : Fopen.Out}
    (cut : CutState l .checkpoint ds0 H0)
    (htop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    (hE : p.a.E = heapEnv l) (hOld : HeapWF p.a.E p.a.H) (hTp : p.a.tp = 0x418078)
    (hrsp : p.a.caller.rsp = readerSp l ds0 - 96)
    (hOld0 : p.a.old = 0)
    (hinj : AllInjective p.a.caller.mem)
    (hfin : Fdopen.Finished (p.a.wrap p.inner) p.mid p.J nom)
    (hexp : TimersExpired nom.store o.store) :
    FopenRegionFrame l (readerSp l ds0) false p.a.caller.mem o.store := by
  have hfl := readerSp_floor_of_cut cut
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have h48 : (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ (readerSp l ds0).toNat; omega))]; rfl
  have fToM := toMallocEntry cut htop hrsp hinj p.opened p.saved p.child
  have hInnerRsp : p.inner.rsp = readerSp l ds0 - 144 :=
    p.child.sp.trans (slot_sub p.a.caller 6 hrsp (m := 144))
  have hcallRsp : ((p.a.wrap p.inner).heap p.args).call.rsp = readerSp l ds0 - 192 :=
    p.live.stack.trans (slot_sub p.inner 6 hInnerRsp (m := 192))
  have hscrBase : scratchBase ((p.a.wrap p.inner).heap p.args) 720 = readerSp l ds0 - 912 := by
    unfold scratchBase; rw [hcallRsp]; bv_omega
  have hscrNat : (scratchBase ((p.a.wrap p.inner).heap p.args) 720).toNat = (readerSp l ds0).toNat - 912 := by
    rw [hscrBase, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 912 ≤ (readerSp l ds0).toNat; omega))]; rfl
  have fHeap : FopenRegionFrame l (readerSp l ds0) true (OpenEntry.callMem p.inner true) p.mid.store :=
    ofHeapPost cut hE hOld hTp p.heap (by rw [hscrNat]; omega)
      (by rw [hscrNat, h48]; omega)
  have hmidSp : Llama2c.word p.mid.values 4 = readerSp l ds0 - 184 := by
    rw [p.heap.returns.2.1, hcallRsp]; bv_omega
  have hchildSlot : Fdopen.childSlot p.inner = readerSp l ds0 - 192 :=
    slot_sub p.inner 6 hInnerRsp (m := 192)
  have hown : (Llama2c.word nom.values 0, allocationBytes) ∈ p.J.allocs := hfin.owned
  have hinvP : HeapInv (heapEnv l) p.mid.store p.J := by
    have hi : HeapInv p.a.E p.mid.store p.J := p.heap.inv
    rwa [hE] at hi
  have hfpLim : (Llama2c.word nom.values 0).toNat + allocationBytes ≤ Memory.userLimit :=
    (FileHeap.allocationAccess hinvP hown).1.1
  have hfpFor : ∀ r ∈ (heapEnv l).foreign, NumDisjoint r (Llama2c.word nom.values 0, allocationBytes) := by
    intro r hr
    exact (alloc_foreign hinvP hown ⟨r, hr, Nat.le_refl _, Nat.le_refl _⟩).symm
  obtain ⟨ws, frFin, hws⟩ := hfin.frame
  have fFin : FopenRegionFrame l (readerSp l ds0) false p.mid.store nom.store := by
    apply ofKeptBytes cut p.heap.inj frFin
    intro w hw
    have stackSlot {k : Nat} (hlo : 184 ≤ k) (hhi : k ≤ 400) :
        (readerSp l ds0 - BitVec.ofNat 64 k).toNat + 8 ≤ Memory.userLimit ∧
        (0x419000 ≤ (readerSp l ds0 - BitVec.ofNat 64 k).toNat ∧
         (readerSp l ds0 - BitVec.ofNat 64 k).toNat + 8 ≤ (readerSp l ds0 - 48).toNat) := by
      have hn : (readerSp l ds0 - BitVec.ofNat 64 k).toNat = (readerSp l ds0).toNat - k := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hn, h48]; omega
    rcases hws w hw with (rfl | ⟨j, rfl⟩) | hins
    · refine ⟨by dsimp only; change _ + 232 ≤ Memory.userLimit; change _ + 1264 ≤ Memory.userLimit at hfpLim; omega,
        .inr (.inr (.inr (fun r hr =>
          NumDisjoint.within (x := r) (r := r) (y := (Llama2c.word nom.values 0, 232))
            (s := (Llama2c.word nom.values 0, allocationBytes))
            ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨Nat.le_refl _, by dsimp only; change _ + 232 ≤ _ + 1264; omega⟩
            (hfpFor r hr))))⟩
    · have heq : StackWords.slot ⟨p.mid.values, p.mid.store⟩ j =
          readerSp l ds0 - BitVec.ofNat 64 (184 + 8 * j.val) := by
        unfold StackWords.slot Call.rsp; rw [hmidSp, BitVec.sub_sub, BitVec.ofNat_add]; rfl
      have ⟨h1, h2⟩ := stackSlot (k := 184 + 8 * j.val) (by omega) (by have := j.isLt; omega)
      rw [heq]; exact ⟨h1, .inl h2⟩
    · simp only [Fdopen.insertRanges, hOld0, ite_true, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false, hchildSlot] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl
      · have ⟨h1, h2⟩ := stackSlot (k := 192) (by decide) (by decide)
        exact ⟨h1, .inl h2⟩
      · have heq : readerSp l ds0 - 192 - 8 = readerSp l ds0 - BitVec.ofNat 64 200 := by bv_omega
        have ⟨h1, h2⟩ := stackSlot (k := 200) (by decide) (by decide)
        rw [heq]; exact ⟨h1, .inl h2⟩
      · have heq : readerSp l ds0 - 192 - 16 = readerSp l ds0 - BitVec.ofNat 64 208 := by bv_omega
        have ⟨h1, h2⟩ := stackSlot (k := 208) (by decide) (by decide)
        rw [heq]; exact ⟨h1, .inl h2⟩
      · have heq : readerSp l ds0 - 192 - 32 = readerSp l ds0 - BitVec.ofNat 64 224 := by bv_omega
        have ⟨h1, h2⟩ := stackSlot (k := 224) (by decide) (by decide)
        rw [heq]; exact ⟨h1, .inl h2⟩
      · exact ⟨by decide, .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩
      · have haddr : (Llama2c.word nom.values 0 + 112).toNat = (Llama2c.word nom.values 0).toNat + 112 :=
          toNat_add_ofNat hfpLim (i := 112) (by decide)
        refine ⟨by dsimp only; rw [haddr]; change _ + 1264 ≤ _ at hfpLim; omega,
          .inr (.inr (.inr (fun r hr =>
            NumDisjoint.within (x := r) (r := r) (y := (Llama2c.word nom.values 0 + 112, 8))
              (s := (Llama2c.word nom.values 0, allocationBytes))
              ⟨Nat.le_refl _, Nat.le_refl _⟩
              ⟨by dsimp only; rw [haddr]; omega, by dsimp only; change (Llama2c.word nom.values 0 + 112).toNat + 8 ≤ (Llama2c.word nom.values 0).toNat + 1264; rw [haddr]; omega⟩
              (hfpFor r hr))))⟩
  exact (((fToM.trans fHeap).dropHead).trans fFin).trans (ofTimers fFin.inj hexp)

/-! ## 6. Descriptor-table and `PipeStdioInv` preservation on the `opened` branch -/

/-- After a non-null checkpoint `fopen`, fd 3 is `.file l.ports.model` and all fds `≥ 4` are empty. -/
theorem opened_descriptors {l} {p : FileMalloc l} {nom : Fdopen.Out} {o : Fopen.Out}
    (hToken : p.a.token = false) (hModel : p.a.checkpoint = l.ports.model)
    (hFree : ∃ t, p.a.caller.mem.currentFileTable? = some t ∧ ∀ fd, 3 ≤ fd → t.descriptors.get? fd = none)
    (hfin : Fdopen.Finished (p.a.wrap p.inner) p.mid p.J nom)
    (hexp : TimersExpired nom.store o.store) :
    DescriptorIs o.store 3 (.file l.ports.model) ∧
    ∃ t, o.store.currentFileTable? = some t ∧ ∀ fd, 4 ≤ fd → t.descriptors.get? fd = none := by
  obtain ⟨t0, ht0, hge3⟩ := hFree
  have frIn := StackWords.save_kept p.a.caller (OpenEntry.requestSpills p.a.caller) p.a.caller.mem
  have htIn : (Fopen.input p.a.caller).currentFileTable? = some t0 :=
    (keptBytes_currentFileTable frIn).trans ht0
  obtain ⟨start, exp1, ph1⟩ := p.opened.before
  obtain ⟨k, ret, ph2⟩ := p.opened.result
  have hcurSt : start.current = some l.tid := ph1.current.symm.trans p.opened.current
  have htSt : start.currentFileTable? = some t0 := (expiredSelection exp1).1.trans htIn
  have htEv : p.e.1.external.currentFileTable? = some t0 := (Musl.Stdio.Close.phase_table ph1 hcurSt).trans htSt
  have hret := ret
  rw [hToken] at hret
  have hdescK : DescriptorIs k 3 (.file l.ports.model) ∧
      ∃ tk, k.currentFileTable? = some tk ∧ ∀ fd, 4 ≤ fd → tk.descriptors.get? fd = none := by
    rcases hret with ⟨err, eq, _⟩ | ⟨_, _, _, task, htask, rfl⟩
    · exfalso
      exact (show ¬ Musl.ErrorResult (3 : Ptr) by decide)
        (by rw [show (3 : Ptr) = Fopen.fd false by rfl, eq]; exact Musl.errorResult_result err)
    · have htbl : (p.e.1.external.installOpenFile task.fileTable 3 (OpenLookup.releaseFile p.a.checkpoint) false).currentFileTable? =
          some (t0.insert 3 { openFileId := p.e.1.external.freshOpenFile, closeOnExec := false }) :=
        OpenLookup.installedTable htask htEv 3 p.a.checkpoint
      refine ⟨⟨_, { openFileId := p.e.1.external.freshOpenFile, closeOnExec := false },
          OpenLookup.releaseFile p.a.checkpoint, htbl, ?_, ?_, hModel ▸ rfl⟩, _, htbl, ?_⟩
      · simp [FileTable.insert, Std.TreeMap.get?_eq_getElem?]
      · simp [KernelData.installOpenFile, Std.TreeMap.get?_eq_getElem?]
      · intro fd hfd
        have hne : (3 : DescriptorNumber) ≠ fd := Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hfd)
        have hcmp : compare (3 : DescriptorNumber) fd ≠ .eq := by simpa using hne
        simp only [FileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
          hcmp, ↓reduceIte]
        simpa [Std.TreeMap.get?_eq_getElem?] using hge3 fd (Nat.le_trans (by decide) hfd)
  obtain ⟨hdescK', tk, htkK, hge4K⟩ := hdescK
  have hcurK : k.current = some l.tid := (openReturned_same ret).2.2.2.trans p.opened.current
  have hdescM : DescriptorIs p.openedStore 3 (.file l.ports.model) :=
    descriptorIs_phase hdescK' ph2 hcurK
  have htkM : p.openedStore.currentFileTable? = some tk :=
    (Musl.Stdio.Close.phase_table ph2 hcurK).trans htkK
  have hdescInner := descriptorIs_kept hdescM p.child.frame
  have htkInner : p.inner.mem.currentFileTable? = some tk :=
    (keptBytes_currentFileTable p.child.frame).trans htkM
  have hdescCall := descriptorIs_kept hdescInner (Fdopen.prefixFrame p.inner)
  have htkCall : (OpenEntry.callMem p.inner true).currentFileTable? = some tk :=
    (keptBytes_currentFileTable (Fdopen.prefixFrame p.inner)).trans htkInner
  have hdescMid := descriptorIs_heap p.heap hdescCall
  have htkMid : p.mid.store.currentFileTable? = some tk := by
    have h1 := p.heap.frame.kernel.fileTables
    obtain ⟨_, _, hct0, hct1⟩ := p.heap.frame.kernel.currentTask
    have heq : p.mid.store.currentFileTable? = (OpenEntry.callMem p.inner true).currentFileTable? := by
      unfold KernelData.currentFileTable? KernelData.fileTable?
      rw [hct1, hct0, h1]; rfl
    exact heq.trans htkCall
  obtain ⟨_, frFin, _⟩ := hfin.frame
  have hdescNom := descriptorIs_kept hdescMid frFin
  have htkNom : nom.store.currentFileTable? = some tk := (keptBytes_currentFileTable frFin).trans htkMid
  exact ⟨descriptorIs_timers hdescNom hexp, tk, (expiredSelection hexp).1.trans htkNom, hge4K⟩

/-- Build `HeapInv (heapEnv l) o.store p.J` after a non-null checkpoint `fopen`. -/
theorem opened_heapInv {l ds0 H0} {p : FileMalloc l} {nom : Fdopen.Out} {o : Fopen.Out}
    (cut : CutState l .checkpoint ds0 H0)
    (hE : p.a.E = heapEnv l) (hTp : p.a.tp = 0x418078) (hOld0 : p.a.old = 0)
    (hrsp : p.a.caller.rsp = readerSp l ds0 - 96)
    (hwin0 : Llama2c.Calls.Window p.a.caller.mem (readerSp l ds0 - 96) 2208 488)
    (hOldHere : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (hsub : ∀ x ∈ closeKeep p.a.caller.rsp 488, x ∈ p.a.keep)
    (frOpened : FopenRegionFrame l (readerSp l ds0) false p.a.caller.mem o.store)
    (hfin : Fdopen.Finished (p.a.wrap p.inner) p.mid p.J nom)
    (hexp : TimersExpired nom.store o.store) :
    HeapInv (heapEnv l) o.store p.J := by
  have hfl := readerSp_floor_of_cut cut
  have hcode := cut.extra.locals.layout.instructions
  have hwf488 : FileHeap.Foreign (heapEnv l) (readerSp l ds0 - 96 - 2208) (2208 + 488) := by
    have w0 := cut.extra.locals.heap.window
    have hlow0 := w0.low
    have hsp0Nat := readerSp_eq_top_sub cut
    have hsubEq : readerSp l ds0 - 96 - 2208 = readerSp l ds0 - 2304 := by bv_omega
    have h2304 : (readerSp l ds0 - 2304).toNat = (readerSp l ds0).toNat - 2304 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2304 ≤ (readerSp l ds0).toNat; omega))]; rfl
    obtain ⟨r, hr, rlo, rhi⟩ := cut.extra.locals.layout.stackForeign
    rw [w0.base] at rlo rhi
    refine ⟨r, hr, ?_, ?_⟩ <;> rw [hsubEq, h2304] <;> omega
  have hwf2208 : FileHeap.Foreign (heapEnv l) (readerSp l ds0 - 96 - 2208) 2208 := by
    obtain ⟨r, hr, lo, hi⟩ := hwf488
    exact ⟨r, hr, lo, by omega⟩
  have hwinO : Llama2c.Calls.Window o.store p.a.caller.rsp 2208 488 := by
    rw [hrsp]
    exact ⟨hwin0.low, hwin0.high, readable_of_foreign frOpened hwin0.read hwf488,
      writable_of_foreign frOpened hwin0.write hwf2208 hcode, frOpened.inj⟩
  obtain ⟨_, frFin, _⟩ := hfin.frame
  have hwinMid : Llama2c.Calls.Window p.mid.store p.a.caller.rsp 2208 488 :=
    (hwinO.of_space (timers_space hexp).symm).of_space frFin.space.symm
  have hlayout : StdioLayout p.a.E p.a.tp p.a.caller.rsp 2208 488 := by
    have h2208 : 0x419000 ≤ p.a.caller.rsp.toNat - 2208 := by
      rw [hrsp, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ (readerSp l ds0).toNat; omega))]
      change 0x419000 ≤ (readerSp l ds0).toNat - 96 - 2208; omega
    rw [hE, hTp]
    exact ⟨rfl, cut.extra.locals.layout.text, cut.extra.locals.layout.rodata,
      cut.extra.locals.layout.dataSeg, rfl, by rw [hrsp]; exact hwf488, h2208⟩
  have hwide : HeapPost ((p.a.wrap p.inner).heap p.args) p.mid p.J := by
    have depth := (p.ready.heap p.args p.live p.df).stack.1
    have f := p.heap.frame
    have larger := ScratchDepth.widen_frame (c := (p.a.wrap p.inner).heap p.args) (small := 720) (large := stackScratch)
      (m := p.mid.store) (H := p.J) ⟨f.mappings, f.bytes, f.files, f.kernel⟩ depth (by decide)
    exact { p.heap with frame := ⟨larger.mappings, larger.bytes, larger.files, larger.kernel⟩ }
  have hAlloc : Fdopen.Allocation (p.a.wrap p.inner) p.args p.mid p.J := ⟨p.live, hwide, p.kept⟩
  have hNear := heapAtFileMalloc hlayout hOldHere hwinMid hAlloc hfin hsub
  have hNom := heapAfterFileInit hlayout (by decide) hOld0 p.child.sp hAlloc hfin hNear
  exact hE ▸ heapInv_timers hNom.inv hexp

/-- Build `PipeStdioInv l (FileHeap.owns p.J) [⟨fp, .checkpoint⟩] y` after a non-null checkpoint `fopen`. -/
theorem opened_stdioInv {l ds0 H0} {p : FileMalloc l} {nom : Fdopen.Out} {o : Fopen.Out}
    {s s' : KernelState}
    (cut : CutState l .checkpoint ds0 H0)
    (st0 : Concrete.StdioInv l s H0)
    (hConsumed0 : ExitFile.consumed s.external Musl.Stdio.stdin)
    (hstore : o.store = s'.external)
    (hval : Llama2c.word o.values 0 = Llama2c.word nom.values 0)
    (hToken : p.a.token = false)
    (hOld0 : p.a.old = 0)
    (hpipes : PipeFrame l s')
    (hinvJ : HeapInv (heapEnv l) s'.external p.J)
    (hdesc3 : DescriptorIs s'.external 3 (.file l.ports.model))
    (fr : FopenRegionFrame l (readerSp l ds0) false s.external s'.external)
    (hfin : Fdopen.Finished (p.a.wrap p.inner) p.mid p.J nom)
    (hexp : TimersExpired nom.store o.store) :
    PipeStdioInv l (FileHeap.owns p.J) [⟨Llama2c.word o.values 0, .checkpoint⟩] s' := by
  have hdaMem : ((0x416fa0 : BitVec 64), 0x1220) ∈ (heapEnv l).foreign := by simp [heapEnv]
  have hcode := cut.extra.locals.layout.instructions
  have hrepIn := fileRep_data_of_frame fr hcode st0.staticIn (cleanDataRange (by decide)) ⟨_, hdaMem, by decide, by decide⟩
  have hrepOut := fileRep_data_of_frame fr hcode st0.staticOut (cleanDataRange (by decide)) ⟨_, hdaMem, by decide, by decide⟩
  have hrepErr := fileRep_data_of_frame fr hcode st0.staticErr (cleanDataRange (by decide)) ⟨_, hdaMem, by decide, by decide⟩
  have hfpEq : Llama2c.word o.values 0 = Llama2c.word nom.values 0 := hval
  have hkind : (p.a.wrap p.inner).kind = .checkpoint := by
    simp [Fopen.Context.kind, hToken]
  have hfpRep : FileRep s'.external (Llama2c.word o.values 0) .checkpoint := by
    rw [hfpEq, ← hstore]
    exact fileRep_timers (hkind ▸ hfin.file.rep) hexp
  have hnext0 : field nom.store (Llama2c.word nom.values 0) 112 64 = 0 := hfin.file.next.trans hOld0
  have hlinksNom : Linked nom.store 0 (memLoad nom.store ListAdd.head 64) [⟨Llama2c.word nom.values 0, .checkpoint⟩] :=
    ⟨hfin.file.head, hfin.file.prev, hnext0⟩
  have hheadTimers : memLoad o.store 0x4177c0 64 = memLoad nom.store ListAdd.head 64 :=
    memLoad_congr (fun i _ => memByte_of_sameMem (timers_currentSpace hexp) (timers_backing hexp) _)
  have hlinks : Linked s'.external 0 (memLoad s'.external 0x4177c0 64) [⟨Llama2c.word o.values 0, .checkpoint⟩] := by
    rw [hfpEq, ← hstore, hheadTimers]
    exact linked_timers hlinksNom hexp
  have hown : FileHeap.owns p.J s'.external (Llama2c.word o.values 0) allocationBytes := by
    rw [hfpEq]; exact hfin.owned
  have hsrcPipe : Spec.Llama2c.pipeBytes s' l.ports.source = Spec.Llama2c.pipeBytes s l.ports.source := by
    simp only [Spec.Llama2c.pipeBytes, fr.sourcePipe]
  have hsnkPipe : Spec.Llama2c.pipeBytes s' l.ports.sink = Spec.Llama2c.pipeBytes s l.ports.sink := by
    simp only [Spec.Llama2c.pipeBytes, fr.sinkPipe]
  have hcons' : ExitFile.consumed s'.external Musl.Stdio.stdin :=
    (dataLoad fr (by decide) (cleanDataRange (by decide))).trans
      (hConsumed0.trans (dataLoad fr (by decide) (cleanDataRange (by decide))).symm)
  refine
    { staticIn := hrepIn
      staticOut := hrepOut
      staticErr := hrepErr
      references := ?_
      pipes := hpipes
      stderrLbf := hrepErr.stderrLbf rfl
      noThreads := ⟨readable_of_foreign fr st0.threads.1 ⟨_, hdaMem, by decide, by decide⟩,
        (dataLoad fr (by decide) (cleanDataRange (by decide))).trans st0.threads.2⟩
      needLocks := ⟨readable_of_foreign fr st0.locks.1 ⟨_, hdaMem, by decide, by decide⟩,
        (dataLoad fr (by decide) (cleanDataRange (by decide))).trans st0.locks.2⟩
      listLock := ⟨readable_of_foreign fr st0.listLock.1 ⟨_, hdaMem, by decide, by decide⟩,
        (dataLoad fr (by decide) (cleanDataRange (by decide))).trans st0.listLock.2⟩
      listHead := ⟨readable_of_foreign fr st0.listHead.1 ⟨_, hdaMem, by decide, by decide⟩,
        writable_of_foreign fr st0.listHead.2 ⟨_, hdaMem, by decide, by decide⟩ hcode⟩
      links := hlinks
      distinct := by simp
      kinds := by simp
      two := by simp
      heapFiles := ?_
      slotsApart := ?_
      staticApart := ?_
      input := ?_
      budget := ?_ }
  · intro pair hp
    obtain ⟨rd, val⟩ := st0.references pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨readable_of_foreign fr rd ⟨_, hdaMem, by decide, by decide⟩,
        (dataLoad fr (by decide) (cleanDataRange (by decide))).trans val⟩
  · intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨.inl rfl, hown, hfpRep, hdesc3⟩
  · intro f hf g hg hne
    obtain rfl := List.mem_singleton.mp hf
    obtain rfl := List.mem_singleton.mp hg
    exact (hne rfl).elim
  · intro f hf r hr
    obtain rfl := List.mem_singleton.mp hf
    have hfpLim : (Llama2c.word o.values 0).toNat + allocationBytes ≤ Memory.userLimit :=
      (FileHeap.allocationAccess hinvJ hown).1.1
    have hrFor : FileHeap.Foreign (heapEnv l) r.1 r.2 ∧ r.1.toNat + r.2 ≤ Memory.userLimit := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨⟨_, hdaMem, by decide, by decide⟩, by decide⟩
    exact fr.inj.apart hfpLim hrFor.2 (alloc_foreign hinvJ hown hrFor.1)
  · obtain ⟨consumed, _, hsrc⟩ := st0.input
    refine ⟨consumed, [], ⟨?_, by simp, by simp⟩, ?_⟩
    · rw [hcons']; simp
    · simpa [hsrcPipe] using hsrc
  · change (Spec.Llama2c.pipeBytes s' l.ports.sink).length +
      ((field s'.external Musl.Stdio.stdout 40 64).toNat - (field s'.external Musl.Stdio.stdout 56 64).toNat) +
      ((field s'.external Musl.Stdio.stderr 40 64).toNat - (field s'.external Musl.Stdio.stderr 56 64).toNat) ≤ _
    rw [hsnkPipe,
      show field s'.external Musl.Stdio.stdout 40 64 = field s.external Musl.Stdio.stdout 40 64 from
        dataLoad fr (by decide) (cleanDataRange (by decide)),
      show field s'.external Musl.Stdio.stdout 56 64 = field s.external Musl.Stdio.stdout 56 64 from
        dataLoad fr (by decide) (cleanDataRange (by decide)),
      show field s'.external Musl.Stdio.stderr 40 64 = field s.external Musl.Stdio.stderr 40 64 from
        dataLoad fr (by decide) (cleanDataRange (by decide)),
      show field s'.external Musl.Stdio.stderr 56 64 = field s.external Musl.Stdio.stderr 56 64 from
        dataLoad fr (by decide) (cleanDataRange (by decide))]
    exact st0.budget

end FopenRegionFrame

end ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.FopenFrame
