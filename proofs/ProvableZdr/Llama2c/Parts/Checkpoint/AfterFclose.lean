import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCloseTable
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointAfterFree
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout
import ProvableZdr.Llama2c.Main.Cleanup.ClosePipes
import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.FcloseInterior

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.ReadCheckpoint ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Closures
open ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.FcloseInterior

/-! ## Stack-range geometry from the `.checkpoint` cut -/

theorem checkpointStackRange {l ds0 H0}
    (cut0 : CutState l .checkpoint ds0 H0)
    (htopSp : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit) :
    ∃ bot : Nat,
      bot ≤ (readerSp l ds0).toNat - 31720 ∧
      31720 + 0x419000 ≤ (readerSp l ds0).toNat ∧
      (readerSp l ds0).toNat + 1048 ≤ readerStackTop l ∧
      readerStackTop l ≤ AddressSpace.userAddressLimit ∧
      ∀ (p : BitVec 64) (n : Nat), bot ≤ p.toNat → p.toNat + n ≤ readerStackTop l →
        FileHeap.Foreign (heapEnv l) p n := by
  let p := l.ok.loaded.choose
  let choice := l.ok.loaded.choose_spec.choose
  let stk := Loader.layout p input l.launch choice
  have possible : choice.Possible p := l.ok.loaded.choose_spec.choose_spec.2.1
  have hstkTop : stk.top ≤ AddressSpace.userAddressLimit := possible.stackBelow
  have hlim64 : AddressSpace.userAddressLimit + 2048 < 2 ^ 64 := by decide
  let sp0 := readerSp l ds0
  have hsp0Le : sp0.toNat ≤ AddressSpace.userAddressLimit := htopSp
  have hsp0_992 : (sp0 + 24 + 968).toNat = sp0.toNat + 992 := by
    have h1 : sp0 + 24 + 968 = sp0 + 992 := by bv_omega
    rw [h1, BitVec.toNat_add]
    have h992 : (992 : BitVec 64).toNat = 992 := rfl
    rw [h992, Nat.mod_eq_of_lt (by omega)]
  have lay := cut0.extra.locals.layout
  have hbase : 0x419000 ≤ (sp0 + 24 + 968).toNat - 32712 := lay.stackBase
  have hge31720 : 31720 + 0x419000 ≤ sp0.toNat := by omega
  have hsub : (sp0 + 24 + 968 - BitVec.ofNat 64 32712).toNat = sp0.toNat - 31720 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hsp0_992]; change 32712 ≤ _; omega)), hsp0_992]
    change sp0.toNat + 992 - 32712 = _; omega
  obtain ⟨r, hrMem, hrLo, hrHi⟩ := lay.stackForeign
  change r.1.toNat ≤ (sp0 + 24 + 968 - BitVec.ofNat 64 32712).toNat at hrLo
  change (sp0 + 24 + 968 - BitVec.ofNat 64 32712).toNat + (32712 + 56) ≤ r.1.toNat + r.2 at hrHi
  rw [hsub] at hrLo hrHi
  have hrList : r ∈ ([(0x400000, 0x190), (0x401000, 0x11056), (0x413000, 0x2de8),
      (0x416fa0, 0x1220), (0x418060, 0x150),
      (BitVec.ofNat 64 stk.bottom, stk.top - stk.bottom)] : List Llama2c.Range) := hrMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrList
  have hrEq : r = (BitVec.ofNat 64 stk.bottom, stk.top - stk.bottom) := by
    rcases hrList with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; change _ ≤ 0x400000 + 0x190 at hrHi; omega
    · exfalso; change _ ≤ 0x401000 + 0x11056 at hrHi; omega
    · exfalso; change _ ≤ 0x413000 + 0x2de8 at hrHi; omega
    · exfalso; change _ ≤ 0x416fa0 + 0x1220 at hrHi; omega
    · exfalso; change _ ≤ 0x418060 + 0x150 at hrHi; omega
    · rfl
  subst hrEq
  dsimp only at hrLo hrHi
  have hbotLtTop : stk.bottom < stk.top := by omega
  have hbot64 : (BitVec.ofNat 64 stk.bottom).toNat = stk.bottom := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hbot64] at hrLo hrHi
  refine ⟨stk.bottom, hrLo, hge31720, by change sp0.toNat + 1048 ≤ stk.top; omega, hstkTop, ?_⟩
  intro q n hlo hhi
  refine ⟨(BitVec.ofNat 64 stk.bottom, stk.top - stk.bottom), ?_, ?_, ?_⟩
  · change (BitVec.ofNat 64 stk.bottom, stk.top - stk.bottom) ∈
      ([(0x400000, 0x190), (0x401000, 0x11056), (0x413000, 0x2de8),
        (0x416fa0, 0x1220), (0x418060, 0x150),
        (BitVec.ofNat 64 stk.bottom, stk.top - stk.bottom)] : List Llama2c.Range)
    simp
  · dsimp only; rw [hbot64]; exact hlo
  · dsimp only; rw [hbot64]; change q.toNat + n ≤ stk.bottom + (stk.top - stk.bottom)
    change q.toNat + n ≤ stk.top at hhi; omega

/-! ## Pipe preservation across `fclose` -/

private theorem expiredKernel_pipe {k : KernelData} {file id : OpenFileId} {opened t : OpenFile}
    {st : Timerfd.State} {dl : Deadline} {tm : TimeState} {p : PipeId}
    (hf : k.openFiles.openFiles.get? file = some t) (ht : t.target = .timerfd st)
    (hid : k.openFiles.openFiles.get? id = some opened) (hp : opened.target = .pipe p) :
    (expiredKernel k file st dl tm).openFiles.openFiles.get? id = some opened := by
  have hne : file ≠ id := by
    rintro rfl; cases Option.some.inj (hf.symm.trans hid); rw [ht] at hp; cases hp
  simp only [expiredKernel, KernelData.notifyReady, OpenFileTable.mapEpolls,
    Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map, Std.TreeMap.getElem?_modify]
  have hcmp : compare file id ≠ .eq := by simpa using hne
  simp only [hcmp, ↓reduceIte]
  have hid' : k.openFiles.openFiles[id]? = some opened := by
    simpa [Std.TreeMap.get?_eq_getElem?] using hid
  rw [hid']; simp [hp, OpenTarget.testEpoll]

private theorem timers_pipe_lookup {a b : KernelData} (h : TimersExpired a b)
    {id : OpenFileId} {opened : OpenFile} {p : PipeId}
    (found : a.openFiles.openFiles.get? id = some opened) (hp : opened.target = .pipe p) :
    b.openFiles.openFiles.get? id = some opened := by
  induction h with
  | refl => exact found
  | expire _ hf ht _ _ ih => exact ih (expiredKernel_pipe hf ht found hp)

private theorem timers_pipes {a b : KernelData} (h : TimersExpired a b) : b.pipes = a.pipes := by
  have hr := Mallocng.timers_rest h
  have := congrArg KernelData.pipes hr
  simpa using this

private theorem keptBytes_eq_fields {a b : KernelData} {ws} (h : Llama2c.KeptBytes a b ws) :
    b.pipes = a.pipes ∧ b.openFiles = a.openFiles ∧ b.currentFileTable? = a.currentFileTable? ∧
    (NoKvm a → NoKvm b) := by
  obtain ⟨_, rfl⟩ := h.eq
  exact ⟨rfl, rfl, rfl, fun nk => ⟨nk.files, nk.vms⟩⟩

private theorem phaseChanged_eq_fields {a b : KernelData} {tid : Tid} (h : PhaseChanged a b tid)
    (cur : b.current = some tid) :
    b.pipes = a.pipes ∧ b.openFiles = a.openFiles ∧ b.currentFileTable? = a.currentFileTable? ∧
    (NoKvm a → NoKvm b) := by
  have htab := Close.phase_table h (h.current.symm.trans cur)
  obtain ⟨t, ph, found, _, _, rfl⟩ := h
  exact ⟨rfl, rfl, htab, fun nk => ⟨nk.files, nk.vms⟩⟩

private theorem fcloseOutcome_pipes {l : Launch} {a : Fclose.Context} {o : Fdopen.Out} {rs : List Fopen.Event}
    {s : KernelState}
    (post : Fclose.Timer.Outcome a l.tid o rs)
    (hmem : a.caller.mem = s.external)
    (hkind : a.kind = .checkpoint)
    (nk : NoKvm s.external)
    (desc3 : DescriptorIs s.external 3 (.file l.ports.model))
    (pipe : PipeFrame l s) :
    o.store.pipe? l.ports.source = s.external.pipe? l.ports.source ∧
    o.store.pipe? l.ports.sink = s.external.pipe? l.ports.sink := by
  obtain ⟨_, _, _, mid, records, _, w, inner, result, H_post, _, closed, hook, heapPost, timeEnd, _, _, _, _⟩ := post
  obtain ⟨f, cb, flush, close, _, postClose⟩ := closed.calls
  obtain ⟨start, nominal, beforeT, nomPost, afterT, eqNom⟩ := postClose
  obtain ⟨_, _, beforeS, answers, tid, args, k, m, _, cur, ph1, _, arg1, _, outClose, ph2,
      _, _, _, _, _, midStore, _, _⟩ := nomPost
  have frontF := keptBytes_eq_fields (Fclose.flushFrame flush close)
  have spillF := keptBytes_eq_fields (Close.spillFrame cb)
  have ph1F := phaseChanged_eq_fields ph1 cur
  have nkBeforeS : NoKvm beforeS.external :=
    ph1F.2.2.2 (expiredNoKvm beforeT (spillF.2.2.2 (frontF.2.2.2 (by rw [hmem]; exact nk))))
  have harg3 : (args.arg1.setWidth 32).toNat = 3 := by
    rw [arg1]; change ((BitVec.ofNat 32 a.kind.fd).signExtend 64 |>.setWidth 32).toNat = 3
    rw [hkind]; decide
  have descBeforeS : DescriptorIs beforeS.external (args.arg1.setWidth 32).toNat (.file l.ports.model) := by
    rw [harg3]
    obtain ⟨tab, ent, dsc, htab, hent, hdsc, htgt⟩ := desc3
    refine ⟨tab, ent, dsc, ?_, hent, ?_, htgt⟩
    · rw [ph1F.2.2.1, (expiredSelection beforeT).1, spillF.2.2.1, frontF.2.2.1, hmem]; exact htab
    · rw [ph1F.2.1]
      apply Mallocng.timers_static_lookup beforeT _ (.inl ⟨l.ports.model, htgt⟩)
      rw [spillF.2.1, frontF.2.1, hmem]; exact hdsc
  have hdesc := Llama2c.Main.Cleanup.Close.descriptions nkBeforeS descBeforeS outClose
  have pipeEqAt (fd : DescriptorNumber) (p : PipeId) (mode : BitVec 32)
      (hfd : descriptorFile? s l.tid fd = some (pipeFile p mode)) :
      o.store.pipe? p = s.external.pipe? p := by
    unfold descriptorFile? at hfd
    cases htask : s.external.task? l.tid with
    | none => simp [htask] at hfd
    | some tk =>
      simp only [htask, Option.bind_some, Option.bind_eq_bind] at hfd
      cases hft : s.external.fileTable? tk.fileTable with
      | none => simp [hft] at hfd
      | some tab =>
        simp only [hft, Option.bind_some] at hfd
        cases hsl : tab.descriptors.get? fd with
        | none => rw [hsl] at hfd; cases hfd
        | some sl =>
          rw [hsl] at hfd; dsimp only [Option.bind] at hfd
          have hopBeforeS : beforeS.external.openFiles.openFiles.get? sl.openFileId = some (pipeFile p mode) := by
            rw [ph1F.2.1]
            apply timers_pipe_lookup beforeT _ (p := p) rfl
            rw [spillF.2.1, frontF.2.1, hmem]; exact hfd
          have hkPipe : k.pipe? p = beforeS.external.pipe? p :=
            hdesc.queue sl.openFileId (pipeFile p mode) p hopBeforeS rfl
          have hph2Pipes : m.pipes = k.pipes := by obtain ⟨_, _, _, _, _, rfl⟩ := ph2; rfl
          have hnomPipes : nominal.store.pipes = m.pipes := by
            rw [midStore]; exact (keptBytes_eq_fields (Llama2c.KeptBytes.store m (cb.rsp - 16) (0x40ef27 : Ptr))).1
          have hmidPipes : mid.store.pipes = nominal.store.pipes := timers_pipes afterT
          have hrelPipes : inner.mem.pipes = mid.store.pipes :=
            (keptBytes_eq_fields (Fclose.releaseRangesFrame hook)).1
          have hheapPipes : result.store.pipes = inner.mem.pipes :=
            heapPost.frame.kernel.field_eq KernelData.pipes (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          have houtPipes : o.store.pipes = result.store.pipes := timers_pipes timeEnd
          have hprePipes : beforeS.external.pipes = s.external.pipes := by
            rw [ph1F.1, timers_pipes beforeT, spillF.1, frontF.1, hmem]
          unfold KernelData.pipe? at hkPipe ⊢
          rw [houtPipes, hheapPipes, hrelPipes, hmidPipes, hnomPipes, hph2Pipes]
          exact hkPipe.trans (by rw [hprePipes])
  exact ⟨pipeEqAt 0 l.ports.source 0 pipe.stdin, pipeEqAt 1 l.ports.sink 1 pipe.stdout⟩

/-! ## Unified foreign mapping & byte preservation across `fclose` -/

private def OutsideFcloseZones (sp0 : BitVec 64) (x : Nat) : Prop :=
  ¬ (sp0.toNat - 2304 ≤ x ∧ x < sp0.toNat - 96) ∧
  ¬ (0x417400 ≤ x ∧ x < 0x417400 + 0x3a0) ∧
  ¬ (0x4177c0 ≤ x ∧ x < 0x4177c0 + 8) ∧
  ¬ (0x4180ac ≤ x ∧ x < 0x4180ac + 4)

private theorem memByte_of_space_backing {m₁ m₂ : KernelData}
    (hs : m₁.currentSpace? = m₂.currentSpace?) (hb : m₁.backing = m₂.backing) (addr : BitVec 64) :
    memByte m₁ addr = memByte m₂ addr := by
  have h := Musl.memLoad_of_memory hs hb addr 8
  simp [memLoad] at h
  exact UInt8.toBitVec_inj.mp h

private theorem foreign_mem_preserved {l : Launch} {ds0 : List Decision} {fp : BitVec 64}
    {H : HeapState} {a : Fclose.Context} {o : Fdopen.Out} {rs : List Fopen.Event}
    (post : Fclose.Timer.Outcome a l.tid o rs)
    (context : ReaderFcloseContext l ds0 fp H a)
    (inv0 : HeapInv (heapEnv l) a.caller.mem a.H)
    (hown : FileHeap.owns a.H a.caller.mem fp allocationBytes)
    (hfpLim : fp.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit)
    (hinj0 : Llama2c.AllInjective a.caller.mem)
    (hfloor : 0x419000 + 2304 ≤ (readerSp l ds0).toNat)
    (htop : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    (hcodeFor : ∀ x ∈ (heapEnv l).code, FileHeap.Foreign (heapEnv l) x.1 1) :
    Llama2c.AllInjective o.store ∧
    (Memory.space o.store).mappingAt? 0 = (Memory.space a.caller.mem).mappingAt? 0 ∧
    (∀ p n, FileHeap.Foreign (heapEnv l) p n →
      ∀ i < n, (Memory.space o.store).mappingAt? (p.toNat + i) = (Memory.space a.caller.mem).mappingAt? (p.toNat + i)) ∧
    (∀ p n, FileHeap.Foreign (heapEnv l) p n → Readable a.caller.mem p n → Readable o.store p n) ∧
    (∀ p n, FileHeap.Foreign (heapEnv l) p n → Writable code a.caller.mem p n → Writable code o.store p n) ∧
    (∀ addr : BitVec 64, addr.toNat < Memory.userLimit → FileHeap.Foreign (heapEnv l) addr 1 →
      OutsideFcloseZones (readerSp l ds0) addr.toNat → memByte o.store addr = memByte a.caller.mem addr) := by
  obtain ⟨_, _, _, mid, records, _, w, inner, result, H_post, _, closed, hook, heapPost, timeEnd, _, _, _, _⟩ := post
  obtain ⟨f, cb, flush, close, _, postClose⟩ := closed.calls
  obtain ⟨start, nominal, beforeT, nomPost, afterT, _⟩ := postClose
  obtain ⟨_, _, beforeS, _, tid, _, _, m, _, cur, ph1, _, _, _, _, _, _, _, _, spEq, bkEq, midStore, _, _⟩ := nomPost
  let sp0 := readerSp l ds0
  have hfloor0 : 0x419000 + 2304 ≤ sp0.toNat := hfloor
  have htop0 : sp0.toNat ≤ AddressSpace.userAddressLimit := htop
  have hlimUser : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have hspA : a.caller.rsp.toNat = sp0.toNat - 96 := by
    rw [context.rsp, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ sp0.toNat; omega))]; rfl
  have hchild : (Fclose.childSlot a.caller).toNat = sp0.toNat - 128 := by
    change (a.caller.rsp - BitVec.ofNat 64 (8 * 4)).toNat = _
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hspA]; change 32 ≤ _; omega)), hspA]
    change sp0.toNat - 96 - 32 = _; omega
  have hspF : f.rsp.toNat = sp0.toNat - 128 := by rw [flush.sp]; exact hchild
  have hspCb : cb.rsp.toNat = sp0.toNat - 128 := by rw [close.sp]; exact hchild
  have hspInner : inner.rsp.toNat = sp0.toNat - 128 := by rw [hook.sp]; exact hchild
  have hfront := Fclose.flushFrame flush close
  have hspill := Close.spillFrame cb
  have hrel := Fclose.releaseRangesFrame hook
  have hphMem := ph1.memory (ph1.current.symm.trans cur)
  have hmSp : m.currentSpace? = (Close.saved cb).currentSpace? :=
    spEq.trans (hphMem.1.trans beforeT.memory.1)
  have hmBk : m.backing = (Close.saved cb).backing :=
    bkEq.trans (hphMem.2.trans beforeT.memory.2.1)
  have hmidNomSp : Memory.space mid.store = Memory.space nominal.store := by
    unfold Memory.space; rw [afterT.memory.1]
  have hnomMSp : Memory.space nominal.store = Memory.space m := by
    rw [midStore]; exact (Llama2c.KeptBytes.store m (cb.rsp - 16) (0x40ef27 : Ptr)).space
  have hmCbSp : Memory.space m = Memory.space cb.mem := by
    calc Memory.space m = Memory.space (Close.saved cb) := by unfold Memory.space; rw [hmSp]
    _ = Memory.space cb.mem := hspill.space
  have hmidSp : Memory.space mid.store = Memory.space a.caller.mem :=
    hmidNomSp.trans (hnomMSp.trans (hmCbSp.trans hfront.space))
  have hinnerSp : Memory.space inner.mem = Memory.space a.caller.mem :=
    hrel.space.trans hmidSp
  have houtResSp : Memory.space o.store = Memory.space result.store := by
    unfold Memory.space; rw [timeEnd.memory.1]
  have hinjO : Llama2c.AllInjective o.store := heapPost.inj.of_space houtResSp
  have hinvE : HeapInv (a.heap inner).E a.caller.mem (a.heap inner).H := by
    change HeapInv a.E a.caller.mem a.H; rw [context.env]; exact inv0
  have hmap : ∀ p n, FileHeap.Foreign (heapEnv l) p n →
      ∀ i < n, (Memory.space o.store).mappingAt? (p.toNat + i) = (Memory.space a.caller.mem).mappingAt? (p.toNat + i) := by
    intro p n hfor i hi
    have hforE : FileHeap.Foreign (a.heap inner).E p n := by
      change FileHeap.Foreign a.E p n; rw [context.env]; exact hfor
    have hoff := FileHeap.offHeap hinvE heapPost hforE i hi
    rw [houtResSp, heapPost.frame.mappings _ hoff, hinnerSp]
  have hrd : ∀ p n, FileHeap.Foreign (heapEnv l) p n → Readable a.caller.mem p n → Readable o.store p n := by
    intro p n hfor hr
    have hforE : FileHeap.Foreign (a.heap inner).E p n := by
      change FileHeap.Foreign a.E p n; rw [context.env]; exact hfor
    have hrInner : Readable inner.mem p n := ⟨hr.1, Accessible.of_space' hinnerSp hr.2⟩
    have hrRes := FileHeap.foreignReadable hinvE heapPost hforE hrInner
    exact ⟨hrRes.1, Accessible.of_space' houtResSp hrRes.2⟩
  have hwr : ∀ p n, FileHeap.Foreign (heapEnv l) p n → Writable code a.caller.mem p n → Writable code o.store p n := by
    intro p n hfor hw
    have hforE : FileHeap.Foreign (a.heap inner).E p n := by
      change FileHeap.Foreign a.E p n; rw [context.env]; exact hfor
    have hcodeE : (a.heap inner).E.code = code := by change a.E.code = code; rw [context.env]; rfl
    have hwInner : Writable (a.heap inner).E.code inner.mem p n := by
      rw [hcodeE]
      exact ⟨hw.1, Accessible.of_space' hinnerSp hw.2.1, fun c hc => Apart.of_space' hinnerSp (hw.2.2 c hc)⟩
    have hcodeForE : ∀ x ∈ (a.heap inner).E.code, FileHeap.Foreign (a.heap inner).E x.1 1 := by
      change ∀ x ∈ a.E.code, FileHeap.Foreign a.E x.1 1; rw [context.env]; exact hcodeFor
    have hwRes := FileHeap.foreignWritable hinvE heapPost hforE hwInner hcodeForE
    rw [hcodeE] at hwRes
    exact ⟨hwRes.1, Accessible.of_space' houtResSp hwRes.2.1, fun c hc => Apart.of_space' houtResSp (hwRes.2.2 c hc)⟩
  have hbyte : ∀ addr : BitVec 64, addr.toNat < Memory.userLimit → FileHeap.Foreign (heapEnv l) addr 1 →
      OutsideFcloseZones sp0 addr.toNat → memByte o.store addr = memByte a.caller.mem addr := by
    intro addr hlim hfor hout
    obtain ⟨hNotStk, hNotCtx, hNotHead, hNotErr⟩ := hout
    have hforE : FileHeap.Foreign (a.heap inner).E addr 1 := by
      change FileHeap.Foreign a.E addr 1; rw [context.env]; exact hfor
    have hoff : OffHeap (a.heap inner).H H_post addr.toNat := by
      simpa using FileHeap.offHeap hinvE heapPost hforE 0 (by decide)
    have hOutOwn : OutsideAll (ownWrites (a.heap inner) freeScratch) addr.toNat := by
      intro w hw
      simp only [ownWrites, Mallocng.scratch, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact hNotCtx
      · change ¬ ((errnoAddr a.tp).toNat ≤ addr.toNat ∧ addr.toNat < (errnoAddr a.tp).toNat + 4)
        rw [context.tp]; exact hNotErr
      · change ¬ ((scratchBase (a.heap inner) freeScratch).toNat ≤ addr.toNat ∧
            addr.toNat < (scratchBase (a.heap inner) freeScratch).toNat + freeScratch)
        have hsb : (scratchBase (a.heap inner) freeScratch).toNat = sp0.toNat - 2304 := by
          unfold scratchBase freeScratch
          change (inner.rsp - BitVec.ofNat 64 2176).toNat = _
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hspInner]; change 2176 ≤ _; omega)), hspInner]
          change sp0.toNat - 128 - 2176 = _; omega
        rw [hsb]; change ¬ (sp0.toNat - 2304 ≤ addr.toNat ∧ addr.toNat < sp0.toNat - 2304 + 2176)
        omega
    -- Step 4: o.store -> result.store -> inner.mem
    have hb4 : memByte o.store addr = memByte inner.mem addr :=
      (memByte_of_space_backing timeEnd.memory.1 timeEnd.memory.2.1 addr).trans
        (heapPost.frame.bytes addr hlim hoff hOutOwn)
    have hinjMid : Llama2c.AllInjective mid.store := hinj0.of_space hmidSp
    have hinjCb : Llama2c.AllInjective cb.mem := hinj0.of_space hfront.space
    have hinjM : Llama2c.AllInjective m := hinj0.of_space (hmCbSp.trans hfront.space)
    -- Helper: range [lo, hi) ⊆ [sp0 - 2304, sp0 - 96) is apart from addr
    have stkApart {k : KernelData} (hk : Llama2c.AllInjective k) {w : Llama2c.Range}
        (hlo : sp0.toNat - 2304 ≤ w.1.toNat) (hhi : w.1.toNat + w.2 ≤ sp0.toNat - 96) :
        Apart k addr 1 w.1 w.2 :=
      hk.apart (by omega) (by omega) (by unfold Llama2c.NumDisjoint; dsimp only; omega)
    -- Step 3: inner.mem -> mid.store (releaseRanges)
    have hb3 : memByte inner.mem addr = memByte mid.store addr := by
      apply hrel.bytes addr hlim
      intro w hw
      simp only [Fclose.releaseRanges, Fclose.hooks, context.previous, context.next, context.head, context.file,
        Fclose.neighborRange, eq_self, ↓reduceIte, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, or_assoc] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact stkApart hinjMid (by rw [hchild]; omega) (by rw [hchild]; omega)
      · have hsub16 : (Fclose.childSlot a.caller - 16).toNat = sp0.toNat - 144 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hchild]; change 16 ≤ _; omega)), hchild]
          change sp0.toNat - 128 - 16 = _; omega
        exact stkApart hinjMid (by rw [hsub16]; omega) (by rw [hsub16]; omega)
      · exact hinjMid.apart (by omega) (by decide)
          (by unfold Llama2c.NumDisjoint; change addr.toNat + 1 ≤ 0x4177c0 ∨ 0x4177c0 + 8 ≤ addr.toNat; omega)
      · exact stkApart hinjMid (by rw [hchild]; omega) (by rw [hchild]; omega)
    -- Step 2: mid.store -> cb.mem (Close.timerSpec.post)
    have hcb16 : (cb.rsp - 16).toNat = sp0.toNat - 144 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hspCb]; change 16 ≤ _; omega)), hspCb]
      change sp0.toNat - 128 - 16 = _; omega
    have hb2 : memByte mid.store addr = memByte cb.mem addr := by
      have h1 : memByte mid.store addr = memByte nominal.store addr :=
        memByte_of_space_backing afterT.memory.1 afterT.memory.2.1 addr
      have h2 : memByte nominal.store addr = memByte m addr := by
        rw [midStore]
        apply (Llama2c.KeptBytes.store m (cb.rsp - 16) (0x40ef27 : Ptr)).bytes addr hlim
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact stkApart hinjM (by rw [hcb16]; omega) (by rw [hcb16]; omega)
      have h3 : memByte m addr = memByte (Close.saved cb) addr :=
        memByte_of_space_backing hmSp hmBk addr
      have h4 : memByte (Close.saved cb) addr = memByte cb.mem addr := by
        apply hspill.bytes addr hlim
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact stkApart hinjCb (by rw [hcb16]; omega) (by rw [hcb16]; omega)
      exact h1.trans (h2.trans (h3.trans h4))
    -- Step 1: cb.mem -> a.caller.mem (flushRanges)
    have hfpDisj : Llama2c.NumDisjoint (addr, 1) (fp, Musl.Stdio.fileBytes) :=
      StdioLayout.fileApart inv0 hown hfor
    have hslotBounds {c : Call} {n : Nat} (hc : c.rsp.toNat = sp0.toNat - n) (hn : 96 ≤ n ∧ n ≤ 128)
        (i : Fin 5) (hi : 1 ≤ i.val ∧ i.val ≤ 4) :
        sp0.toNat - 2304 ≤ (StackWords.slot c i).toNat ∧ (StackWords.slot c i).toNat + 8 ≤ sp0.toNat - 96 := by
      have hs : (StackWords.slot c i).toNat = c.rsp.toNat - 8 * i.val := by
        unfold StackWords.slot
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hs, hc]; omega
    have hb1 : memByte cb.mem addr = memByte a.caller.mem addr := by
      apply hfront.bytes addr hlim
      intro w hw
      have hclrApart (off len : Nat) (hfit : off + len ≤ Musl.Stdio.fileBytes) (hpos : 0 < len) :
          Apart a.caller.mem addr 1 (fp + BitVec.ofNat 64 off) len := by
        have hoffToNat : (fp + BitVec.ofNat 64 off).toNat = fp.toNat + off :=
          toNat_add_ofNat hfpLim (by omega)
        apply hinj0.apart (by omega) (by rw [hoffToNat]; omega)
        unfold Llama2c.NumDisjoint at hfpDisj ⊢; dsimp only at hfpDisj ⊢
        rw [hoffToNat]; omega
      simp only [Fclose.flushRanges, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc] at hw
      rcases hw with hwA | rfl | hwF | rfl | rfl | rfl | rfl
      · simp only [StackWords.ranges, Fflush.spills, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hwA
        rcases hwA with rfl | rfl | rfl
        · have b := hslotBounds hspA ⟨by omega, by omega⟩ 1 ⟨by decide, by decide⟩
          exact stkApart hinj0 b.1 b.2
        · have b := hslotBounds hspA ⟨by omega, by omega⟩ 2 ⟨by decide, by decide⟩
          exact stkApart hinj0 b.1 b.2
        · have b := hslotBounds hspA ⟨by omega, by omega⟩ 3 ⟨by decide, by decide⟩
          exact stkApart hinj0 b.1 b.2
      · exact stkApart hinj0 (by rw [hchild]; omega) (by rw [hchild]; omega)
      · simp only [StackWords.ranges, Fflush.spills, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hwF
        rcases hwF with rfl | rfl | rfl
        · have b := hslotBounds hspF ⟨by omega, by omega⟩ 1 ⟨by decide, by decide⟩
          exact stkApart hinj0 b.1 b.2
        · have b := hslotBounds hspF ⟨by omega, by omega⟩ 2 ⟨by decide, by decide⟩
          exact stkApart hinj0 b.1 b.2
        · have b := hslotBounds hspF ⟨by omega, by omega⟩ 3 ⟨by decide, by decide⟩
          exact stkApart hinj0 b.1 b.2
      · have hfpF : Fflush.fp f = fp := flush.file.trans context.file
        dsimp only; rw [hfpF]; exact hclrApart 56 8 (by decide) (by decide)
      · have hfpF : Fflush.fp f = fp := flush.file.trans context.file
        dsimp only; rw [hfpF]; exact hclrApart 32 16 (by decide) (by decide)
      · have hfpF : Fflush.fp f = fp := flush.file.trans context.file
        dsimp only; rw [hfpF]; exact hclrApart 8 16 (by decide) (by decide)
      · exact stkApart hinj0 (by rw [hchild]; omega) (by rw [hchild]; omega)
    exact hb4.trans (hb3.trans (hb2.trans hb1))
  refine ⟨hinjO, ?_, hmap, hrd, hwr, hbyte⟩
  rw [houtResSp, heapPost.mappingAt_pageZero hinvE.1 (by decide)]
  exact congrArg (fun sp : AddressSpace => sp.mappingAt? 0) hinnerSp

/-! ## Helper: `memLoad` preservation from byte preservation -/

private theorem memLoad_of_bytes {m m' : KernelData} {addr : BitVec 64} {bits : Nat}
    (_hlim : addr.toNat + bits / 8 ≤ Memory.userLimit)
    (hbytes : ∀ i < bits / 8, memByte m' (addr + BitVec.ofNat 64 i) = memByte m (addr + BitVec.ofNat 64 i)) :
    memLoad m' addr bits = memLoad m addr bits :=
  memLoad_congr (fun i hi => hbytes i hi)

/-- The fclose interior may visit free. Every source through its final RET
    still excludes both allocating entries, so the FILE charge is preserved. -/
private theorem fcloseAllocations {l ds start outer p z d issued}
    (w : Walked fcloseClosure l ds start outer)
    (inside : AllocatorInterior l instrs ds start outer p z)
    (paid : CheckpointAllocations l ds issued) (closed : OrdinaryTravel.OutsideHeap l ds) :
    CheckpointAllocations l (p ++ [d]) issued := by
  obtain ⟨tail, eqn⟩ := (Walked.prefix_of_interior inside).trans (List.prefix_append p [d])
  rw [← eqn]
  apply checkpointAfterFree paid closed
  intro a lower upper shorter pc atPc
  rw [eqn] at upper shorter
  have before : a <+: p := List.prefix_of_prefix_length_le upper (List.prefix_append p [d])
    (by simpa only [List.length_append, List.length_singleton, Nat.lt_succ_iff] using shorter)
  obtain ⟨y, path⟩ := checkpointInteriorPrefix inside lower before
  have rip : (atPrefix l a).RIP = pc := atPc.rip
  rw [← rip]
  cases w.location path with
  | user run _ =>
    have bounds := (w.interiorPC path).2 run
    exact ⟨bounds.1, bounds.2.1⟩
  | pending _ _ _ kernelPc =>
    have rpc := (congrArg (fun s : KernelState => s.RIP) path.physical.2).trans kernelPc
    rw [rpc]
    decide

/-! ## `afterFclose` -/

set_option maxHeartbeats 800000 in
/-- The reader chain supplies the entry frame and call witnesses. -/
theorem afterFclose {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFcloseType l := by
  intro ds0 H0 fp H a v ds ds' x y t outer o rs frame pre context regs entry post ret ex atY outside store physical kernel
  have ⟨⟨argsEq, preEq⟩, _, readyA⟩ := pre
  let sp0 := readerSp l ds0
  -- 1. Stack bounds from the `.checkpoint` cut
  obtain ⟨bot, hbotLe, hge31720, hspTopLe, hstkTopLim, hstkFor⟩ :=
    checkpointStackRange frame.cut0 frame.statics.top
  have hbotLe0 : bot ≤ sp0.toNat - 31720 := hbotLe
  have hspTopLe0 : sp0.toNat + 1048 ≤ readerStackTop l := hspTopLe
  have hfloor : 0x419000 + 2304 ≤ sp0.toNat := frame.statics.floor
  have htopSp : sp0.toNat ≤ AddressSpace.userAddressLimit := frame.statics.top
  have hlimUser : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  -- 2. Heap and budget receipts via `fcloseWalkOutcome` + `fcloseWalkReceipts`
  have hspV : Llama2c.word v 4 = reg x.machine .rsp := by
    have hent := entry.enter
    rw [Thread.enterFn_of_func Fclose.lookup] at hent
    cases hent
    have rel := running_relation entry.agrees entry.running
    exact congrArg (Value.get 64) (rel.boundary.at_knows 4 4
      (by change (4, 4) ∈ entryMap (Fn.fclose.live 0); decide +kernel)).2
  have hspSub : (reg x.machine .rsp).toNat = sp0.toNat - 96 := by
    rw [← hspV, regs.rsp]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ sp0.toNat; omega))]; rfl
  have hfloorClosure : 0x401000 + fcloseClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    have hmd : fcloseClosure.names.maxDepth = 248 := rfl
    omega
  have hfloorFree : 0x401100 + 32 ≤ (reg x.machine .rsp).toNat := by omega
  have htopFree : (reg x.machine .rsp).toNat ≤ AddressSpace.userAddressLimit := by omega
  obtain ⟨_, _, hstaged, _, _⟩ := entry.kernel.staged
  have w : Walked fcloseClosure l ds x outer :=
    fcloseWalked_sub pre entry.kernel.quiet.current entry.kernel.noKvm entry.enter
      entry.agrees entry.running entry.only hfloorClosure entry.kernel.socketAbsent hstaged.zombies
  obtain ⟨pd, z, u, i, rsRet, inside, _, runZ, retZ, goZ, hds'⟩ := ret
  obtain ⟨H', walk⟩ := fcloseWalkOutcome w readyA frame.outside
    (by rw [← argsEq, ← preEq]; exact entry.enter) entry.agrees entry.running preEq.symm hfloorFree htopFree
    inside runZ retZ goZ
  obtain ⟨_, _, _, heapAtH, budgetH, _, _, desc3, stdio5, hstdinConsumed, hstdoutDrained, heof, hgotFdopen, hftX⟩ :=
    frame.files
  have hchildToNat : (Fclose.childSlot a.caller).toNat = sp0.toNat - 128 := by
    change (a.caller.rsp - BitVec.ofNat 64 (8 * 4)).toNat = _
    have hspA : a.caller.rsp.toNat = sp0.toNat - 96 := by
      rw [context.rsp, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ sp0.toNat; omega))]; rfl
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hspA]; change 32 ≤ _; omega)), hspA]
    change sp0.toNat - 96 - 32 = _; omega
  have ⟨heapAtH', budgetH'⟩ := fcloseWalkReceipts walk (by rw [context.heap]; exact heapAtH)
    (by rw [context.heap]; exact budgetH) context.env
    (by rw [hchildToNat]; omega)
    (by rw [hchildToNat]; omega)
    (hstkFor (Fclose.childSlot a.caller) 8 (by rw [hchildToNat]; omega) (by rw [hchildToNat]; omega))
    (by rw [← hds']; exact store.trans (congrArg (fun s : KernelState => s.external) atY.symm))
  rw [← hds'] at heapAtH'
  -- 3. Unified memory & pipe preservation from `x.machine.external` to `y.machine.external`
  have hinv0 : HeapInv (heapEnv l) a.caller.mem a.H := by
    rw [← preEq, context.heap, ← frame.at_]; exact heapAtH.inv
  have hfpRep : FileRep x.machine.external fp .checkpoint :=
    (stdio5.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.2.1
  have win0 := frame.statics.mainWindow
  have hcodeFor : ∀ c ∈ (heapEnv l).code, FileHeap.Foreign (heapEnv l) c.1 1 :=
    frame.cut0.extra.locals.layout.instructions
  obtain ⟨hinjO, hzeroO, hmapO, hrdO, hwrO, hbyteO⟩ :=
    foreign_mem_preserved post context hinv0 (by rw [← context.file]; exact readyA.owned) hfpRep.readable.1
      (by rw [← preEq]; exact win0.injective) hfloor htopSp hcodeFor
  have hinjY : Llama2c.AllInjective y.machine.external := by rw [← store]; exact hinjO
  have hmapY (p : BitVec 64) (n : Nat) (hfor : FileHeap.Foreign (heapEnv l) p n) (i : Nat) (hi : i < n) :
      (Memory.space y.machine.external).mappingAt? (p.toNat + i) =
      (Memory.space x.machine.external).mappingAt? (p.toNat + i) := by
    rw [← store, preEq]; exact hmapO p n hfor i hi
  have hrdY (p : BitVec 64) (n : Nat) (hfor : FileHeap.Foreign (heapEnv l) p n)
      (hr : Readable x.machine.external p n) : Readable y.machine.external p n := by
    rw [← store]; exact hrdO p n hfor (by rw [← preEq]; exact hr)
  have hwrY (p : BitVec 64) (n : Nat) (hfor : FileHeap.Foreign (heapEnv l) p n)
      (hw : Writable code x.machine.external p n) : Writable code y.machine.external p n := by
    rw [← store]; exact hwrO p n hfor (by rw [← preEq]; exact hw)
  have hbyteY (addr : BitVec 64) (hlim : addr.toNat < Memory.userLimit)
      (hfor : FileHeap.Foreign (heapEnv l) addr 1) (hout : OutsideFcloseZones sp0 addr.toNat) :
      memByte y.machine.external addr = memByte x.machine.external addr := by
    rw [← store, preEq]; exact hbyteO addr hlim hfor hout
  have hdataFor (p : BitVec 64) (n : Nat) (hlo : 0x416fa0 ≤ p.toNat) (hhi : p.toNat + n ≤ 0x416fa0 + 0x1220) :
      FileHeap.Foreign (heapEnv l) p n :=
    ⟨(0x416fa0, 0x1220), frame.cut0.extra.locals.layout.dataSeg, hlo, hhi⟩
  have hdataLoad (p : BitVec 64) (bits : Nat)
      (hlo : 0x416fa0 ≤ p.toNat) (hhi : p.toNat + bits / 8 ≤ 0x416fa0 + 0x1220)
      (hctx : p.toNat + bits / 8 ≤ 0x417400 ∨ 0x417400 + 0x3a0 ≤ p.toNat)
      (hhead : p.toNat + bits / 8 ≤ 0x4177c0 ∨ 0x4177c0 + 8 ≤ p.toNat)
      (herr : p.toNat + bits / 8 ≤ 0x4180ac ∨ 0x4180ac + 4 ≤ p.toNat) :
      memLoad y.machine.external p bits = memLoad x.machine.external p bits := by
    have hlim : p.toNat + bits / 8 ≤ Memory.userLimit := Nat.le_trans hhi (by decide)
    apply memLoad_of_bytes hlim
    intro i hi
    have hadd : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := toNat_add_ofNat hlim hi
    apply hbyteY (p + BitVec.ofNat 64 i) (by rw [hadd]; unfold Memory.userLimit at *; omega)
      (hdataFor _ 1 (by rw [hadd]; omega) (by rw [hadd]; omega))
    rw [hadd]
    exact ⟨by omega, by omega, by omega, by omega⟩
  have ⟨hpipeSrc, hpipeSink⟩ := fcloseOutcome_pipes post preEq.symm context.kind entry.kernel.noKvm desc3 frame.physical.2
  have hpipeBytesSrc : pipeBytes y.machine l.ports.source = pipeBytes x.machine l.ports.source := by
    unfold pipeBytes; rw [← store, hpipeSrc]
  have hpipeBytesSink : pipeBytes y.machine l.ports.sink = pipeBytes x.machine l.ports.sink := by
    unfold pipeBytes; rw [← store, hpipeSink]
  -- 4. Static FILEs preserved via `FileRep.words`
  have hstaticRep {p : Ptr} {kind : Musl.Stdio.FileKind} (rep : FileRep x.machine.external p kind)
      (hpLo : 0x416fa0 ≤ p.toNat) (hpHi : p.toNat + Musl.Stdio.fileBytes ≤ 0x417400)
      (hbLo : 0x416fa0 ≤ (kind.buffer p).toNat) (hbHi : (kind.buffer p).toNat + kind.capacity ≤ 0x416fa0 + 0x1220) :
      FileRep y.machine.external p kind := by
    apply rep.words
      (hrdY p Musl.Stdio.fileBytes (hdataFor p Musl.Stdio.fileBytes hpLo (by omega)) rep.readable)
      (hwrY p Musl.Stdio.fileBytes (hdataFor p Musl.Stdio.fileBytes hpLo (by omega)) rep.writable)
      (hrdY (kind.buffer p) kind.capacity (hdataFor _ _ hbLo hbHi) rep.bufRead)
      (hwrY (kind.buffer p) kind.capacity (hdataFor _ _ hbLo hbHi) rep.bufWrite)
    intro off bits hmem
    have hfit := repWordsFit (off, bits) hmem
    have hadd : (p + BitVec.ofNat 64 off).toNat = p.toNat + off :=
      toNat_add_ofNat (Nat.le_trans hpHi (by decide)) (by omega)
    exact hdataLoad (p + BitVec.ofNat 64 off) bits (by rw [hadd]; omega) (by rw [hadd]; omega)
      (.inl (by rw [hadd]; omega)) (.inl (by rw [hadd]; omega)) (.inl (by rw [hadd]; omega))
  have hstaticIn : FileRep y.machine.external stdin .stdin :=
    hstaticRep stdio5.staticIn (by decide) (by decide) (by decide) (by decide)
  have hstaticOut : FileRep y.machine.external stdout .stdout :=
    hstaticRep stdio5.staticOut (by decide) (by decide) (by decide) (by decide)
  have hstaticErr : FileRep y.machine.external stderr .stderr :=
    hstaticRep stdio5.staticErr (by decide) (by decide) (by decide) (by decide)
  -- 5. `RodataAtLaunch` preserved
  have hrodataY : RodataAtLaunch y.machine.external := by
    refine ⟨fun a n lo hi => ?_, fun a lo hi => ?_, hinjY⟩
    · have hfor : FileHeap.Foreign (heapEnv l) a n :=
        ⟨(0x413000, 0x2de8), frame.cut0.extra.locals.layout.rodata, lo, hi⟩
      exact hrdY a n hfor (frame.statics.rodata.access a n lo hi)
    · have hfor : FileHeap.Foreign (heapEnv l) a 1 :=
        ⟨(0x413000, 0x2de8), frame.cut0.extra.locals.layout.rodata, lo,
          by change a.toNat + 1 ≤ 0x413000 + 0x2de8; omega⟩
      have hb := hbyteY a (Nat.lt_of_lt_of_le hi (by decide)) hfor
        ⟨by omega, by omega, by omega, by omega⟩
      exact hb.trans (frame.statics.rodata.byte a lo hi)
  -- 6. `NoOutputYet` and `ReaderStatics` preserved
  have hnoOutputY : NoOutputYet l y.machine := by
    refine ⟨hpipeBytesSink.trans frame.statics.noOutput.sink, ?_, ?_⟩
    · change (memLoad y.machine.external (stdout + 40) 64).toNat -
          (memLoad y.machine.external (stdout + 56) 64).toNat = 0
      rw [hdataLoad (stdout + 40) 64 (by decide) (by decide) (by decide) (by decide) (by decide),
          hdataLoad (stdout + 56) 64 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact frame.statics.noOutput.stdout
    · change (memLoad y.machine.external (stderr + 40) 64).toNat -
          (memLoad y.machine.external (stderr + 56) 64).toNat = 0
      rw [hdataLoad (stderr + 40) 64 (by decide) (by decide) (by decide) (by decide) (by decide),
          hdataLoad (stderr + 56) 64 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact frame.statics.noOutput.stderr
  have foreign := frame.cut0.extra.locals.layout.stackForeign
  have writable := win0.foreignAt foreign (k := 32712) (n := 32712) (by decide) (by decide)
  have hstaticsY : ReaderStatics l ds0 y.machine := by
    refine {
      stderrPtr := ⟨hrdY 0x416fc0 8 (hdataFor _ _ (by decide) (by decide)) frame.statics.stderrPtr.1,
        (hdataLoad 0x416fc0 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          frame.statics.stderrPtr.2⟩
      errnoWrite := hwrY 0x4180ac 4 (hdataFor _ _ (by decide) (by decide)) frame.statics.errnoWrite
      tls := ⟨hrdY 0x418078 8 (hdataFor _ _ (by decide) (by decide)) frame.statics.tls.1,
        (hdataLoad 0x418078 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          frame.statics.tls.2⟩
      noOutput := hnoOutputY
      rodata := hrodataY
      zero := by rw [← store, hzeroO, ← preEq]; exact frame.statics.zero
      mainWindow := ⟨win0.low, win0.high, hrdY _ _ foreign win0.read,
        hwrY _ _ writable win0.write, hinjY⟩
      floor := frame.statics.floor
      align := frame.statics.align
      top := frame.statics.top
    }
  -- 7. `ReaderKept` preserved
  have hkeptY : ReaderKept l ds0 y.machine.external := by
    intro addr hprot hmapped
    have ⟨hmapX, hbyteX⟩ := frame.kept addr hprot hmapped
    have hlo48 : (sp0 - 48).toNat = sp0.toNat - 48 :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ sp0.toNat; omega))
    have hforAddr : FileHeap.Foreign (heapEnv l) addr 1 :=
      hstkFor addr 1 (by have := hprot.1; rw [hlo48] at this; omega) (by have := hprot.2.1; omega)
    have hmapAddr : (Memory.space y.machine.external).mappingAt? addr.toNat =
        (Memory.space x.machine.external).mappingAt? addr.toNat := by
      simpa using hmapY addr 1 hforAddr 0 (by decide)
    have hbyteAddr : memByte y.machine.external addr = memByte x.machine.external addr :=
      hbyteY addr (Nat.lt_of_lt_of_le hprot.2.1 (Nat.le_trans hstkTopLim hlimUser)) hforAddr
        ⟨by have := hprot.1; rw [hlo48] at this; omega,
         by have := hprot.1; rw [hlo48] at this; omega,
         by have := hprot.1; rw [hlo48] at this; omega,
         by have := hprot.1; rw [hlo48] at this; omega⟩
    exact ⟨hmapAddr.trans hmapX, hbyteAddr.trans hbyteX⟩
  -- 8. `Concrete.StdioInv`, `ExitFileTable []`, and `fd ≥ 3 = none` for `.closed`
  have hnoFilesY : memLoad y.machine.external 0x4177c0 64 = 0 := by
    rw [← store]
    exact Fclose.Timer.Outcome.noFiles post (context.head.trans context.file.symm) context.next
  have hrefsY : ∀ pair ∈ ([(0x416fc8, stdin), (0x417108, stdin), (0x416fd0, stdout),
      (0x417208, stdout), (0x416fc0, stderr), (0x417008, stderr)] : List (Ptr × Ptr)),
      Readable y.machine.external pair.1 8 ∧ memLoad y.machine.external pair.1 64 = pair.2 := by
    intro pair hp
    have old := stdio5.references pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      exact ⟨hrdY _ 8 (hdataFor _ _ (by decide) (by decide)) old.1,
        (hdataLoad _ 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans old.2⟩
  have hthreadsY : Readable y.machine.external 0x417361 1 ∧ memLoad y.machine.external 0x417361 8 = 0 :=
    ⟨hrdY _ 1 (hdataFor _ _ (by decide) (by decide)) stdio5.noThreads.1,
     (hdataLoad _ 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans stdio5.noThreads.2⟩
  have hlocksY : Readable y.machine.external 0x417363 1 ∧ memLoad y.machine.external 0x417363 8 = 0 :=
    ⟨hrdY _ 1 (hdataFor _ _ (by decide) (by decide)) stdio5.needLocks.1,
     (hdataLoad _ 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans stdio5.needLocks.2⟩
  have hlistLockY : Readable y.machine.external 0x4177b8 4 ∧ memLoad y.machine.external 0x4177b8 32 = 0 :=
    ⟨hrdY _ 4 (hdataFor _ _ (by decide) (by decide)) stdio5.listLock.1,
     (hdataLoad _ 32 (by decide) (by decide) (by decide) (by decide) (by decide)).trans stdio5.listLock.2⟩
  have hlistHeadY : Readable y.machine.external 0x4177c0 8 ∧ Writable code y.machine.external 0x4177c0 8 :=
    ⟨hrdY _ 8 (hdataFor _ _ (by decide) (by decide)) stdio5.listHead.1,
     hwrY _ 8 (hdataFor _ _ (by decide) (by decide)) stdio5.listHead.2⟩
  have hstdinConsumedY : ExitFile.consumed y.machine.external Musl.Stdio.stdin := by
    unfold ExitFile.consumed field
    rw [hdataLoad (Musl.Stdio.stdin + BitVec.ofNat 64 8) 64 (by decide) (by decide) (by decide) (by decide) (by decide),
        hdataLoad (Musl.Stdio.stdin + BitVec.ofNat 64 16) 64 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hstdinConsumed
  have hstdoutDrainedY : ExitFile.drained y.machine.external stdout := by
    unfold ExitFile.drained field
    rw [hdataLoad (stdout + BitVec.ofNat 64 40) 64 (by decide) (by decide) (by decide) (by decide) (by decide),
        hdataLoad (stdout + BitVec.ofNat 64 56) 64 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hstdoutDrained
  have hinputY : ∃ consumed ≤ (Llama2c.stdin l.sys l.user).length,
      pipeBytes y.machine l.ports.source = (Llama2c.stdin l.sys l.user).drop consumed := by
    obtain ⟨n, buffered, hbuf, hconcat⟩ := stdio5.input
    have hlen0 : buffered.length = 0 := by
      have hext := hbuf.extent
      rw [hstdinConsumed] at hext; omega
    have hnil : buffered = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    simp only [List.nil_append] at hconcat
    refine ⟨min n (Llama2c.stdin l.sys l.user).length, Nat.min_le_right _ _, ?_⟩
    rw [hpipeBytesSrc, hconcat]
    by_cases hle : n ≤ (Llama2c.stdin l.sys l.user).length
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hle),
          List.drop_eq_nil_of_le (Nat.le_of_not_ge hle), List.drop_eq_nil_of_le (Nat.le_refl _)]
  have heofY : (field y.machine.external Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 →
      pipeBytes y.machine l.ports.source = [] ∧
      field y.machine.external Musl.Stdio.stdin 8 64 = field y.machine.external Musl.Stdio.stdin 16 64 := by
    intro hf
    have hf0 : field y.machine.external Musl.Stdio.stdin 0 32 = field x.machine.external Musl.Stdio.stdin 0 32 :=
      hdataLoad (Musl.Stdio.stdin + BitVec.ofNat 64 0) 32 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hf0] at hf
    exact ⟨hpipeBytesSrc.trans (heof hf), hstdinConsumedY⟩
  have hbudgetY : CutCharge l y.machine := by
    unfold CutCharge
    rw [hnoOutputY.sink, hnoOutputY.stdout, hnoOutputY.stderr]
    decide
  have hgotFdopenY : memLoad y.machine.external 0x416fd8 64 = 0x40ef2c :=
    (hdataLoad 0x416fd8 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgotFdopen
  have hstdioConcrete : Concrete.StdioInv l y.machine H' := {
    staticIn := hstaticIn
    staticOut := hstaticOut
    staticErr := hstaticErr
    references := hrefsY
    threads := hthreadsY
    locks := hlocksY
    listLock := hlistLockY
    listHead := hlistHeadY
    files := ⟨[], hnoFilesY, .nil, .nil, by decide, by simp, by simp, by simp⟩
    input := hinputY
    eof := heofY
    endpoints := physical.2
    budget := hbudgetY
    noFiles := hnoFilesY
    rodata := hrodataY
    gotFdopen := hgotFdopenY
  }
  have hstdioY : PipeStdioInv l (FileHeap.owns H') [] y.machine := by
    obtain ⟨consumed, _, hdrop⟩ := hinputY
    refine {
      staticIn := hstaticIn
      staticOut := hstaticOut
      staticErr := hstaticErr
      references := hrefsY
      pipes := physical.2
      stderrLbf := hstaticErr.stderrLbf rfl
      noThreads := hthreadsY
      needLocks := hlocksY
      listLock := hlistLockY
      listHead := hlistHeadY
      links := hnoFilesY
      distinct := .nil
      kinds := .nil
      two := by decide
      heapFiles := by simp
      slotsApart := by simp
      staticApart := by simp
      input := ⟨consumed, [], ⟨by simp [hstdinConsumedY], by simp, by simp⟩, by simpa using hdrop⟩
      budget := hbudgetY
    }
  have hexitTableY : Llama2c.Main.Exit.ExitFileTable [] y.machine.external :=
    Llama2c.Main.Exit.ExitFileTable.ofStdio hstdioY (.inl rfl) hstdinConsumedY hstdoutDrainedY (by simp) hinjY
  have hftY : ∃ t, y.machine.external.currentFileTable? = some t ∧ ∀ fd, 3 ≤ fd → t.descriptors.get? fd = none := by
    obtain ⟨t0, ht0, hge4⟩ := hftX
    have ht := FileReader.timerTable post
    rw [store, ← preEq, ht0, context.kind] at ht
    change y.machine.external.currentFileTable? = some (t0.erase 3) at ht
    refine ⟨t0.erase 3, ht, fun fd hge3 => ?_⟩
    change (t0.descriptors.erase 3).get? fd = none
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
    split
    · rfl
    · rename_i hne
      have h3 : (3 : Nat) ≠ fd := by
        intro heq; apply hne
        simp [heq]
      have hge4' : (4 : Nat) ≤ fd := by change (3 : Nat) ≤ fd at hge3; omega
      simpa [Std.TreeMap.get?_eq_getElem?] using hge4 fd hge4'
  have hpre : ds0 <+: ds' :=
    frame.prefix_.trans (hds' ▸ (List.prefix_append ds pd).trans (List.prefix_append _ _))
  exact {
    ex0 := frame.ex0
    cut0 := frame.cut0
    here0 := frame.here0
    prefix_ := hpre
    ex := ex
    at_ := atY
    outside := outside
    kept := hkeptY
    files := ⟨H', heapAtH', ⟨budgetH', by
      obtain ⟨_, _, _, _, _, _, _, _, _, freePost, _⟩ := walk
      exact freePost.free_initDone (Llama2c.Calls.initOfAlloc hinv0 readyA.owned)⟩, hstdioConcrete, hexitTableY, hftY⟩
    statics := hstaticsY
    kernel := kernel
    physical := physical
    allocations := by
      obtain ⟨issued, paid⟩ := frame.allocations
      rw [hds']
      exact ⟨issued, fcloseAllocations w inside paid frame.outside⟩
  }

end ProvableZdr.Llama2c.Parts.Checkpoint
