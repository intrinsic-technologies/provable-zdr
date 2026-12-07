import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadCurrent
import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeaderRead
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontInodes
import ProvableZdr.Llama2c.BuildTokenizer.BuildHeaderRead
import ProvableZdr.Llama2c.BuildTokenizer.FileStreamsFrame
import ProvableZdr.Llama2c.ReadCheckpoint.RegularFileRoom
import ProvableZdr.Llama2c.ReadCheckpoint.CallbackLayout
import ProvableZdr.Llama2c.ReadCheckpoint.CallbackAccess
import ProvableZdr.Llama2c.ReadCheckpoint.RefillDestination
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderSource
import ProvableZdr.Llama2c.ReadCheckpoint.FileOffset
import ProvableZdr.Llama2c.Calls.HeapWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Saved
import ProvableZdr.Llama2c.Main.Cleanup.ClosePipes

/-! Complete proofs of header `fread` readiness (`headerReadReady`) and
    postcondition (`headerReadPost`) on `FreadCurrent.regularSpec`, with zero
    `SingleSpaceId` / global `CodeApart` dependency and full timer-expiry
    support. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng Musl.Stdio Img Llama2c.Calls
open Llama2c.ReadCheckpoint (FileImage FileOffset UnmappedFile RegularFileRoom StdioLayout callbackPositions
  callbackFS callbackPreparedTls regularBuf readDestination)
open Basic.Frame (Survives Mapped freadWrites)

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

/-! ## Launch-level tokenizer file facts (RegularTmpfs, FileImage, UnmappedFile) -/

def RegularTmpfs (fs : FileSystem) (id : FileId) : Prop :=
  ∃ fmeta, fs.metadata.get? id = some fmeta ∧ fmeta.kind = .regular ∧ fmeta.fileSystemType = some .tmpfs

theorem tokenizerLaunchFacts (l : Launch) :
    RegularTmpfs l.initial.external.fileSystem l.ports.tokenizer ∧
    (∃ pages, FileImage l.initial.external l.ports.tokenizer pages Spec.Llama2c.tokBytes.toList) ∧
    l.ports.model ≠ l.ports.tokenizer := by
  obtain ⟨metaT, pagesT, hMetaT, hRegT, hTmpT, _, _, _, _, _, _, _, _, _, _, hContT, _, hReadT⟩ :=
    l.ok.files.regular l.ports.tokenizer Spec.Llama2c.tokBytes.toList (.inr ⟨rfl, rfl⟩)
  have hImg : FileImage l.initial.external l.ports.tokenizer pagesT Spec.Llama2c.tokBytes.toList := by
    refine ⟨hContT, ?_⟩
    rw [file_read_whole] at hReadT
    have e := Option.some.inj hReadT
    intro i hi
    have out := congrArg (fun xs : List UInt8 => xs[i]?) e
    simpa only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
      List.getElem?_eq_getElem hi, Option.some.injEq] using out
  exact ⟨⟨metaT, hMetaT, hRegT, hTmpT⟩, ⟨pagesT, hImg⟩, model_ne_tokenizer l⟩

theorem fileOffset_fileOfTmpfs {c : Call} {m : KernelData} {id : FileId} {pos fd : Nat}
    (h : FileOffset m fd id pos) (reg : RegularTmpfs m.fileSystem id)
    (limit : pos + ReadRequest.requested c ≤ maxFileOffset) :
    ∃ f : ReadFileVector.File c m, f.file.descriptor = fd ∧ f.file.file = id ∧ f.file.openFile.offset = pos := by
  obtain ⟨table, entry, sel, number, desc⟩ := h
  obtain ⟨fmeta, found, hReg, hTmp⟩ := reg
  let opened : OpenFile := { OpenLookup.releaseFile id with offset := pos }
  let context : FileContext m table := ⟨⟨fd, entry, opened, number, desc⟩, id, fmeta, rfl, found⟩
  have readable : OpenFile.Readable opened := by
    constructor
    · change (((0x8000 : BitVec 32) &&& OpenFlags.O_PATH) != 0) = false; decide
    · exact .inl (by change Nat.mod 32768 4 = 0; decide)
  exact ⟨⟨table, sel, context, readable, hReg, hTmp, limit⟩, rfl, rfl, rfl⟩

/-! ## Timer-aware, current-space `RefillKernelCurrent` and `FileOffset` transport -/

structure RefillKernelCurrent (m : KernelData) (id : FileId)
    (pages : ReadFileVector.Pages) (bytes : List UInt8) (initial : KernelState) : Prop where
  sys : HeapSys m
  tree : m.fileSystem = initial.external.fileSystem
  image : FileImage m id pages bytes

theorem timersSameMem {a b : KernelData} (h : TimersExpired a b) :
    SameMem a b ∧ (Musl.CallsReady a → Musl.CallsReady b) ∧ b.currentProcess? = a.currentProcess? := by
  refine ⟨⟨h.memory.1, h.memory.2.1, (expiredFileFrame h).1⟩,
    fun r => Musl.CallsReady.expiryKeeps.along h r, ?_⟩
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem RefillKernelCurrent.kept {m k ws id pages bytes initial}
    (h : RefillKernelCurrent m id pages bytes initial)
    (fr : KeptBytes m k ws) (wr : ∀ r ∈ ws, Writable Img.code m r.1 r.2) :
    RefillKernelCurrent k id pages bytes initial := by
  refine ⟨h.sys.of_kept fr, ?_, h.image.kept fr h.sys.files wr⟩
  obtain ⟨_, rfl⟩ := fr.eq; exact h.tree

theorem RefillKernelCurrent.phase {m k t id pages bytes initial}
    (h : RefillKernelCurrent m id pages bytes initial)
    (ph : PhaseChanged m k t) (cur : m.current = some t) :
    RefillKernelCurrent k id pages bytes initial := by
  obtain ⟨mem, ready, proc⟩ := phaseSame ph cur
  exact ⟨mem.heapSys h.sys (ready h.sys.ready) proc, mem.files.trans h.tree,
    h.image.preserve mem.files (fun _ _ _ _ => mem.backing ▸ rfl)⟩

theorem RefillKernelCurrent.timers {m k id pages bytes initial}
    (h : RefillKernelCurrent m id pages bytes initial) (exp : TimersExpired m k) :
    RefillKernelCurrent k id pages bytes initial := by
  obtain ⟨mem, ready, proc⟩ := timersSameMem exp
  exact ⟨mem.heapSys h.sys (ready h.sys.ready) proc, mem.files.trans h.tree,
    h.image.preserve mem.files (fun _ _ _ _ => mem.backing ▸ rfl)⟩

theorem RefillKernelCurrent.offset {m id pages bytes initial}
    (h : RefillKernelCurrent m id pages bytes initial)
    (key : OpenFileId) (opened : OpenFile) {inode} (file : opened.target = .file inode) (pos : Nat) :
    RefillKernelCurrent (m.setOpenFileOffset key opened pos) id pages bytes initial := by
  let k := m.setOpenFileOffset key opened pos
  have mem : SameMem m k := ⟨rfl, rfl, rfl⟩
  have ready : Musl.CallsReady k :=
    ⟨h.sys.ready.quiet, noKvm_setOpenFileOffset h.sys.ready.kvm key opened pos (fun obj => by rw [file]; intro e; cases e),
     h.sys.ready.noHandler⟩
  exact ⟨mem.heapSys h.sys ready rfl, h.tree, h.image.preserve rfl (fun _ _ _ _ => rfl)⟩

theorem RefillKernelCurrent.afterTimerRead {a : ReadFileCurrent.Activation} {o rs id pages bytes initial}
    (h : RefillKernelCurrent a.caller.mem id pages bytes initial)
    (p : ReadFileCurrent.timerSpec.post a o rs) (ready : ReadFileCurrent.TimerReady a)
    (writes : ∀ w ∈ ReadFile.footprint a.caller a.buf, Writable Img.code a.caller.mem w.1 w.2) :
    RefillKernelCurrent o.store id pages bytes initial := by
  obtain ⟨start, nominal, prior, core, finalTimes, eqo⟩ := p
  obtain ⟨_, _, before, _, tid, raw, out, m, v, file, _, _, cur, inc, _, _, _, _, _, _, _, _, data, back, actual⟩ := core
  have pre := ReadRequest.frame a.caller a.buf
  have atPrep := h.kept pre (fun r hr => writes r (List.mem_append_left _ (List.mem_append_left _ hr)))
  have atStart := atPrep.timers prior
  have atSys := atStart.phase inc (inc.current.symm.trans cur)
  have view : Memory.space before.external = Memory.space a.caller.mem :=
    (congrArg (·.getD {}) ((inc.memory (inc.current.symm.trans cur)).1.trans prior.memory.1)).trans pre.space
  have after : RefillKernelCurrent out id pages bytes initial := by
    cases data with
    | error _ => exact atSys
    | copied count mid _ _ _ fr _ _ =>
      have k := atSys.kept fr (fun r hr => by
        have wr := writes r (List.mem_append_left _ (List.mem_append_right _ hr))
        exact ⟨wr.1, Accessible.of_space' view wr.2.1, fun x hx => Apart.of_space' view (wr.2.2 x hx)⟩)
      exact k.offset file.file.entry.openFileId file.file.openFile file.file.targetIsFile _
  have across := ReadFile.Across.of_dataAfter prior inc cur data back
  obtain ⟨_, stores, sub⟩ := actual.writes ready.scratch across
  have atNom := (after.phase back (data.current.trans cur)).kept stores (fun r hr => by
    have wr := writes r (List.mem_append_right _ (sub r hr))
    exact ⟨wr.1, Accessible.of_space' across.space wr.2.1, fun x hx => Apart.of_space' across.space (wr.2.2 x hx)⟩)
  exact atNom.timers finalTimes

theorem fileOffset_timers {fd m k id pos} (h : FileOffset m fd id pos) (exp : TimersExpired m k) :
    FileOffset k fd id pos := by
  obtain ⟨table, entry, sel, slot, desc⟩ := h
  exact ⟨table, entry, (expiredSelection exp).1.trans sel, slot, expiredRegular exp desc rfl⟩

theorem fileOffset_sourceFields {a : ReadFileCurrent.Activation} {fd id pos bytes pages}
    (at_ : FileOffset a.caller.mem fd id pos) (image : FileImage a.caller.mem id pages bytes)
    (number : a.fd.toNat = fd) :
    a.source.file.file.file = id ∧ a.source.file.file.openFile.offset = pos ∧
      a.size = bytes.length ∧ a.pages = pages := by
  obtain ⟨table, entry, selected, slot, description⟩ := at_
  cases Option.some.inj (a.source.file.selected.symm.trans selected)
  have root := a.source.file.file.descriptorPresent
  have num : a.source.file.file.descriptor = fd := a.source.descriptor.trans number
  rw [num] at root
  have same := Option.some.inj (root.symm.trans slot)
  have desc := a.source.file.file.openFilePresent
  rw [same, description] at desc
  have eq := Option.some.inj desc.symm
  have target := a.source.file.file.targetIsFile
  rw [eq] at target
  have inode : a.source.file.file.file = id := (OpenTarget.file.inj target).symm
  have contents := a.source.contents
  rw [inode, image.contents] at contents
  have ⟨len, pagesEq⟩ := FileContents.known.inj (Option.some.inj contents.symm)
  exact ⟨inode, congrArg OpenFile.offset eq, len, pagesEq⟩

theorem fileOffset_afterTimerRead {a : ReadFileCurrent.Activation} {o rs id fd pos}
    (h : FileOffset a.caller.mem fd id pos) (number : a.fd.toNat = fd)
    (p : ReadFileCurrent.timerSpec.post a o rs) (ready : ReadFileCurrent.TimerReady a) :
    ∃ n, n ≤ ReadRequest.requested a.caller ∧ n ≤ a.size - pos ∧
      (Llama2c.word o.values 0).toNat = min n (Llama2c.word a.caller.args 2).toNat ∧ FileOffset o.store fd id (pos + n) := by
  obtain ⟨start, nominal, prior, core, finalTimes, eqo⟩ := p
  have vals : o.values = nominal.values := by rw [eqo]
  rw [vals]
  obtain ⟨table, entry, selected, slot, description⟩ := h
  have num : a.source.file.file.descriptor = fd := a.source.descriptor.trans number
  have root := a.source.file.file.descriptorPresent
  cases Option.some.inj (a.source.file.selected.symm.trans selected)
  rw [num] at root
  have idEntry := Option.some.inj (root.symm.trans slot)
  have initial := a.source.file.file.openFilePresent
  rw [idEntry, description] at initial
  have initial := Option.some.inj initial.symm
  obtain ⟨_, _, before, _, tid, raw, out, m, v, file, _, _, cur, inc, _, _, _, _, _, opened, _, same, data, back, actual⟩ := core
  have cf := ReadRequest.frame a.caller a.buf
  have tab := ((expiredSelection prior).1.trans (ReadFile.KernelFrame.kept cf).table).trans selected
  have sel := (Close.phase_table inc (inc.current.symm.trans cur)).trans tab
  obtain ⟨_, stores, _⟩ := actual.writes ready.scratch (ReadFile.Across.of_dataAfter prior inc cur data back)
  have handoff {n} (offset : FileOffset out fd id (pos + n)) : FileOffset o.store fd id (pos + n) :=
    fileOffset_timers ((offset.phase back (data.current.trans cur)).kept stores) finalTimes
  have desc := opened.trans initial
  have entryEq := same.trans idEntry
  cases data with
  | error e =>
    have neg : ¬ 0 < e.toErrno.result.toInt := by cases e <;> decide
    rw [ReadFile.Returned, ite_eq_right neg] at actual
    refine ⟨0, Nat.zero_le _, Nat.zero_le _, ?_, handoff ?_⟩
    · rw [actual.2.2.2.1, Nat.zero_min]; rfl
    refine ⟨_, entry, sel, slot, ?_⟩
    rw [← entryEq, file.file.openFilePresent, desc, Nat.add_zero]
  | copied n dst limit avail _ frame _ _ =>
    have position := congrArg OpenFile.offset desc
    change file.file.openFile.offset = pos at position
    have delivered : (Llama2c.word nominal.values 0).toNat = min n (Llama2c.word a.caller.args 2).toNat := by
      by_cases zero : n = 0
      · subst n
        rw [ReadFile.Returned, ite_eq_right (by decide : ¬ 0 < (BitVec.ofNat 64 0).toInt)] at actual
        rw [actual.2.2.2.1, Nat.zero_min]; rfl
      · exact ReadFile.positiveCount actual rfl (Nat.pos_of_ne_zero zero) limit a.source.small ready.input.positive
    refine ⟨n, limit, position ▸ avail, delivered, handoff ?_⟩
    obtain ⟨_, rfl⟩ := frame.eq
    refine ⟨_, entry, sel, slot, ?_⟩
    simp [KernelData.setOpenFileOffset, OpenFileTable.insert, entryEq, desc]

/-! ## `RegularRefillCurrent` loop invariant and `FreadCurrent.RegularReady` -/

structure RegularRefillCurrent (c : Call) (above : Nat) (initial : KernelState) (inode : FileId)
    (pages : ReadFileVector.Pages) (bytes : List UInt8) (m : KernelData) : Prop
    extends RefillKernelCurrent m inode pages bytes initial where
  view : Memory.space m = Memory.space c.mem
  file : FileRep m (Fread.fp c) .tokenizer
  fresh : UnmappedFile (Memory.space m) inode
  position : ∃ pos, pos ≤ bytes.length ∧ FileOffset m 4 inode pos
  tls : Tls m (Llama2c.word c.args 53) c.rsp 2208 above
  tpFile : NumDisjoint (Llama2c.word c.args 53, 8) (Fread.fp c, allocationBytes)
  tpErrno : NumDisjoint (Llama2c.word c.args 53, 8) (Musl.errnoSlot m (Llama2c.word c.args 53), 4)
  errnoFile : NumDisjoint (Musl.errnoSlot m (Llama2c.word c.args 53), 4) (Fread.fp c, allocationBytes)
  errnoEntry : Musl.errnoSlot m (Llama2c.word c.args 53) = Musl.errnoSlotOf c.args c.mem
  currentEntry : m.current = c.mem.current

theorem RegularRefillCurrent.move {c above initial inode pages bytes m k}
    (here : RegularRefillCurrent c above initial inode pages bytes m)
    (new : RefillKernelCurrent k inode pages bytes initial)
    (view : Memory.space k = Memory.space m) (file : FileRep k (Fread.fp c) .tokenizer)
    (position : ∃ pos, pos ≤ bytes.length ∧ FileOffset k 4 inode pos)
    (cur : k.current = m.current)
    (errno : Musl.errnoSlot k (Llama2c.word c.args 53) = Musl.errnoSlot m (Llama2c.word c.args 53)) :
    RegularRefillCurrent c above initial inode pages bytes k := by
  have tls := here.tls
  refine ⟨new, view.trans here.view, file, view ▸ here.fresh, position, ?_, here.tpFile,
    errno ▸ here.tpErrno, errno ▸ here.errnoFile, errno.trans here.errnoEntry, cur.trans here.currentEntry⟩
  refine ⟨⟨tls.fsRead.1, Accessible.of_space' view tls.fsRead.2⟩, tls.fsOut, errno ▸ ?_, errno ▸ tls.errnoOut⟩
  exact ⟨tls.errnoWrite.1, Accessible.of_space' view tls.errnoWrite.2.1, fun x hx => Apart.of_space' view (tls.errnoWrite.2.2 x hx)⟩

theorem RegularRefillCurrent.kept {c above initial inode pages bytes m k ws}
    (here : RegularRefillCurrent c above initial inode pages bytes m)
    (fr : KeptBytes m k ws) (file : FileRep k (Fread.fp c) .tokenizer)
    (each : ∀ r ∈ ws, Writable Img.code m r.1 r.2 ∧ Apart m (Llama2c.word c.args 53) 8 r.1 r.2) :
    RegularRefillCurrent c above initial inode pages bytes k := by
  apply here.move (here.toRefillKernelCurrent.kept fr (fun r hr => (each r hr).1)) fr.space file
  · obtain ⟨pos, lim, off⟩ := here.position; exact ⟨pos, lim, off.kept fr⟩
  · obtain ⟨_, rfl⟩ := fr.eq; rfl
  · unfold Musl.errnoSlot; rw [fr.load here.tls.fsRead.1 (fun r hr => (each r hr).2)]

theorem RegularRefillCurrent.modeAccess {c above initial inode pages bytes m}
    (here : RegularRefillCurrent c above initial inode pages bytes m)
    (h : RegularFileRoom c above .tokenizer) (r : Range)
    (member : r ∈ Fread.modeWrites c ++ [(Fread.childSlot c, 8)]) :
    Writable Img.code m r.1 r.2 ∧ Apart m (Llama2c.word c.args 53) 8 r.1 r.2 := by
  have mode := h.modeRoom here.view
  have win := h.window.of_space here.view
  have link : Fread.childSlot c - 8 = c.rsp - 88 := by unfold Fread.childSlot; rw [BitVec.sub_sub]; rfl
  simp only [Fread.modeWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨mode.linkWrite, win.outApart here.tls.fsOut (x := _) ⟨80, by decide, by dsimp; omega, rfl⟩⟩
  · refine ⟨mode.saveWrite, win.outApart here.tls.fsOut (x := _) ⟨88, by decide, by dsimp; omega, link⟩⟩
  · refine ⟨here.file.writable, win.injective.apart here.tls.fsRead.1 here.file.readable.1 ?_⟩
    have gap := here.tpFile
    change (Llama2c.word c.args 53).toNat + 8 ≤ (Fread.fp c).toNat ∨ (Fread.fp c).toNat + 1264 ≤ (Llama2c.word c.args 53).toNat at gap
    change (Llama2c.word c.args 53).toNat + 8 ≤ (Fread.fp c).toNat ∨ (Fread.fp c).toNat + 232 ≤ (Llama2c.word c.args 53).toNat
    omega
  · exact ⟨mode.linkWrite, win.outApart here.tls.fsOut (x := _) ⟨80, by decide, by dsimp; omega, rfl⟩⟩

theorem RegularRefillCurrent.oriented {c above initial inode pages bytes m n o v d}
    (here : RegularRefillCurrent c above initial inode pages bytes m)
    (h : RegularFileRoom c above .tokenizer) (oriented : Fread.ModeResult c m o)
    (child : Fread.DataChild c n v o.store d) :
    RegularRefillCurrent c above initial inode pages bytes d.mem :=
  here.kept (oriented.frame.trans (child.memory ▸ KeptBytes.store o.store (Fread.childSlot c) Fread.dataPC))
    (h.callbackFile here.view here.file oriented child) (here.modeAccess h)

theorem RegularRefillCurrent.buffered {c above initial inode pages bytes m}
    (start : RegularRefillCurrent c above initial inode pages bytes c.mem)
    (h : RegularFileRoom c above .tokenizer) (_whole : Writable Img.code c.mem (Fread.fp c) allocationBytes)
    (en : Fread.Entry c) (copied : Fread.Buffered c m)
    (below : dataBase + dataLen ≤ c.rsp.toNat - 2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.dst c, (Fread.size c).toNat))
    (tpDest : NumDisjoint (Llama2c.word c.args 53, 8) (Fread.dst c, (Fread.size c).toNat))
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.fp c, allocationBytes)) :
    RegularRefillCurrent c above initial inode pages bytes m := by
  have file := copied.anyStream en (h.retained below dataDest statics) start.file
    (.inr (.inr (.inr ⟨_, List.mem_cons_self, rfl⟩)))
  exact start.kept copied.frame file (h.prefixWrites start.tls tpDest start.tpFile)

theorem callbackSourceCurrent {c above d n v m sp} {initial : KernelState} {inode pos bytes pages}
    (h : RegularFileRoom c above .tokenizer) (child : Fread.DataChild c n v m d)
    (view : Memory.space d.mem = Memory.space c.mem)
    (lt : n.toNat < (Fread.size c).toNat) (size : (Fread.size c).toNat ≤ 28)
    (sys : HeapSys d.mem) (cur : d.mem.currentSpace? = some sp)
    (fresh : UnmappedFile sp inode) (offset : FileOffset d.mem 4 inode pos)
    (fs : d.mem.fileSystem = initial.external.fileSystem)
    (reg : RegularTmpfs initial.external.fileSystem inode)
    (src : FileImage d.mem inode pages bytes) (cap : bytes.length + 1051 ≤ maxFileOffset)
    (position : pos ≤ bytes.length) (buffer : (Fread.fp c).toNat + 1264 ≤ AddressSpace.userAddressLimit)
    (dstLimit : (Fread.dst c).toNat + (Fread.size c).toNat ≤ AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat + above ≤ AddressSpace.userAddressLimit) :
    ∃ s : ReadFileCurrent.Source d (regularBuf c) 4 sp bytes.length pages,
      s.file.file.file = inode ∧ s.file.file.openFile.offset = pos := by
  obtain ⟨dst, _, direct, _⟩ := callbackPositions child h.destWrite.1 lt
  have req : ReadRequest.requested d ≤ 1051 := by unfold ReadRequest.requested; omega
  obtain ⟨f, fd, id, off⟩ := fileOffset_fileOfTmpfs offset (fs ▸ reg) (Nat.le_trans (Nat.add_le_add position req) cap)
  have layout := h.callbackLayout child view lt
  have bufNat : (regularBuf c).toNat = (Fread.fp c).toNat + 240 := toNat_add_ofNat h.allocated.1 (by decide : 240 < allocationBytes)
  have vectorNat : (ReadRequest.vector d).toNat = c.rsp.toNat - 136 := by
    unfold ReadRequest.vector; rw [child.sp, BitVec.sub_sub]
    exact h.window.at_ (by decide : 136 ≤ 2208)
  have table : (ReadRequest.vector d).toNat + 32 ≤ AddressSpace.userAddressLimit := by have := h.window.low; omega
  have left := readDestination sys (h.window.injective.of_space view) cur layout.left
  have right := readDestination (n := 1024) sys (h.window.injective.of_space view) cur layout.right
  have range {p len : Nat} (hb : p + len ≤ AddressSpace.userAddressLimit) : AddressSpace.isUserRange p len = true := by
    simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq]; omega
  refine ⟨⟨f, fd, (id ▸ src).contents, left, right, layout.separate, range (by omega),
    fun _ => range (by omega), fun _ => table, Nat.le_trans req (by decide),
    fun r => (id ▸ fresh).vector r, (id ▸ fresh).scalar _, sys.ready.kvm⟩, id, off⟩

theorem RegularRefillCurrent.room {c above initial inode pages bytes m n}
    (here : RegularRefillCurrent c above initial inode pages bytes m)
    (h : RegularFileRoom c above .tokenizer) (lt : n.toNat < (Fread.size c).toNat)
    (size : (Fread.size c).toNat ≤ 28) (reg : RegularTmpfs initial.external.fileSystem inode)
    (tpDest : NumDisjoint (Llama2c.word c.args 53, 8) (Fread.dst c, (Fread.size c).toNat))
    (cap : bytes.length + 1051 ≤ maxFileOffset)
    (buffer : (Fread.fp c).toNat + 1264 ≤ AddressSpace.userAddressLimit)
    (dstLimit : (Fread.dst c).toNat + (Fread.size c).toNat ≤ AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat + above ≤ AddressSpace.userAddressLimit) :
    FreadCurrent.RefillRoom c n m := by
  have mode := h.modeRoom here.view
  refine ⟨mode, ⟨.tokenizer, .inr rfl, here.file⟩, h.modeFrame here.view, ?_⟩
  intro o oriented _ v loop d child
  have live := here.oriented h oriented child
  have fsEq := callbackFS loop child
  have tls : Tls d.mem (Llama2c.word d.args 53) c.rsp 2208 above := fsEq ▸ live.tls
  obtain ⟨sp, cur, _⟩ := live.sys.space
  obtain ⟨pos, bound, offset⟩ := live.position
  have selected : Memory.space d.mem = sp := by simp [Memory.space, cur]
  obtain ⟨src, _, _⟩ := callbackSourceCurrent h child live.view lt size live.sys cur (selected ▸ live.fresh) offset
    live.tree reg live.image cap bound buffer dstLimit stack
  have entry := h.callbackEntry here.view here.file oriented child lt
  let a : ReadFileCurrent.Activation := ⟨d, regularBuf c, 4, sp, bytes.length, pages, src⟩
  refine ⟨a, rfl, ⟨entry.1, (h.callbackLayout child live.view lt).layout, h.callbackScratch child live.view lt tls
    (fsEq ▸ tpDest) (fsEq ▸ live.tpFile) (fsEq ▸ live.errnoFile), entry.2.1, live.sys.ready.quiet, fun t _ => live.sys.ready.noHandler t _⟩,
    h.callbackFrame child live.view lt (callbackPreparedTls child (h.window.of_space live.view) tls).1.errnoOut⟩

theorem RegularRefillCurrent.afterTimerStep {c above initial inode pages bytes n m a o rs}
    (here : RegularRefillCurrent c above initial inode pages bytes m)
    (h : RegularFileRoom c above .tokenizer) (whole : Writable Img.code c.mem (Fread.fp c) allocationBytes)
    (tpDest : NumDisjoint (Llama2c.word c.args 53, 8) (Fread.dst c, (Fread.size c).toNat))
    (step : FreadCurrent.RefillStep c n m a o rs) (bound : n.toNat ≤ (Fread.size c).toNat) :
    (n + Llama2c.word o.values 0).toNat ≤ (Fread.size c).toNat ∧
      RegularRefillCurrent c above initial inode pages bytes o.store := by
  obtain ⟨mode, oriented, v, loop, child⟩ := step.oriented
  have live := here.oriented h oriented child
  have more : n.toNat < (Fread.size c).toNat := by
    apply Nat.lt_of_le_of_ne bound
    intro eq
    have same : Fread.size c = n := BitVec.eq_of_toNat_eq eq.symm
    apply step.ready.input.positive
    rw [child.count, same, BitVec.sub_self]; rfl
  have fsEq := callbackFS loop child
  have fd : a.fd = 4 := by
    have eq := step.ready.input.descriptor
    rw [child.file, live.file.descriptor] at eq; exact eq.symm
  have num : a.fd.toNat = 4 := by rw [fd]; rfl
  have buf : a.buf = regularBuf c := by
    have eq := step.ready.input.buffer
    rw [child.file, live.file.buf] at eq; exact eq.symm
  have room := h.callbackAccess child live.view more whole (fsEq ▸ live.tls) (fsEq ▸ tpDest) (fsEq ▸ live.tpFile)
    (fsEq ▸ live.tpErrno) (fsEq ▸ live.errnoFile)
  have writable (r : Range) (hr : r ∈ ReadFile.footprint a.caller a.buf) := room.1 r (buf ▸ hr)
  have extra : ReadFile.ScratchApart a.caller a.buf := buf ▸ room.2
  have fileAfter := ReadFileCurrent.timerPostStream step.result step.ready (child.file ▸ live.file) (.inr rfl) extra
  have after := ReadFileCurrent.timerPostMemory step.result step.ready
  obtain ⟨pos, low, off⟩ := live.position
  have src := fileOffset_sourceFields off live.image num
  obtain ⟨fetched, _, le, delivered, new⟩ := fileOffset_afterTimerRead off num step.result step.ready
  rw [src.2.2.1] at le
  have k := live.toRefillKernelCurrent.afterTimerRead step.result step.ready (fun r hr => (writable r hr).1)
  have remainder : (Llama2c.word a.caller.args 2).toNat = (Fread.size c).toNat - n.toNat :=
    child.count ▸ BitVec.toNat_sub_of_le (BitVec.le_def.mpr bound)
  have end_ := (Fread.size c).isLt
  have amount := Nat.min_le_right fetched (Llama2c.word a.caller.args 2).toNat
  rw [← delivered, remainder] at amount
  constructor
  · rw [BitVec.toNat_add_of_lt (by omega)]; omega
  · apply live.move k after.1 (child.file ▸ fileAfter) ⟨pos + fetched, by omega, new⟩
      (ReadFileCurrent.timerPostCurrent step.result step.ready)
    unfold Musl.errnoSlot
    rw [after.2 (Llama2c.word c.args 53) 64 live.tls.fsRead.1 (fun r hr => fsEq ▸ (writable r hr).2)]

theorem RegularRefillCurrent.history {c above initial inode pages bytes n m log}
    (start : RegularRefillCurrent c above initial inode pages bytes c.mem)
    (h : RegularFileRoom c above .tokenizer) (whole : Writable Img.code c.mem (Fread.fp c) allocationBytes)
    (en : Fread.Entry c) (below : dataBase + dataLen ≤ c.rsp.toNat - 2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.dst c, (Fread.size c).toNat))
    (tpDest : NumDisjoint (Llama2c.word c.args 53, 8) (Fread.dst c, (Fread.size c).toNat))
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.fp c, allocationBytes))
    (past : FreadCurrent.History c n m log) :
    n.toNat ≤ (Fread.size c).toNat ∧ RegularRefillCurrent c above initial inode pages bytes m := by
  induction past with
  | start copied =>
    exact ⟨by rw [Fread.takeCount, Fread.clipped_length]; exact Nat.min_le_right ..,
      start.buffered h whole en copied below dataDest tpDest statics⟩
  | next _ step _ ih => exact ih.2.afterTimerStep h whole tpDest step ih.1

theorem RegularRefillCurrent.regular {c above initial inode pages bytes}
    (start : RegularRefillCurrent c above initial inode pages bytes c.mem)
    (h : RegularFileRoom c above .tokenizer) (whole : Writable Img.code c.mem (Fread.fp c) allocationBytes)
    (en : Fread.Entry c) (ret : c.Returnable) (df : c.args[22].get 1 = 0)
    (size : (Fread.size c).toNat ≤ 28) (reg : RegularTmpfs initial.external.fileSystem inode)
    (cap : bytes.length + 1051 ≤ maxFileOffset)
    (below : dataBase + dataLen ≤ c.rsp.toNat - 2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.dst c, (Fread.size c).toNat))
    (tpDest : NumDisjoint (Llama2c.word c.args 53, 8) (Fread.dst c, (Fread.size c).toNat))
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.fp c, allocationBytes))
    (buffer : (Fread.fp c).toNat + 1264 ≤ AddressSpace.userAddressLimit)
    (dstLimit : (Fread.dst c).toNat + (Fread.size c).toNat ≤ AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat + above ≤ AddressSpace.userAddressLimit) :
    FreadCurrent.RegularReady c :=
  ⟨en, ret, h.layout, df, fun _ _ _ past more =>
    (start.history h whole en below dataDest tpDest statics past).2.room h more size reg tpDest cap buffer dstLimit stack⟩

/-! ## Logical cursor, exact byte delivery, and short-read `ExitFile.consumed` -/

theorem returned_destinationCurrent {a : ReadFileCurrent.Activation} {raw v m o n}
    (r : ReadFileCurrent.TimerReady a)
    (h : ReadFile.Returned a.caller a.buf raw v m o) (view : Memory.space m = Memory.space a.caller.mem)
    (rc : raw = BitVec.ofNat 64 n) (nz : 0 < n) (fits : n ≤ ReadRequest.requested a.caller)
    (src : Nat → BitVec 8)
    (direct : ∀ i < min (ReadRequest.directLength a.caller) n, memLoad m (Llama2c.word a.caller.args 6 + BitVec.ofNat 64 i) 8 = src i)
    (first : ReadRequest.directLength a.caller < n → memLoad m a.buf 8 = src (ReadRequest.directLength a.caller)) :
    ∀ i < (Llama2c.word o.values 0).toNat, memLoad o.store (Llama2c.word a.caller.args 6 + BitVec.ofNat 64 i) 8 = src i := by
  have got := ReadFile.positiveCount h rc nz fits a.source.small r.input.positive
  obtain ⟨ax, sp, _, act⟩ := h
  have limit := a.source.small
  have maxSmall : maxRwCount < 2 ^ 63 := by decide
  have rawNat : raw.toNat = n := by rw [rc]; exact Nat.mod_eq_of_lt (by omega)
  have pos : 0 < raw.toInt := by rw [BitVec.toInt_eq_toNat_of_lt (by rw [rawNat]; omega), rawNat]; omega
  rw [ite_eq_left pos] at act
  unfold ReadFile.Positive at act
  have count : ReadRequest.directLength a.caller + 1 = (Llama2c.word a.caller.args 2).toNat := by
    have nonzero := r.input.positive; unfold ReadRequest.directLength; change Llama2c.word a.caller.args 2 ≠ 0 at nonzero; bv_omega
  have sz : (Llama2c.word v 0).toNat = n := ax ▸ rawNat
  have low := a.source.left.writable.1
  have directLast : Apart a.caller.mem (Llama2c.word a.caller.args 6) (ReadRequest.directLength a.caller) (ReadReply.lastByte a.caller) 1 := by
    have positive := r.input.positive
    apply a.source.left.injective.apart low r.layout.destination.1
    apply Or.inl
    change (Llama2c.word a.caller.args 6).toNat + (Llama2c.word a.caller.args 2 - 1).toNat ≤
      (Llama2c.word a.caller.args 6 + Llama2c.word a.caller.args 2 - 1).toNat
    change (Llama2c.word a.caller.args 6).toNat + (Llama2c.word a.caller.args 2 - 1).toNat ≤ 0x800000000000 at low
    bv_omega
  have cell {x len i} (w : (x, len) ∈ ReadFile.kernelWrites a.caller a.buf) (hlo : x.toNat + len ≤ Memory.userLimit)
      (hi : i < len) (last : Apart a.caller.mem x len (ReadReply.lastByte a.caller) 1) :
      ∀ q ∈ ReadFile.fillWrites a.caller, Apart a.caller.mem (x + BitVec.ofNat 64 i) 1 q.1 q.2 := by
    have addr := toNat_add_ofNat hlo hi
    have one {p k} (hap : Apart a.caller.mem x len p k) : Apart a.caller.mem (x + BitVec.ofNat 64 i) 1 p k :=
      (hap.symm.sub hlo (by rw [addr]; omega) (by rw [addr]; omega)).symm
    intro q hq
    simp only [ReadFile.fillWrites, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact one (r.layout.slots 8 _ w).symm
    · exact one (r.input.file.apartFrame (r.layout.file _ w) 8 16 (by decide) (by decide))
    · exact one (r.input.file.apartFrame (r.layout.file _ w) 8 8 (by decide) (by decide))
    · exact one last
  intro i hi
  rw [got] at hi
  have byte (bound : i < ReadRequest.directLength a.caller) {ws : List Range} (frame : KeptBytes m o.store ws)
      (sub : ∀ w ∈ ws, w ∈ ReadFile.fillWrites a.caller) :
      memLoad o.store (Llama2c.word a.caller.args 6 + BitVec.ofNat 64 i) 8 = src i := by
    have addr := toNat_add_ofNat low bound
    apply (frame.load (n := 8) (by rw [addr]; omega) ?_).trans (direct i (by omega))
    intro w hw
    exact Apart.of_space' view (cell List.mem_cons_self low bound directLast _ (sub w hw))
  split at act
  · rename_i short
    rw [sz] at short
    have frame : KeptBytes m o.store [(ReadFile.linkSlot a.caller, 8)] := by
      rw [act.2]; change KeptBytes m _ [(StackWords.slot a.caller (8 : ReadFile.EpilogueSlot), 8)]
      rw [← ReadFile.spillSlot sp]; exact KeptBytes.store _ _ _
    apply byte (by omega) frame
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact List.mem_cons_self
  · rename_i long
    rw [sz] at long
    by_cases initial : i < ReadRequest.directLength a.caller
    · apply byte initial (ws := ReadFile.fillWrites a.caller) _ (fun _ h => h)
      rw [act.2.1]; exact ReadFile.fillFrame sp
    · change i < min n (Llama2c.word a.caller.args 2).toNat at hi
      obtain eq : i = ReadRequest.directLength a.caller := by omega
      subst i
      have address : Llama2c.word a.caller.args 6 + BitVec.ofNat 64 (ReadRequest.directLength a.caller) = ReadReply.lastByte a.caller := by
        unfold ReadRequest.directLength ReadReply.lastByte; bv_omega
      rw [address]; exact act.2.2.2.2.trans (first (by omega))

structure TransferCurrent (a : ReadFileCurrent.Activation) (o : Fread.Out)
    (id : FileId) (pos n : Nat) (bytes : List UInt8) : Prop where
  requested : n ≤ ReadRequest.requested a.caller
  available : pos + n ≤ bytes.length
  delivered : (Llama2c.word o.values 0).toNat = min n (Llama2c.word a.caller.args 2).toNat
  next : File.At o.store id (pos + n)
  destination : ∀ i < (Llama2c.word o.values 0).toNat, memLoad o.store (Llama2c.word a.caller.args 6 + BitVec.ofNat 64 i) 8 = (bytes.getD (pos + i) 0).toBitVec
  directOnly : n ≤ ReadRequest.directLength a.caller → ∀ off ∈ [8, 16],
    field o.store (Llama2c.word a.caller.args 7) off 64 = field a.caller.mem (Llama2c.word a.caller.args 7) off 64
  buffer : ReadRequest.directLength a.caller < n →
    memLoad o.store (Llama2c.word a.caller.args 7 + 8) 64 = a.buf + 1 ∧
    memLoad o.store (Llama2c.word a.caller.args 7 + 16) 64 = a.buf + BitVec.ofNat 64 (n - ReadRequest.directLength a.caller) ∧
    ∀ i, 1 ≤ i → i < n - ReadRequest.directLength a.caller →
      memLoad o.store (a.buf + BitVec.ofNat 64 i) 8 = (bytes.getD (pos + (ReadRequest.directLength a.caller + i)) 0).toBitVec

theorem transfer_cursor {a o id pos n bytes} (t : TransferCurrent a o id pos n bytes)
    (r : ReadFileCurrent.TimerReady a)
    (empty : field a.caller.mem (Llama2c.word a.caller.args 7) 8 64 = field a.caller.mem (Llama2c.word a.caller.args 7) 16 64)
    (low8 : (field a.caller.mem (Llama2c.word a.caller.args 7) 8 64).toNat ≤ Memory.userLimit)
    (low : a.buf.toNat + 1024 ≤ Memory.userLimit) :
    File.Cursor o.store (Llama2c.word a.caller.args 7) id bytes (pos + (Llama2c.word o.values 0).toNat) (n - (Llama2c.word o.values 0).toNat) := by
  have got := t.delivered
  have avail := t.available
  have le : (Llama2c.word o.values 0).toNat ≤ n := got ▸ Nat.min_le_left ..
  have step_ : pos + (Llama2c.word o.values 0).toNat + (n - (Llama2c.word o.values 0).toNat) = pos + n := by omega
  by_cases short : n ≤ ReadRequest.directLength a.caller
  · have positive := r.input.positive
    have count : (Llama2c.word o.values 0).toNat = n := by
      have len : ReadRequest.directLength a.caller + 1 = (Llama2c.word a.caller.args 2).toNat := by
        unfold ReadRequest.directLength; bv_omega
      rw [got]; omega
    have zero : n - (Llama2c.word o.values 0).toNat = 0 := by omega
    have kept := t.directOnly short
    refine ⟨step_.symm ▸ t.next, by omega, by omega, ?_, ?_, fun _ hi => (Nat.not_lt_zero _ (zero ▸ hi)).elim⟩
    · rw [kept 8 List.mem_cons_self, zero, Nat.add_zero]; exact low8
    · rw [kept 8 List.mem_cons_self, kept 16 (List.mem_cons_of_mem _ List.mem_cons_self), empty, zero, Nat.add_zero]
  · have long : ReadRequest.directLength a.caller < n := Nat.lt_of_not_ge short
    obtain ⟨hFirst, hLast, hBytes⟩ := t.buffer long
    have positive := r.input.positive
    have len : ReadRequest.directLength a.caller + 1 = (Llama2c.word a.caller.args 2).toNat := by
      unfold ReadRequest.directLength; bv_omega
    have full : (Llama2c.word o.values 0).toNat = (Llama2c.word a.caller.args 2).toNat := by rw [got]; omega
    have left : n - (Llama2c.word o.values 0).toNat = n - ReadRequest.directLength a.caller - 1 := by omega
    have cap : n ≤ ReadRequest.directLength a.caller + 1024 := t.requested
    have one : (a.buf + 1).toNat = a.buf.toNat + 1 := by
      have := toNat_add_ofNat low (i := 1) (by decide); simpa using this
    have last : (a.buf + BitVec.ofNat 64 (n - ReadRequest.directLength a.caller)).toNat =
        a.buf.toNat + (n - ReadRequest.directLength a.caller) := by
      have hU : Memory.userLimit < 2 ^ 64 := by decide
      have hMod : (BitVec.ofNat 64 (n - ReadRequest.directLength a.caller)).toNat =
          n - ReadRequest.directLength a.caller := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add_of_lt (by rw [hMod]; omega), hMod]
    refine ⟨step_.symm ▸ t.next, by omega, by omega, ?_, ?_, ?_⟩
    · change (memLoad o.store (Llama2c.word a.caller.args 7 + 8) 64).toNat + _ ≤ _
      rw [hFirst, one]; omega
    · change (memLoad o.store (Llama2c.word a.caller.args 7 + 16) 64).toNat =
        (memLoad o.store (Llama2c.word a.caller.args 7 + 8) 64).toNat + _
      rw [hFirst, hLast, one, last]; omega
    · intro i hi
      change memLoad o.store (memLoad o.store (Llama2c.word a.caller.args 7 + 8) 64 + BitVec.ofNat 64 i) 8 = _
      rw [hFirst]
      have addr : a.buf + 1 + BitVec.ofNat 64 i = a.buf + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [addr]
      have byte := hBytes (i + 1) (by omega) (by omega)
      rwa [show pos + (Llama2c.word o.values 0).toNat + i = pos + (ReadRequest.directLength a.caller + (i + 1)) by omega]

theorem readCurrentTransfer {a : ReadFileCurrent.Activation} {o log id pos pages bytes}
    (start : File.At a.caller.mem id pos) (fd : a.fd = 4) (r : ReadFileCurrent.TimerReady a)
    (p : ReadFileCurrent.timerSpec.post a o log) (image : FileImage a.caller.mem id pages bytes)
    (bound : pos ≤ bytes.length) (system : Basic.Space.FilesApart a.caller.mem)
    (writes : ∀ w ∈ StackWords.ranges a.caller (ReadRequest.spills a.caller a.buf), Writable Img.code a.caller.mem w.1 w.2)
    (scratch : ReadFile.ScratchApart a.caller a.buf)
    (separate : Apart a.caller.mem a.buf 1024 (ReadReply.lastByte a.caller) 1) :
    ∃ n, TransferCurrent a o id pos n bytes := by
  obtain ⟨startK, nominal, prior, core, finalTimes, eqo⟩ := p
  have vals : o.values = nominal.values := by rw [eqo]
  have loadFin (p_ : Ptr) (bits : Nat) : memLoad o.store p_ bits = memLoad nominal.store p_ bits :=
    Musl.memLoad_of_memory finalTimes.memory.1 finalTimes.memory.2.1 p_ bits
  have ⟨_, position, sizeEq, pagesEq⟩ := fileOffset_sourceFields start image (fd ▸ rfl)
  obtain ⟨table, entry, selected, slot, description⟩ := start
  have num : a.source.file.file.descriptor = 4 := a.source.descriptor.trans (fd ▸ rfl)
  have root := a.source.file.file.descriptorPresent
  cases Option.some.inj (a.source.file.selected.symm.trans selected)
  rw [num] at root
  have idEntry := Option.some.inj (root.symm.trans slot)
  have initial := a.source.file.file.openFilePresent
  rw [idEntry, description] at initial
  have initial := Option.some.inj initial.symm
  obtain ⟨_, _, before, _, tid, raw, out, m, v, file, _, _, cur, inc, _, _, _, _, _, opened, _, same, data, back, actual⟩ := core
  have fr := ReadRequest.frame a.caller a.buf
  have tab := ((expiredSelection prior).1.trans (ReadFile.KernelFrame.kept fr).table).trans selected
  have sel := (Close.phase_table inc (inc.current.symm.trans cur)).trans tab
  have across := ReadFile.Across.of_dataAfter prior inc cur data back
  have phase := back.memory (data.current.trans cur)
  obtain ⟨_, stores, _⟩ := actual.writes r.scratch across
  have finish {n} (offset : File.At out id (pos + n)) : File.At o.store id (pos + n) :=
    fileOffset_timers ((offset.phase back (data.current.trans cur)).kept stores) finalTimes
  have desc := opened.trans initial
  have entryEq := same.trans idEntry
  have imgPrep := image.kept fr system writes
  have imgStart := imgPrep.preserve (expiredFileFrame prior).1 (fun _ _ _ _ => prior.memory.2.1 ▸ rfl)
  have kernel := inc.memory (inc.current.symm.trans cur)
  have source (j : Nat) (hj : pos + j < bytes.length) :
      FileContents.byte a.pages before.external.backing (file.file.openFile.offset + j) = bytes.getD (pos + j) 0 := by
    rw [opened, position, pagesEq, kernel.2, imgStart.byte _ hj, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]
  have zeroCursors (nonpos : ¬ 0 < raw.toInt) :
      ∀ off ∈ [8, 16], field nominal.store (Llama2c.word a.caller.args 7) off 64 = field a.caller.mem (Llama2c.word a.caller.args 7) off 64 := by
    obtain ⟨_, sp, fs, actions⟩ := actual
    rw [ite_eq_right nonpos] at actions
    intro off member
    have hi : off + 8 ≤ 232 ∧ 4 ≤ off := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; omega
    apply Eq.trans _ (across.field r.layout r.input off 64 hi.1 (by decide))
    apply actions.2.2.1.load (r.input.file.readAt off 8 hi.1 (by decide)).1
    intro w hw
    apply Apart.of_space' across.space
    rcases List.mem_append.mp hw with active | flag
    · exact (r.input.file.apartFrame (scratch w (r.scratch.activeSubset across sp fs w active)) off 8 hi.1 (by decide)).symm
    · obtain rfl := List.mem_singleton.mp flag
      simpa using r.input.file.apartAt off 8 0 4 hi.1 (by decide) (by decide) (by decide) (.inr hi.2)
  cases data with
  | error e =>
    have neg : ¬ 0 < e.toErrno.result.toInt := by cases e <;> decide
    have cursor := zeroCursors neg
    rw [ReadFile.Returned, ite_eq_right neg] at actual
    have ax := actual.2.2.2.1
    refine ⟨0, Nat.zero_le _, by simpa using bound, by rw [vals, ax, Nat.zero_min]; rfl, finish ?_, ?_,
      fun _ off hoff => (loadFin _ 64).trans (cursor off hoff), by omega⟩
    · refine ⟨_, entry, sel, slot, ?_⟩
      rw [← entryEq, file.file.openFilePresent, desc, Nat.add_zero]
    · simp [vals, ax]
  | copied n mid req avail _ frCopy direct buffered =>
    rw [opened, position, sizeEq] at avail
    have limit : pos + n ≤ bytes.length := by omega
    have got : (Llama2c.word nominal.values 0).toNat = min n (Llama2c.word a.caller.args 2).toNat := by
      by_cases z : n = 0
      · subst n
        rw [ReadFile.Returned, ite_eq_right (by decide : ¬ 0 < (BitVec.ofNat 64 0).toInt)] at actual
        rw [actual.2.2.2.1, Nat.zero_min]; rfl
      · exact ReadFile.positiveCount actual rfl (by omega) req a.source.small r.input.positive
    have loaded (x : Ptr) : memLoad m x 8 = (memByte mid x).toBitVec := by
      apply (Musl.memLoad_of_memory phase.1 phase.2 x 8).trans
      change memLoad mid x 8 = (memByte mid x).toBitVec
      simp [memLoad]
    have buf (i : Nat) (hi : i < n - ReadRequest.directLength a.caller) :
        memLoad m (a.buf + BitVec.ofNat 64 i) 8 = (bytes.getD (pos + (ReadRequest.directLength a.caller + i)) 0).toBitVec := by
      rw [loaded, buffered i hi, source _ (by omega)]
    refine ⟨n, req, limit, vals ▸ got, finish ?_, ?_, ?_, ?_⟩
    · obtain ⟨_, rfl⟩ := frCopy.eq
      exact ⟨_, entry, sel, slot, by simp [KernelData.setOpenFileOffset, OpenFileTable.insert, entryEq, desc]⟩
    · intro i hi
      rw [vals] at hi
      rw [loadFin]
      by_cases nz : 0 < n
      · exact returned_destinationCurrent r actual across.space rfl nz req
          (fun j => (bytes.getD (pos + j) 0).toBitVec)
          (fun j hj => by rw [loaded, direct j hj, source _ (by omega)])
          (fun l => by simpa using buf 0 (by omega)) i hi
      · rw [got] at hi; simp [show n = 0 by omega] at hi
    · intro short off hoff
      unfold field; rw [loadFin]
      by_cases nz : 0 < n
      · obtain ⟨ax, sp, _, act⟩ := actual
        have cap := a.source.small
        have maxSmall : maxRwCount < 2 ^ 63 := by decide
        have val : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
        have pos' : 0 < (BitVec.ofNat 64 n).toInt := by rw [BitVec.toInt_eq_toNat_of_lt (by rw [val]; omega), val]; omega
        rw [ite_eq_left pos'] at act
        unfold ReadFile.Positive at act
        rw [ite_eq_left (by rw [ax, val]; exact short)] at act
        have frS : KeptBytes m nominal.store [(ReadFile.linkSlot a.caller, 8)] := by
          rw [act.2]; change KeptBytes m _ [(StackWords.slot a.caller (8 : ReadFile.EpilogueSlot), 8)]
          rw [← ReadFile.spillSlot sp]; exact KeptBytes.store _ _ _
        have hi : off + 8 ≤ 232 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; omega
        apply Eq.trans _ (across.field r.layout r.input off 64 hi (by decide))
        apply frS.load (r.input.file.readAt off 8 hi (by decide)).1
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact Apart.of_space' across.space (r.input.file.apartFrame (r.layout.stackFile 8) off 8 hi (by decide)).symm
      · obtain rfl : n = 0 := by omega
        exact zeroCursors (by decide) off hoff
    · intro long
      obtain ⟨ax, sp, _, act⟩ := actual
      have cap := a.source.small
      have maxSmall : maxRwCount < 2 ^ 63 := by decide
      have val : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
      have pos' : 0 < (BitVec.ofNat 64 n).toInt := by rw [BitVec.toInt_eq_toNat_of_lt (by rw [val]; omega), val]; omega
      rw [ite_eq_left pos'] at act
      unfold ReadFile.Positive at act
      rw [ite_eq_right (by rw [ax, val]; omega)] at act
      have endEq : Llama2c.word v 0 - (Llama2c.word a.caller.args 2 - 1) + a.buf =
          a.buf + BitVec.ofNat 64 (n - ReadRequest.directLength a.caller) := by
        have add : n - ReadRequest.directLength a.caller + ReadRequest.directLength a.caller = n := by omega
        have rawEq := congrArg (BitVec.ofNat 64) add
        rw [BitVec.ofNat_add] at rawEq
        rw [ax, ← rawEq]
        have eq : BitVec.ofNat 64 (ReadRequest.directLength a.caller) = Llama2c.word a.caller.args 2 - 1 := BitVec.ofNat_toNat 64 _
        rw [eq, BitVec.add_sub_cancel]; exact BitVec.add_comm ..
      refine ⟨(loadFin _ 64).trans act.2.2.1, (loadFin _ 64).trans (act.2.2.2.1.trans endEq), ?_⟩
      intro i _ hi
      rw [loadFin]
      have max := a.source.right.writable.1
      have iBuf : i < 1024 := by change n ≤ ReadRequest.directLength a.caller + 1024 at req; omega
      have addr := toNat_add_ofNat max iBuf
      have row : (a.buf, 1024) ∈ ReadFile.kernelWrites a.caller a.buf := by simp
      have shrink {p_ k_} (hap : Apart a.caller.mem a.buf 1024 p_ k_) : Apart m (a.buf + BitVec.ofNat 64 i) 1 p_ k_ :=
        Apart.of_space' across.space (hap.symm.sub max (by rw [addr]; omega) (by rw [addr]; omega)).symm
      rw [act.2.1]
      apply ((ReadFile.fillFrame (scalar := ReadFile.mode a.caller) (buf := a.buf) (ending := _) (m := m) sp).load (n := 8)
        (by rw [addr]; omega) ?_).trans (buf i hi)
      intro q hq
      simp only [ReadFile.fillWrites, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact shrink (r.layout.slots 8 _ row).symm
      · exact shrink (r.input.file.apartFrame (r.layout.file _ row) 8 16 (by decide) (by decide))
      · exact shrink (r.input.file.apartFrame (r.layout.file _ row) 8 8 (by decide) (by decide))
      · exact shrink separate

/-! ## Header-specific progress, `ReadRoom`, `PipeStdioInv`, and `TokMem` -/

structure ProgressCurrent (c : Call) (m : KernelData) (count : Ptr) (id : FileId) (pos : Nat)
    (pages : ReadFileVector.Pages) (bytes : List UInt8) (initial : KernelState) : Prop
    extends RefillKernelCurrent m id pages bytes initial where
  file : FileRep m (Fread.fp c) .tokenizer
  bound : count.toNat ≤ (Fread.size c).toNat
  cursor : ∃ left, File.Cursor m (Fread.fp c) id bytes (pos + count.toNat) left ∧
    (count.toNat < (Fread.size c).toNat → left = 0)
  destination : ∀ i < count.toNat, memLoad m (Fread.dst c + BitVec.ofNat 64 i) 8 = (bytes.getD (pos + i) 0).toBitVec

structure ReadRoomCurrent (c : Call) (left : Nat) : Prop where
  limit : (Fread.dst c).toNat + (Fread.size c).toNat ≤ Memory.userLimit
  mode : ∀ {n m log}, FreadCurrent.History c n m log → ∀ w ∈ Fread.modePhysical c, Apart m (Fread.dst c) n.toNat w.1 w.2
  callback : ∀ {n m log}, FreadCurrent.History c n m log → ∀ {o}, Fread.ModeResult c m o →
    ∀ {v}, Fread.Loop c v n → ∀ {a : ReadFileCurrent.Activation}, Fread.DataChild c n v o.store a.caller →
      ReadFileCurrent.TimerReady a → ∀ w ∈ ReadFile.footprint a.caller a.buf, Apart a.caller.mem (Fread.dst c) n.toNat w.1 w.2
  retained : Fread.Retained c [⟨Fread.fp c, .tokenizer⟩]
  buffered : ∀ w ∈ Fread.regions c Fread.bufferWrites, Apart c.mem (Fread.first c) left w.1 w.2
  prefixWrite : ∀ w ∈ Fread.regions c Fread.bufferWrites, Writable Img.code c.mem w.1 w.2
  refills : ∀ {n m prior a o log}, FreadCurrent.History c n m prior → FreadCurrent.RefillStep c n m a o log →
    (∀ w ∈ ReadFile.footprint a.caller a.buf, Writable Img.code a.caller.mem w.1 w.2) ∧
    ReadFile.ScratchApart a.caller a.buf ∧ Apart a.caller.mem a.buf 1024 (ReadReply.lastByte a.caller) 1

theorem prefixLoadCurrent {c : Call} {m m' : KernelData} {n : Ptr} {ws : List Range} {i : Nat}
    (limit : (Fread.dst c).toNat + (Fread.size c).toNat ≤ Memory.userLimit)
    (upper : n.toNat ≤ (Fread.size c).toNat)
    (apart : ∀ w ∈ ws, Apart m (Fread.dst c) n.toNat w.1 w.2)
    (load : ∀ ptr bits, ptr.toNat + bits / 8 ≤ Memory.userLimit →
      (∀ w ∈ ws, Apart m ptr (bits / 8) w.1 w.2) → memLoad m' ptr bits = memLoad m ptr bits)
    (hi : i < n.toNat) :
    memLoad m' (Fread.dst c + BitVec.ofNat 64 i) 8 = memLoad m (Fread.dst c + BitVec.ofNat 64 i) 8 := by
  have addr := toNat_add_ofNat limit (i := i) (by omega)
  apply load _ 8 (by rw [addr]; omega)
  intro w hw
  exact ((apart w hw).symm.sub (by omega : (Fread.dst c).toNat + n.toNat ≤ Memory.userLimit)
    (by rw [addr]; omega) (by rw [addr]; omega)).symm

theorem stepEarlierCurrent {c n m prior a o log i left}
    (r : ReadRoomCurrent c left) (past : FreadCurrent.History c n m prior)
    (step : FreadCurrent.RefillStep c n m a o log) (upper : n.toNat ≤ (Fread.size c).toNat) (hi : i < n.toNat) :
    memLoad o.store (Fread.dst c + BitVec.ofNat 64 i) 8 = memLoad m (Fread.dst c + BitVec.ofNat 64 i) 8 := by
  obtain ⟨oriented, mode, v, regs, child⟩ := step.oriented
  have link : KeptBytes oriented.store a.caller.mem [(Fread.childSlot c, 8)] := child.memory ▸ KeptBytes.store _ _ _
  apply (prefixLoadCurrent r.limit upper (r.callback past mode regs child step.ready)
    (ReadFileCurrent.timerPostMemory step.result step.ready).2 hi).trans
  apply Eq.trans _ (prefixLoadCurrent r.limit upper (r.mode past) (fun _ _ => mode.exactFrame.load) hi)
  apply prefixLoadCurrent r.limit upper (ws := [(Fread.childSlot c, 8)]) _ (fun _ _ => link.load) hi
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  exact Apart.of_space' mode.frame.space (r.mode past _ List.mem_cons_self)

theorem progressStart {c k id pos left pages bytes initial} (r : ReadRoomCurrent c left) (en : Fread.Entry c)
    (src : RefillKernelCurrent c.mem id pages bytes initial) (f : FileRep c.mem (Fread.fp c) .tokenizer)
    (at_ : File.Cursor c.mem (Fread.fp c) id bytes pos left) (copy : Fread.Buffered c k) :
    ProgressCurrent c k (Fread.takeCount c) id pos pages bytes initial := by
  obtain ⟨cnt, next, dst⟩ := at_.buffered copy r.buffered
  have member : Fread.represented [⟨Fread.fp c, .tokenizer⟩] (Fread.fp c) := .inr (.inr (.inr ⟨_, List.mem_cons_self, rfl⟩))
  exact ⟨src.kept copy.frame r.prefixWrite, copy.anyStream en r.retained f member, cnt ▸ Nat.min_le_right ..,
    ⟨_, next, by intro h; omega⟩, dst⟩

theorem progressRefill {c m n id pos left pages bytes initial a o prior log}
    (r : ReadRoomCurrent c left) (ready : FreadCurrent.RegularReady c)
    (past : FreadCurrent.History c n m prior) (step : FreadCurrent.RefillStep c n m a o log)
    (h : ProgressCurrent c m n id pos pages bytes initial) :
    ProgressCurrent c o.store (n + Llama2c.word o.values 0) id pos pages bytes initial := by
  obtain ⟨oriented, mode, v, loop, child⟩ := step.oriented
  have upper := h.bound
  have remaining : (Llama2c.word a.caller.args 2).toNat = (Fread.size c).toNat - n.toNat :=
    child.count ▸ BitVec.toNat_sub_of_le (BitVec.le_def.mpr upper)
  have positive := step.ready.input.positive
  have nz : (Llama2c.word a.caller.args 2).toNat ≠ 0 := by bv_omega
  have more : n.toNat < (Fread.size c).toNat := by omega
  obtain ⟨avail, curs, e⟩ := h.cursor
  obtain rfl := e more
  have roomM := (ready.iteration n m prior past more).room
  have modeS := mode.stream roomM h.file
  have link : KeptBytes oriented.store a.caller.mem [(Fread.childSlot c, 8)] := child.memory ▸ KeptBytes.store _ _ _
  have frM := mode.frame
  have wrMode : ∀ w ∈ Fread.modeWrites c, Writable Img.code m w.1 w.2 := by
    intro w hw
    simp only [Fread.modeWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact roomM.linkWrite
    · exact roomM.saveWrite
    · exact h.file.writable
  have kMode := h.toRefillKernelCurrent.kept frM wrMode
  have kChild := kMode.kept link (fun w hw => by
    obtain rfl := List.mem_singleton.mp hw; exact frM.writable roomM.linkWrite)
  have offChild : File.At a.caller.mem id (pos + n.toNat) :=
    ((by simpa using curs.kernel : File.At m id (pos + n.toNat)).kept frM).kept link
  have repChild : FileRep a.caller.mem (Fread.fp c) .tokenizer := by
    have wLink : ∀ off bits, (off, bits) ∈ Musl.Stdio.repWords → field a.caller.mem (Fread.fp c) off bits = field oriented.store (Fread.fp c) off bits := by
      intro off bits memW
      obtain ⟨posW, fitW⟩ := Musl.Stdio.repWordsFit _ memW
      apply link.load (roomM.file.readAt off (bits / 8) fitW posW).1
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' frM.space (roomM.file.apartFrame roomM.linkFile off (bits / 8) fitW posW).symm
    exact modeS.1.words (link.readable modeS.1.readable) (link.writable modeS.1.writable)
      (link.readable modeS.1.bufRead) (link.writable modeS.1.bufWrite) wLink
  have emptyChild : field a.caller.mem (Llama2c.word a.caller.args 7) 8 64 = field a.caller.mem (Llama2c.word a.caller.args 7) 16 64 := by
    rw [child.file]
    have e8 : field a.caller.mem (Fread.fp c) 8 64 = field oriented.store (Fread.fp c) 8 64 := by
      apply link.load (roomM.file.readAt 8 8 (by decide) (by decide)).1
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' frM.space (roomM.file.apartFrame roomM.linkFile 8 8 (by decide) (by decide)).symm
    have e16 : field a.caller.mem (Fread.fp c) 16 64 = field oriented.store (Fread.fp c) 16 64 := by
      apply link.load (roomM.file.readAt 16 8 (by decide) (by decide)).1
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' frM.space (roomM.file.apartFrame roomM.linkFile 16 8 (by decide) (by decide)).symm
    rw [e8, e16]; exact modeS.2.2.1.trans modeS.2.2.2.symm
  have bufLow : a.buf.toNat + 1024 ≤ Memory.userLimit := by
    have bEq : a.buf = FileKind.tokenizer.buffer (Fread.fp c) := by
      have := step.ready.input.buffer; rw [child.file, repChild.buf] at this; exact this.symm
    rw [bEq]; exact repChild.bufLow
  have low8Child : (field a.caller.mem (Llama2c.word a.caller.args 7) 8 64).toNat ≤ Memory.userLimit := by
    rw [child.file]
    have e8 : field a.caller.mem (Fread.fp c) 8 64 = field oriented.store (Fread.fp c) 8 64 := by
      apply link.load (roomM.file.readAt 8 8 (by decide) (by decide)).1
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' frM.space (roomM.file.apartFrame roomM.linkFile 8 8 (by decide) (by decide)).symm
    rw [e8, modeS.2.2.1]
    have hU : Memory.userLimit < 2 ^ 64 := by decide
    have hBuf : (FileKind.tokenizer.buffer (Fread.fp c)).toNat + 1024 ≤ Memory.userLimit := repChild.bufLow
    change (FileKind.tokenizer.buffer (Fread.fp c) + BitVec.ofNat 64 1024).toNat ≤ Memory.userLimit
    rw [BitVec.toNat_add_of_lt (by change _ + 1024 < 2 ^ 64; omega)]
    exact hBuf
  have fd := step.ready.input.descriptor.symm.trans (child.file ▸ repChild.descriptor)
  have ⟨writes, scratch, apart⟩ := r.refills past step
  obtain ⟨fetched, t⟩ := readCurrentTransfer offChild fd step.ready step.result kChild.image (by simpa using curs.limit) kChild.sys.files
    (fun w hw => writes w (List.mem_append_left _ (List.mem_append_left _ hw))) scratch apart
  have cur := transfer_cursor t step.ready emptyChild low8Child bufLow
  have got := t.delivered
  have le : (Llama2c.word o.values 0).toNat ≤ (Llama2c.word a.caller.args 2).toNat := got ▸ Nat.min_le_right ..
  have noWrap : (n + Llama2c.word o.values 0).toNat = n.toNat + (Llama2c.word o.values 0).toNat := by
    have cap := (Fread.size c).isLt; apply BitVec.toNat_add_of_lt; omega
  have offset : pos + (n + Llama2c.word o.values 0).toNat = (pos + n.toNat) + (Llama2c.word o.values 0).toNat := by rw [noWrap]; omega
  have sys := kChild.afterTimerRead step.result step.ready writes
  have file := ReadFileCurrent.timerPostStream step.result step.ready (child.file ▸ repChild) (.inr rfl) scratch
  rw [child.file] at cur file
  refine ⟨sys, file, by rw [noWrap]; omega, ⟨fetched - (Llama2c.word o.values 0).toNat, by rw [offset]; exact cur, ?_⟩, ?_⟩
  · rw [noWrap]; intro less; omega
  · intro i hi
    rw [noWrap] at hi
    by_cases prev : i < n.toNat
    · exact (stepEarlierCurrent r past step upper prev).trans (h.destination i prev)
    · have j : n.toNat + (i - n.toNat) = i := by omega
      have add := congrArg (BitVec.ofNat 64) j
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at add
      have b := t.destination (i - n.toNat) (by omega)
      rw [child.dest, BitVec.add_assoc, add, show pos + n.toNat + (i - n.toNat) = pos + i by omega] at b
      exact b

theorem progressHistory {c m n id pos left pages bytes initial log}
    (r : ReadRoomCurrent c left) (ready : FreadCurrent.RegularReady c)
    (src : RefillKernelCurrent c.mem id pages bytes initial)
    (file : FileRep c.mem (Fread.fp c) .tokenizer) (at_ : File.Cursor c.mem (Fread.fp c) id bytes pos left)
    (past : FreadCurrent.History c n m log) : ProgressCurrent c m n id pos pages bytes initial := by
  induction past with
  | start b => exact progressStart r ready.entry src file at_ b
  | next h step _ ih => exact progressRefill r ready h step ih

theorem progressResult {c o log id pos left pages bytes initial}
    (r : ReadRoomCurrent c left) (ready : FreadCurrent.RegularReady c)
    (src : RefillKernelCurrent c.mem id pages bytes initial)
    (file : FileRep c.mem (Fread.fp c) .tokenizer) (at_ : File.Cursor c.mem (Fread.fp c) id bytes pos left)
    (post : FreadCurrent.regularSpec.post c o log) :
    FileRep o.store (Fread.fp c) .tokenizer ∧
    (Llama2c.word o.values 0 = 1 → ProgressCurrent c o.store (Fread.size c) id pos pages bytes initial) ∧
    (Llama2c.word o.values 0 = 0 → ExitFile.consumed o.store (Fread.fp c)) := by
  obtain ⟨nominal, _, res, _, finalTimes, eqo⟩ := post
  have vals : o.values = nominal.values := by rw [eqo]
  have viewFin : Memory.space o.store = Memory.space nominal.store := congrArg (·.getD {}) finalTimes.memory.1
  have loadFin (p_ : Ptr) (bits : Nat) : memLoad o.store p_ bits = memLoad nominal.store p_ bits :=
    Musl.memLoad_of_memory finalTimes.memory.1 finalTimes.memory.2.1 p_ bits
  have moveRep (rep : FileRep nominal.store (Fread.fp c) .tokenizer) : FileRep o.store (Fread.fp c) .tokenizer :=
    rep.ofFields viewFin (fun off bits _ => loadFin _ _)
  have moveConsumed (cons : ExitFile.consumed nominal.store (Fread.fp c)) : ExitFile.consumed o.store (Fread.fp c) := by
    unfold ExitFile.consumed field at cons ⊢; rw [loadFin, loadFin]; exact cons
  cases res with
  | full past count =>
    have h := progressHistory r ready src file at_ past
    have hO : ProgressCurrent c o.store (Fread.size c) id pos pages bytes initial := by
      obtain ⟨l_, curs, emp⟩ := h.cursor
      refine ⟨h.toRefillKernelCurrent.timers finalTimes, moveRep h.file, h.bound,
        ⟨l_, ⟨fileOffset_timers curs.kernel finalTimes, curs.limit, curs.cap,
          by unfold field; rw [loadFin]; exact curs.low,
          by unfold field; rw [loadFin, loadFin]; exact curs.range,
          fun i hi => by unfold field; rw [loadFin, loadFin]; exact curs.byte i hi⟩, emp⟩,
        fun i hi => (loadFin _ 8).trans (h.destination i hi)⟩
    exact ⟨hO.file, fun _ => hO, by rw [vals, count]; intro impossible; contradiction⟩
  | sticky past lt stopped count =>
    obtain ⟨u, mode, _, store⟩ := stopped
    have h := progressHistory r ready src file at_ past
    have state := mode.stream (ready.iteration _ _ _ past lt).room h.file
    exact ⟨moveRep (store ▸ state.1), by rw [vals, count]; intro impossible; contradiction,
      fun _ => moveConsumed (store ▸ (state.2.2.1.trans state.2.2.2.symm))⟩
  | stopped past lt step zero store count =>
    have h := progressRefill r ready past step (progressHistory r ready src file at_ past)
    obtain ⟨available, cur, done_⟩ := h.cursor
    have z := done_ (by rw [zero]; bv_omega)
    have eq := cur.range
    rw [z, Nat.add_zero] at eq
    exact ⟨moveRep (store ▸ h.file), by rw [vals, count]; intro impossible; contradiction,
      fun _ => moveConsumed (store ▸ BitVec.eq_of_toNat_eq eq.symm)⟩

theorem stackReadRoomCurrent {c above initial id pages bytes pos left}
    (h : RegularFileRoom c above .tokenizer)
    (current : RegularRefillCurrent c above initial id pages bytes c.mem)
    (cur : File.Cursor c.mem (Fread.fp c) id bytes pos left)
    (whole : Writable Img.code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase + dataLen ≤ c.rsp.toNat - 2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.dst c, (Fread.size c).toNat))
    (tpDest : NumDisjoint (Llama2c.word c.args 53, 8) (Fread.dst c, (Fread.size c).toNat))
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.fp c, allocationBytes))
    (lower : c.rsp.toNat + 8 ≤ (Fread.dst c).toNat)
    (upper : (Fread.dst c).toNat + (Fread.size c).toNat ≤ c.rsp.toNat + above) :
    ReadRoomCurrent c left := by
  have hist := fun {n m log} (past : FreadCurrent.History c n m log) =>
    current.history h whole en below dataDest tpDest statics past
  have refill {n m log o v} (past : FreadCurrent.History c n m log) (orient : Fread.ModeResult c m o)
      (loop : Fread.Loop c v n) {a : ReadFileCurrent.Activation} (child : Fread.DataChild c n v o.store a.caller)
      (r : ReadFileCurrent.TimerReady a) :
      n.toNat < (Fread.size c).toNat ∧ a.buf = regularBuf c ∧
      RegularRefillCurrent c above initial id pages bytes a.caller.mem := by
    obtain ⟨bound, here⟩ := hist past
    have live := here.oriented h orient child
    have more : n.toNat < (Fread.size c).toNat := by
      apply Nat.lt_of_le_of_ne bound
      intro eq; apply r.input.positive
      rw [child.count, BitVec.eq_of_toNat_eq eq, BitVec.sub_self]; rfl
    have buf := r.input.buffer
    rw [child.file, live.file.buf] at buf
    exact ⟨more, buf.symm, live⟩
  refine ⟨h.destWrite.1, ?_, ?_, h.retained below dataDest statics, cur.apartPrefix h,
    fun w hw => (h.prefixWrites current.tls tpDest current.tpFile w hw).1, ?_⟩
  · intro n m log past w hw
    obtain ⟨bound, here⟩ := hist past
    exact h.modePrefix here.view bound w hw
  · intro n m log past o mode v loop a child ready w hw
    obtain ⟨lt, buf, live⟩ := refill past mode loop child ready
    have fs := callbackFS loop child
    have tls : Tls a.caller.mem (Llama2c.word a.caller.args 53) c.rsp 2208 above := fs ▸ live.tls
    have err := tls.errnoOut.2
    have gap : NumDisjoint (Fread.dst c, (Fread.size c).toNat) (Musl.errnoSlot a.caller.mem (Llama2c.word a.caller.args 53), 4) := by
      change (Fread.dst c).toNat + (Fread.size c).toNat ≤ (Musl.errnoSlot a.caller.mem (Llama2c.word a.caller.args 53)).toNat ∨
        (Musl.errnoSlot a.caller.mem (Llama2c.word a.caller.args 53)).toNat + 4 ≤ (Fread.dst c).toNat
      omega
    exact h.callbackPrefix child live.view lt tls gap w (buf ▸ hw)
  · intro n m prior a o log past step
    obtain ⟨u, mode, v, loop, child⟩ := step.oriented
    obtain ⟨lt, buf, live⟩ := refill past mode loop child step.ready
    have fs := callbackFS loop child
    have access := h.callbackAccess child live.view lt whole (fs ▸ live.tls) (fs ▸ tpDest) (fs ▸ live.tpFile)
      (fs ▸ live.tpErrno) (fs ▸ live.errnoFile)
    refine ⟨fun w hw => (access.1 w (buf ▸ hw)).1, buf ▸ access.2, ?_⟩
    have last := (callbackPositions child h.destWrite.1 lt).2.2.2
    have b : (regularBuf c).toNat = (Fread.fp c).toNat + 240 := toNat_add_ofNat h.allocated.1 (by decide : 240 < allocationBytes)
    have file := h.destGaps.2
    have bound := h.destWrite.1
    have lim := h.allocated.1
    change (Fread.fp c).toNat + 1264 ≤ Memory.userLimit at lim
    rw [buf]
    apply (h.window.of_space live.view).injective.apart (by omega) (by omega)
    change (regularBuf c).toNat + 1024 ≤ (ReadReply.lastByte a.caller).toNat ∨ (ReadReply.lastByte a.caller).toNat + 1 ≤ (regularBuf c).toNat
    omega

/-! ## Kernel-frame & PipeFrame preservation across `FreadCurrent.regularSpec` -/

structure FreadKernelKeep (l : Launch) (k m : KernelData) : Prop where
  table : m.currentFileTable? = k.currentFileTable?
  pipes : m.pipes = k.pipes
  fs : m.fileSystem = k.fileSystem
  desc : ∀ fd inode, DescriptorIs k fd (.file inode) → DescriptorIs m fd (.file inode)
  pipeFrame : ∀ s : KernelState, s.external = k → PipeFrame l s → PipeFrame l { s with external := m }

theorem FreadKernelKeep.refl {l k} : FreadKernelKeep l k k :=
  ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ eq h => by cases eq; exact h⟩

theorem FreadKernelKeep.trans {l a b c} (h₁ : FreadKernelKeep l a b) (h₂ : FreadKernelKeep l b c) :
    FreadKernelKeep l a c :=
  ⟨h₂.table.trans h₁.table, h₂.pipes.trans h₁.pipes, h₂.fs.trans h₁.fs,
   fun fd t h => h₂.desc fd t (h₁.desc fd t h),
   fun s eq hp => h₂.pipeFrame { s with external := b } rfl (h₁.pipeFrame s eq hp)⟩

theorem FreadKernelKeep.kept {l a b W} (fr : KeptBytes a b W) : FreadKernelKeep l a b := by
  obtain ⟨bk, rfl⟩ := fr.eq
  exact ⟨rfl, rfl, rfl, fun _ _ h => h, fun s eq hp => by
    subst eq
    exact pipeFrameBacking hp (z := { s with external := { s.external with backing := bk } }) rfl⟩

theorem FreadKernelKeep.timers {l a b} (exp : TimersExpired a b) : FreadKernelKeep l a b := by
  induction exp with
  | refl => exact .refl
  | @expire m m' file opened state deadline time found target armed rest ih =>
    have one : FreadKernelKeep l m (expiredKernel m file state deadline time) := by
      refine ⟨rfl, rfl, rfl, ?_, fun s eq hp => ?_⟩
      · intro fd inode d
        exact Expiration.descriptor ⟨file, state, deadline, time⟩ ⟨opened, found, target, armed⟩ d
      · subst eq
        exact pipeFrameAfterExpiry deadline time hp found target
    exact one.trans ih

theorem FreadKernelKeep.phase {l a b tid} (ph : PhaseChanged a b tid) (cur : a.current = some tid) :
    FreadKernelKeep l a b := by
  have kf := ReadFile.KernelFrame.phase ph cur
  obtain ⟨task, ph', found, _, _, eq⟩ := ph
  have mp : AllocatorReplies.MemoryPhase tid a b := ⟨task, ph', found, by rw [eq]; cases a; rfl⟩
  refine ⟨kf.table, by rw [eq]; rfl, kf.fs, fun fd inode => kf.desc fd (.file inode), fun s eqS hp => ?_⟩
  subst eqS
  by_cases ht : tid = l.tid
  · subst ht; exact mp.pipe hp
  · have hpipes : b.pipes = s.external.pipes := by rw [eq]; rfl
    have hopens : b.openFiles = s.external.openFiles := by rw [eq]; rfl
    have htables : b.fileTables = s.external.fileTables := by rw [eq]; rfl
    have htaskL : b.task? l.tid = s.external.task? l.tid := by
      rw [eq, task?_setTask, ite_eq_right ht]
    have descL (fd : DescriptorNumber) : descriptorFile? { s with external := b } l.tid fd = descriptorFile? s l.tid fd := by
      simp [descriptorFile?, htaskL, KernelData.fileTable?, htables, hopens]
    have idL (fd : DescriptorNumber) : descriptionId? { s with external := b } l.tid fd = descriptionId? s l.tid fd := by
      simp [descriptionId?, htaskL, KernelData.fileTable?, htables]
    exact ⟨(descL _).trans hp.stdin, (descL _).trans hp.stdout, (descL _).trans hp.stderr,
      fun fd h => (idL fd).trans (hp.identities fd h),
      by simpa only [KernelData.pipe?, hpipes] using hp.source,
      by simpa only [KernelData.pipeHasWriter, hopens] using hp.closed,
      by simpa only [KernelData.pipe?, hpipes] using hp.sink,
      by simpa only [KernelData.pipeHasReader, hopens, KernelData.pipe?, hpipes] using hp.reader⟩

theorem FreadKernelKeep.data {l c k buf size pages raw out} {f : ReadFileVector.File c k}
    (d : ReadFile.Data f buf size pages raw out) : FreadKernelKeep l k out := by
  cases d with
  | error _ => exact .refl
  | copied n mid _ _ _ fr _ _ =>
    obtain ⟨b, eqMid⟩ := fr.eq
    have kf := (ReadFile.Data.copied n mid ‹_› ‹_› ‹_› fr ‹_› ‹_›).kernelFrame
    refine ⟨kf.table, by rw [KernelData.setOpenFileOffset, eqMid], kf.fs, fun fd inode => kf.desc fd (.file inode), fun s eqS hp => ?_⟩
    subst eqS
    let midS : KernelState := { s with external := mid }
    have hMidEq : midS.external = { s.external with backing := midS.external.backing } := by
      change mid = { s.external with backing := mid.backing }
      have hmb : mid.backing = b := by rw [eqMid]
      rw [hmb]; exact eqMid
    have hpMid : PipeFrame l midS := pipeFrameBacking hp (z := midS) hMidEq
    have hDesc {fd p st} (hfd : descriptorFile? midS l.tid fd = some ⟨.pipe p, 0, st⟩) :
        descriptorFile? { s with external := mid.setOpenFileOffset f.file.entry.openFileId f.file.openFile (f.file.openFile.offset + n) } l.tid fd =
          some ⟨.pipe p, 0, st⟩ := by
      simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfd ⊢
      obtain ⟨task, htask, tbl, htbl, ent, hent, hopen⟩ := hfd
      refine ⟨task, htask, tbl, htbl, ent, hent, ?_⟩
      change (mid.openFiles.insert f.file.entry.openFileId { f.file.openFile with offset := f.file.openFile.offset + n }).openFiles.get? ent.openFileId = _
      by_cases heq : f.file.entry.openFileId = ent.openFileId
      · rw [← heq] at hopen
        have hF : mid.openFiles.openFiles.get? f.file.entry.openFileId = some f.file.openFile := by
          rw [eqMid]; exact f.file.openFilePresent
        change mid.openFiles.openFiles.get? f.file.entry.openFileId = some ⟨.pipe p, 0, st⟩ at hopen
        have same := Option.some.inj (hF.symm.trans hopen)
        have hT := f.file.targetIsFile
        rw [same] at hT; cases hT
      · simp only [OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
        split
        · rename_i cmp; exact (heq (Std.LawfulEqCmp.eq_of_compare cmp)).elim
        · exact hopen
    have hWriter : (mid.setOpenFileOffset f.file.entry.openFileId f.file.openFile (f.file.openFile.offset + n)).pipeHasWriter l.ports.source = false := by
      have hOld := hpMid.closed
      unfold KernelData.pipeHasWriter at hOld ⊢
      simp only [List.any_eq_false] at hOld ⊢
      intro entry hent
      have hMem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hent
      change (mid.openFiles.insert f.file.entry.openFileId { f.file.openFile with offset := f.file.openFile.offset + n }).openFiles.get? entry.1 = some entry.2 at hMem
      simp only [OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hMem
      split at hMem
      · have hEq2 := Option.some.inj hMem
        rw [← hEq2]; simp [f.file.targetIsFile, OpenTarget.testPipe]
      · exact hOld entry (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hMem)
    have hReader : (mid.setOpenFileOffset f.file.entry.openFileId f.file.openFile (f.file.openFile.offset + n)).pipeHasReader l.ports.sink = true := by
      have hOld := hpMid.reader
      unfold KernelData.pipeHasReader at hOld ⊢
      rw [Bool.or_eq_true] at hOld ⊢
      refine hOld.imp (fun hOld => ?_) id
      simp only [List.any_eq_true] at hOld ⊢
      obtain ⟨entry, hent, hpred⟩ := hOld
      have hGet := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hent
      have hNe : f.file.entry.openFileId ≠ entry.1 := by
        intro heq
        rw [← heq] at hGet
        have hF : mid.openFiles.openFiles.get? f.file.entry.openFileId = some f.file.openFile := by
          rw [eqMid]; exact f.file.openFilePresent
        have same := Option.some.inj (hF.symm.trans hGet)
        rw [← same, f.file.targetIsFile] at hpred; simp [OpenTarget.testPipe] at hpred
      refine ⟨entry, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_, hpred⟩
      change (mid.openFiles.insert f.file.entry.openFileId { f.file.openFile with offset := f.file.openFile.offset + n }).openFiles.get? entry.1 = some entry.2
      simp only [OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
      split
      · rename_i cmp; exact (hNe (Std.LawfulEqCmp.eq_of_compare cmp)).elim
      · exact hGet
    exact ⟨hDesc hpMid.stdin, hDesc hpMid.stdout, hDesc hpMid.stderr, hpMid.identities,
      hpMid.source, hWriter, hpMid.sink, hReader⟩

theorem readFileCurrent_kernelKeep {l a o rs}
    (p : ReadFileCurrent.timerSpec.post a o rs) (r : ReadFileCurrent.TimerReady a) :
    FreadKernelKeep l a.caller.mem o.store := by
  obtain ⟨start, nominal, prior, core, finalTimes, _⟩ := p
  obtain ⟨_, _, before, _, tid, raw, out, m, v, file, _, _, cur, inc, _, _, _, _, _, _, _, _, data, back, actual⟩ := core
  obtain ⟨_, stores, _⟩ := actual.writes r.scratch (ReadFile.Across.of_dataAfter prior inc cur data back)
  exact ((((((FreadKernelKeep.kept (ReadRequest.frame a.caller a.buf)).trans (.timers prior)).trans
    (.phase inc (inc.current.symm.trans cur))).trans (.data data)).trans
    (.phase back (data.current.trans cur))).trans (.kept stores)).trans (.timers finalTimes)

theorem freadCurrent_kernelKeep {l c o log}
    (post : FreadCurrent.regularSpec.post c o log) : FreadKernelKeep l c.mem o.store := by
  obtain ⟨nominal, _, res, _, finalTimes, _⟩ := post
  have histKeep : ∀ {n m rs}, FreadCurrent.History c n m rs → FreadKernelKeep l c.mem m := by
    intro n m rs past
    induction past with
    | start init => exact .kept init.frame
    | next _ step _ ih =>
      obtain ⟨u, mode, _, _, child⟩ := step.oriented
      exact ((ih.trans (.kept mode.frame)).trans
        (.kept (child.memory ▸ KeptBytes.store u.store (Fread.childSlot c) Fread.dataPC))).trans
        (readFileCurrent_kernelKeep step.result step.ready)
  have nomKeep : FreadKernelKeep l c.mem nominal.store := by
    cases res with
    | full past _ => exact histKeep past
    | sticky past _ stopped _ =>
      obtain ⟨_, mode, _, store⟩ := stopped
      exact store ▸ (histKeep past).trans (.kept mode.frame)
    | stopped past _ step _ store _ =>
      obtain ⟨u, mode, _, _, child⟩ := step.oriented
      exact store ▸ (((histKeep past).trans (.kept mode.frame)).trans
        (.kept (child.memory ▸ KeptBytes.store u.store (Fread.childSlot c) Fread.dataPC))).trans
        (readFileCurrent_kernelKeep step.result step.ready)
  exact nomKeep.trans (.timers finalTimes)

/-! ## Header entry setup shared by `headerReadReady` and `headerReadPost` -/

theorem headerLiveRax : (0, 0) ∈ entryMap (Fn.build_tokenizer.live 8) := by decide +kernel

theorem headerBlockVal {label : Nat} {body} {y : State image} {tid v m}
    (active : AtThread tid y (Build.block label body v m entryStack)) (i : Nat) (hi : i < Reg.count)
    (live : (i, i) ∈ instrs.knows (Build.block label body v m entryStack)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = v[i] := by
  rw [argsOf_get, Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i live).2.symm

structure HeaderSetup (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (J : HeapState) (y : State image) (v w : Regs) (k : KernelData) (fp : Ptr)
    (pages : ReadFileVector.Pages) (unread : Nat) : Prop where
  room : RegularFileRoom (Build.readCtx .header v w k) 1112 .tokenizer
  refill : RegularRefillCurrent (Build.readCtx .header v w k) 1112 l.initial l.ports.tokenizer pages Spec.Llama2c.tokBytes.toList (Build.readCtx .header v w k).mem
  cursor : File.Cursor (Build.readCtx .header v w k).mem (Fread.fp (Build.readCtx .header v w k)) l.ports.tokenizer Spec.Llama2c.tokBytes.toList 0 unread
  whole : Writable Img.code (Build.readCtx .header v w k).mem (Fread.fp (Build.readCtx .header v w k)) allocationBytes
  en : Fread.Entry (Build.readCtx .header v w k)
  ret : (Build.readCtx .header v w k).Returnable
  df : (Build.readCtx .header v w k).args[22].get 1 = 0
  fpEq : Fread.fp (Build.readCtx .header v w k) = fp
  dstEq : Fread.dst (Build.readCtx .header v w k) = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 572
  sizeEq : Fread.size (Build.readCtx .header v w k) = 4
  spEq : (Build.readCtx .header v w k).rsp = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056
  fsEq : Llama2c.word (Build.readCtx .header v w k).args 53 = 0x418078
  errnoEq : Musl.errnoSlotOf (Build.readCtx .header v w k).args (Build.readCtx .header v w k).mem = 0x4180ac
  below : dataBase + dataLen ≤ (Build.readCtx .header v w k).rsp.toNat - 2208
  dataDest : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.dst (Build.readCtx .header v w k), (Fread.size (Build.readCtx .header v w k)).toNat)
  tpDest : NumDisjoint (Llama2c.word (Build.readCtx .header v w k).args 53, 8) (Fread.dst (Build.readCtx .header v w k), (Fread.size (Build.readCtx .header v w k)).toNat)
  staticFile : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.fp (Build.readCtx .header v w k), allocationBytes)
  slabDest : NumDisjoint ((0x416fa0 : Ptr), 0x1220) (Fread.dst (Build.readCtx .header v w k), (Fread.size (Build.readCtx .header v w k)).toNat)
  slabFile : NumDisjoint ((0x416fa0 : Ptr), 0x1220) (Fread.fp (Build.readCtx .header v w k), allocationBytes)
  nestedLayout : StdioLayout (heapEnv l) 0x418078 (Build.readCtx .header v w k).rsp 2208 1112
  fpTop : (Fread.fp (Build.readCtx .header v w k)).toNat + 1264 ≤ AddressSpace.userAddressLimit
  dstTop : (Fread.dst (Build.readCtx .header v w k)).toNat + (Fread.size (Build.readCtx .header v w k)).toNat ≤ AddressSpace.userAddressLimit
  stackTop : (Build.readCtx .header v w k).rsp.toNat + 1112 ≤ AddressSpace.userAddressLimit
  dstLo : (Build.readCtx .header v w k).rsp.toNat + 8 ≤ (Fread.dst (Build.readCtx .header v w k)).toNat
  dstHi : (Fread.dst (Build.readCtx .header v w k)).toNat + (Fread.size (Build.readCtx .header v w k)).toNat ≤ (Build.readCtx .header v w k).rsp.toNat + 1112
  ready : FreadCurrent.RegularReady (Build.readCtx .header v w k)
  readRoom : ReadRoomCurrent (Build.readCtx .header v w k) unread
  own : (fp, allocationBytes) ∈ J.allocs
  stdioD : PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] { y.machine with external := (Build.readCtx .header v w k).mem }
  pristineD : Llama2c.Main.BuildTokenizerSampler.Pristine l { y.machine with external := (Build.readCtx .header v w k).mem }

theorem buildHeaderSetup {l entry H₀ start J x tables fp v p k w} {y : State image}
    (cut : CutState l .tokenizer entry H₀)
    (h : HeaderEntry l entry H₀ start J x tables fp)
    (run₀ : Running x l.tid (Build.block 8 Fn.build_tokenizer.b8 v x.machine.external entryStack))
    (_times : TimersExpired x.machine.external k)
    (args : Build.ReadArgs .header v w k)
    (stored : y.machine.external = Build.pushed v (Build.Field.header.store v k) Build.Field.header.pc)
    (frame80 : TokFrame l entry H₀ (start ++ p) J y.machine 80)
    (physY : AllocatorReplies.PhysicalFacts l y.machine)
    (fileK : FileStateAt l J { y.machine with external := k } fp 0) :
    ∃ pages unread, HeaderSetup l entry H₀ J y v w k fp pages unread := by
  let slot := cut.extra.1
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let outerRsp := S + 8 + 968
  let d := Build.readCtx .header v w k
  have memEq : d.mem = y.machine.external := stored.symm
  have act0 : AtThread l.tid x (readThread .header v x.machine.external) := ⟨h.agrees, run₀⟩
  have actX : AtThread l.tid x (Build.block 8 Fn.build_tokenizer.b8 v x.machine.external entryStack) := ⟨h.agrees, run₀⟩
  have v0 : Llama2c.word v 0 = fp :=
    ((argsOf_get64 _ 0 (by decide)).symm.trans (congrArg (Value.get 64) (headerBlockVal actX 0 (by decide) headerLiveRax))).symm.trans h.fpAt
  have v4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72 :=
    ((argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (readVal act0 4 (by decide) (by decide)))).symm.trans h.frame.rsp
  have v5 : Llama2c.word v 5 = S + 8 + 368 :=
    ((argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (readVal act0 5 (by decide) (by decide)))).symm.trans h.frame.rbp
  have v53 : Llama2c.word v 53 = 0x418078 :=
    (congrArg (Value.get 64) (readVal act0 53 (by decide) (by decide))).symm.trans h.frame.fs
  have v22 : v[22].get 1 = 0 :=
    (congrArg (Value.get 1) (readVal act0 22 (by decide) (by decide))).symm.trans h.frame.df
  have fpEq : Fread.fp d = fp := args.file.trans v0
  have dstEq : Fread.dst d = outerRsp - BitVec.ofNat 64 572 := by
    change Llama2c.word w 7 = _; rw [args.dst]; change Llama2c.word v 5 + 28 = _; rw [v5]; dsimp [outerRsp]; bv_omega
  have sizeEq : Fread.size d = 4 := args.size
  have numSize : (Fread.size d).toNat = 4 := sizeEq ▸ rfl
  have slotEq : Build.slot v = outerRsp - BitVec.ofNat 64 1056 := by
    change Llama2c.word v 4 - 8 = _; rw [v4]; dsimp [outerRsp]; bv_omega
  have spEq : d.rsp = outerRsp - BitVec.ofNat 64 1056 := args.stack.trans slotEq
  have fsEq : Llama2c.word d.args 53 = 0x418078 := (congrArg Prod.fst args.controls).trans v53
  have dfEq : d.args[22].get 1 = 0 := (congrArg (Value.get 1) args.df).trans v22
  have winY : Window d.mem outerRsp 32712 56 := memEq ▸ frame80.heap.window
  have fr : KeptBytes k d.mem [(Build.slot v, 8)] := KeptBytes.store k (Build.slot v) (0x404424#64)
  have winK : Window k outerRsp 32712 56 := winY.of_space fr.space.symm
  have layoutOuter : StdioLayout (heapEnv l) 0x418078 outerRsp 32712 56 := frame80.layout
  let outerCall : Call := ⟨v.set 4 ⟨64, outerRsp⟩, d.mem⟩
  have outerCallRsp : outerCall.rsp = outerRsp := by simp [outerCall, Call.rsp, Llama2c.word]
  obtain ⟨geo, child⟩ := Build.mainNestedWindow (outer := outerCall) (d := d)
    (outerCallRsp.symm ▸ spEq) (outerCallRsp.symm ▸ layoutOuter) (outerCallRsp.symm ▸ winY) (by decide : 1056 + 2208 ≤ 32712)
  have low := winY.low
  have high := winY.high
  have base := layoutOuter.stackBase
  have topOuter : outerRsp.toNat + 56 ≤ AddressSpace.userAddressLimit := slot.top
  have spNat : d.rsp.toNat = outerRsp.toNat - 1056 := by rw [spEq]; exact winY.at_ (k := 1056) (by decide)
  have dstNat : (Fread.dst d).toNat = outerRsp.toNat - 572 := by rw [dstEq]; exact winY.at_ (k := 572) (by decide)
  have wrSlotK : Writable Img.code k (Build.slot v) 8 := slotEq ▸ winK.writeAt (k := 1056) (by decide) (by decide)
  have tag : d.ret = 0x404424 := by
    change memLoad (memStore k (Build.slot v) (0x404424#64)) (Llama2c.word w 4) 64 = _
    rw [args.stack]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wrSlotK
  have ret : d.Returnable := ⟨spEq ▸ winY.readAt (k := 1056) (by decide) (by decide), tag ▸ (by decide)⟩
  obtain ⟨_, own, repK, descK⟩ := fileK.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
  have invY : HeapInv (heapEnv l) d.mem J := memEq ▸ frame80.heap.inv
  have fpTop : fp.toNat + 1264 ≤ AddressSpace.userAddressLimit := invY.1.allocBelowTaskSize own
  have fpLow : fp.toNat + allocationBytes ≤ Memory.userLimit := by
    change fp.toNat + 1264 ≤ 0x800000000000
    have : AddressSpace.userAddressLimit ≤ 0x800000000000 := by decide
    omega
  have fpRW : Readable d.mem fp allocationBytes ∧ Writable Img.code d.mem fp allocationBytes := by
    obtain ⟨regR, hReg, ⟨o, ho⟩, hLo, hHi⟩ := invY.1.allocsGroup (fp, allocationBytes) own
    obtain ⟨rdR, wrR⟩ := invY.2.1.rw regR hReg (by rw [ho]; rfl)
    exact ⟨rdR.sub hLo hHi, wrR.sub hLo hHi⟩
  have fpApart {p_ : Ptr} {n_ : Nat} (foreign : FileHeap.Foreign (heapEnv l) p_ n_) :
      NumDisjoint (fp, allocationBytes) (p_, n_) := alloc_foreign invY own foreign
  have guardSpan : Within (Build.slot v, 8) (windowRange outerRsp 32712 56) :=
    HeapHere.within winK ⟨1056, by decide, by change 8 ≤ 1056 + 56; decide, slotEq⟩
  have away := fpApart layoutOuter.stackForeign
  have loadAwayFromSlot {p_ : Ptr} {bits : Nat} (hlo : p_.toNat + bits / 8 ≤ Memory.userLimit)
      (hdisj : NumDisjoint (p_, bits / 8) (Build.slot v, 8)) :
      memLoad d.mem p_ bits = memLoad k p_ bits := by
    apply fr.load hlo
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact winK.injective.apart hlo wrSlotK.1 hdisj
  have fpWord (off bits : Nat) (fit : off + bits / 8 ≤ allocationBytes) :
      field d.mem fp off bits = field k fp off bits := by
    have hAB : allocationBytes = 1264 := rfl
    have hlo1265 : fp.toNat + 1265 ≤ Memory.userLimit := by
      have : AddressSpace.userAddressLimit + 1 ≤ Memory.userLimit := by decide
      omega
    have addr : (fp + BitVec.ofNat 64 off).toNat = fp.toNat + off := toNat_add_ofNat hlo1265 (by omega : off < 1265)
    have part : Within (fp + BitVec.ofNat 64 off, bits / 8) (fp, allocationBytes) := by
      change fp.toNat ≤ _ ∧ (fp + BitVec.ofNat 64 off).toNat + bits / 8 ≤ fp.toNat + allocationBytes
      rw [addr]; omega
    exact loadAwayFromSlot (by change (fp + BitVec.ofNat 64 off).toNat + bits / 8 ≤ _; rw [addr]; omega)
      (NumDisjoint.within part guardSpan away)
  have words (off bits : Nat) (member : (off, bits) ∈ Musl.Stdio.repWords) :
      field d.mem fp off bits = field k fp off bits :=
    fpWord off bits (Nat.le_trans (Musl.Stdio.repWordsFit _ member).2 (by decide))
  have fileAt : FileRep d.mem fp .tokenizer :=
    repK.words (fr.readable repK.readable) (fr.writable repK.writable)
      (fr.readable repK.bufRead) (fr.writable repK.bufWrite) words
  have put : Writable Img.code d.mem (Fread.dst d) (Fread.size d).toNat := by
    rw [dstEq, sizeEq]; exact winY.writeAt (k := 572) (by decide) (by decide)
  have room := RegularFileRoom.ofStack child (by decide) (.inr rfl) (fpEq ▸ fileAt) (fpEq ▸ fpRW.1)
    (fpEq ▸ fpApart geo.stackForeign) (by omega) (by rw [sizeEq]; change _ + 4 ≤ _; omega) put
  obtain ⟨regTmp, ⟨pages, imgLaunch⟩, _⟩ := tokenizerLaunchFacts l
  have fsY : d.mem.fileSystem = l.initial.external.fileSystem := memEq ▸ frame80.kernel.fileSystem
  have imgY : FileImage d.mem l.ports.tokenizer pages Spec.Llama2c.tokBytes.toList :=
    imgLaunch.preserve fsY (fun pg hp off ho => by rw [memEq]; exact physY.safe.files.2 pg hp off ho)
  have rkc : RefillKernelCurrent d.mem l.ports.tokenizer pages Spec.Llama2c.tokBytes.toList l.initial :=
    ⟨memEq ▸ frame80.heap.sys, fsY, imgY⟩
  obtain ⟨unreadK, cursK⟩ := fileK.cursor
  have cursD : File.Cursor d.mem (Fread.fp d) l.ports.tokenizer Spec.Llama2c.tokBytes.toList 0 unreadK := by
    rw [fpEq]
    refine ⟨cursK.kernel.kept fr, cursK.limit, cursK.cap,
      (words 8 64 (by decide)) ▸ cursK.low,
      by rw [words 8 64 (by decide), words 16 64 (by decide)]; exact cursK.range,
      fun i hi => ?_⟩
    rw [words 8 64 (by decide)]
    rcases repK.readBounds with ⟨z8, z16⟩ | ⟨hLo, hMid, hHi⟩
    · have eq0 := cursK.range
      change (field k fp 16 64).toNat = (field k fp 8 64).toNat + unreadK at eq0
      rw [z8, z16] at eq0; simp at eq0; omega
    · have hAB : allocationBytes = 1264 := rfl
      have bEq : FileKind.tokenizer.buffer fp = fp + 240 := rfl
      have bNat : (FileKind.tokenizer.buffer fp).toNat = fp.toNat + 240 :=
        bEq ▸ toNat_add_ofNat fpLow (by decide : 240 < allocationBytes)
      have rposNat : (field k fp 8 64).toNat + i < fp.toNat + allocationBytes := by
        have eqR := cursK.range
        change (field k fp 16 64).toNat = (field k fp 8 64).toNat + unreadK at eqR
        change (field k fp 16 64).toNat ≤ (FileKind.tokenizer.buffer fp).toNat + 1024 at hHi
        omega
      have addr := toNat_add_ofNat (a := field k fp 8 64) (n := unreadK) cursK.low hi
      have part : Within (field k fp 8 64 + BitVec.ofNat 64 i, 1) (fp, allocationBytes) := by
        change fp.toNat ≤ _ ∧ (field k fp 8 64 + BitVec.ofNat 64 i).toNat + 1 ≤ fp.toNat + allocationBytes
        change (FileKind.tokenizer.buffer fp).toNat ≤ (field k fp 8 64).toNat at hLo
        rw [addr]; omega
      exact (loadAwayFromSlot (by change (field k fp 8 64 + BitVec.ofNat 64 i).toNat + 1 ≤ _; rw [addr]; omega)
        (NumDisjoint.within part guardSpan away)).trans (cursK.byte i hi)
  have tlsH := memEq ▸ frame80.heap.errno
  have errnoEq : Musl.errnoSlotOf d.args d.mem = 0x4180ac := by
    unfold Musl.errnoSlotOf Musl.errnoSlot
    change memLoad d.mem (Llama2c.word d.args 53) 64 + 52 = 0x4180ac
    rw [fsEq, tlsH.2.1]; decide
  have thread : Tls d.mem (Llama2c.word d.args 53) d.rsp 2208 1112 := by
    have errSlot : Musl.errnoSlot d.mem (Llama2c.word d.args 53) = 0x4180ac := errnoEq
    refine ⟨fsEq ▸ tlsH.1, fsEq ▸ ⟨by decide, .inl (by rw [spNat]; change 0x418078 + 8 ≤ outerRsp.toNat - 1056 - 2208; omega)⟩,
      errSlot ▸ tlsH.2.2.2, errSlot ▸ ⟨by decide, .inl (by rw [spNat]; change 0x4180ac + 4 ≤ outerRsp.toNat - 1056 - 2208; omega)⟩⟩
  have gap {p_ : Ptr} {n_ : Nat} (foreign : FileHeap.Foreign (heapEnv l) p_ n_) :
      NumDisjoint (p_, n_) (Fread.fp d, allocationBytes) := fpEq ▸ (fpApart foreign).symm
  have current : RegularRefillCurrent d 1112 l.initial l.ports.tokenizer pages Spec.Llama2c.tokBytes.toList d.mem := by
    refine ⟨rkc, rfl, room.rep, memEq ▸ tokenizerUnmapped physY,
      ⟨unreadK, by simpa using cursK.limit,
        Nat.zero_add unreadK ▸ show Llama2c.ReadCheckpoint.FileOffset d.mem 4 l.ports.tokenizer (0 + unreadK) from cursK.kernel.kept fr⟩,
      thread, ?_, ?_, ?_, rfl, rfl⟩
    · rw [fsEq]; exact gap ⟨_, layoutOuter.dataSeg, by decide, by decide⟩
    · change NumDisjoint (Llama2c.word d.args 53, 8) (Musl.errnoSlotOf d.args d.mem, 4)
      rw [fsEq, errnoEq]; unfold NumDisjoint; decide
    · change NumDisjoint (Musl.errnoSlotOf d.args d.mem, 4) (Fread.fp d, allocationBytes)
      rw [errnoEq]; exact gap ⟨_, layoutOuter.dataSeg, by decide, by decide⟩
  have staticBelow : dataBase + dataLen ≤ d.rsp.toNat - 2208 := by
    rw [spNat]; unfold dataBase dataLen; omega
  have dataDest : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.dst d, (Fread.size d).toNat) := by
    left; change (BitVec.ofNat 64 dataBase).toNat + dataLen ≤ (Fread.dst d).toNat
    have hdb : (BitVec.ofNat 64 dataBase).toNat = dataBase := by decide
    rw [hdb, dstNat]; unfold dataBase dataLen; omega
  have tpDest : NumDisjoint (Llama2c.word d.args 53, 8) (Fread.dst d, (Fread.size d).toNat) := by
    left; rw [fsEq]; change 0x418078 + 8 ≤ (Fread.dst d).toNat; omega
  have staticFile := gap layoutOuter.data
  have slabDest : NumDisjoint ((0x416fa0 : Ptr), 0x1220) (Fread.dst d, (Fread.size d).toNat) := by
    left; change 0x416fa0 + 0x1220 ≤ (Fread.dst d).toNat; omega
  have slabFile := gap ⟨_, layoutOuter.dataSeg, Nat.le_refl _, Nat.le_refl _⟩
  have whole : Writable Img.code d.mem (Fread.fp d) allocationBytes := fpEq ▸ fpRW.2
  have en := room.entry args.one (sizeEq ▸ (by decide))
  have ready := current.regular room whole en ret dfEq (by omega) regTmp File.frozenOffsetBound
    staticBelow dataDest tpDest staticFile (fpEq ▸ fpTop) (by omega) (by omega)
  have readRoom := stackReadRoomCurrent room current cursD whole en staticBelow dataDest tpDest staticFile (by omega) (by omega)
  -- Transport `PipeStdioInv` and `Pristine` across the single CALL return-word push `fr : KeptBytes k d.mem [(Build.slot v, 8)]`
  have slotNat : (Build.slot v).toNat = outerRsp.toNat - 1056 := slotEq ▸ winK.at_ (k := 1056) (by decide)
  have staticAway (p_ : Ptr) (n_ : Nat) (hHi : p_.toNat + n_ ≤ 0x4181c0) :
      memLoad d.mem p_ (8 * n_) = memLoad k p_ (8 * n_) :=
    loadAwayFromSlot (by have : (0x4181c0 : Nat) ≤ Memory.userLimit := (by decide); omega)
      (.inl (by change p_.toNat + (8 * n_) / 8 ≤ (Build.slot v).toNat; rw [slotNat]; omega))
  have staticLoad (p_ : Ptr) (bits : Nat) (hHi : p_.toNat + bits / 8 ≤ 0x4181c0) :
      memLoad d.mem p_ bits = memLoad k p_ bits :=
    loadAwayFromSlot (by have : (0x4181c0 : Nat) ≤ Memory.userLimit := (by decide); omega)
      (.inl (by change p_.toNat + bits / 8 ≤ (Build.slot v).toNat; rw [slotNat]; omega))
  have stK := fileK.stdio
  have stdioD : PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] { y.machine with external := d.mem } := by
    refine ⟨stK.staticIn.ofFields fr.space (fun off bits h => staticLoad _ _ (by
        have hle : off + bits / 8 ≤ 232 := h
        have ha := toNat_add_ofNat (a := stdin) (n := 233) (by decide) (i := off) (by omega)
        have hSt : stdin.toNat = 0x417120 := by decide
        rw [ha]; omega)),
      stK.staticOut.ofFields fr.space (fun off bits h => staticLoad _ _ (by
        have hle : off + bits / 8 ≤ 232 := h
        have ha := toNat_add_ofNat (a := stdout) (n := 233) (by decide) (i := off) (by omega)
        have hSt : stdout.toNat = 0x417220 := by decide
        rw [ha]; omega)),
      stK.staticErr.ofFields fr.space (fun off bits h => staticLoad _ _ (by
        have hle : off + bits / 8 ≤ 232 := h
        have ha := toNat_add_ofNat (a := stderr) (n := 233) (by decide) (i := off) (by omega)
        have hSt : stderr.toNat = 0x417020 := by decide
        rw [ha]; omega)),
      fun pair hp => ⟨fr.readable (stK.references pair hp).1, (staticLoad pair.1 64 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (stK.references pair hp).2⟩,
      (FreadKernelKeep.kept fr).pipeFrame { y.machine with external := k } rfl stK.pipes,
      (staticLoad (stderr + 144) 32 (by decide)).trans stK.stderrLbf,
      ⟨fr.readable stK.noThreads.1, (staticLoad 0x417361 8 (by decide)).trans stK.noThreads.2⟩,
      ⟨fr.readable stK.needLocks.1, (staticLoad 0x417363 8 (by decide)).trans stK.needLocks.2⟩,
      ⟨fr.readable stK.listLock.1, (staticLoad 0x4177b8 32 (by decide)).trans stK.listLock.2⟩,
      ⟨fr.readable stK.listHead.1, fr.writable stK.listHead.2⟩,
      ?_, stK.distinct, stK.kinds, stK.two, ?_, ?_, ?_, ?_, ?_⟩
    · have hHead := staticLoad 0x4177c0 64 (by decide)
      have hL := stK.links
      simp only [Linked] at hL ⊢
      rw [hHead, fpWord 104 64 (by decide), fpWord 112 64 (by decide)]
      exact hL
    · intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨.inr rfl, own, fileAt, (FreadKernelKeep.kept (l := l) fr).desc 4 _ descK⟩
    · intro g hg g' hg' hne
      obtain rfl := List.mem_singleton.mp hg; obtain rfl := List.mem_singleton.mp hg'; exact (hne rfl).elim
    · intro g hg r hr
      exact Apart.of_space' fr.space (stK.staticApart g hg r hr)
    · obtain ⟨nIn, bufIn, hBuf, hEqIn⟩ := stK.input
      have h8 := staticLoad (stdin + 8#64) 64 (by decide)
      have h16 := staticLoad (stdin + 16#64) 64 (by decide)
      have hPipes : Spec.Llama2c.pipeBytes { y.machine with external := d.mem } l.ports.source =
          Spec.Llama2c.pipeBytes { y.machine with external := k } l.ports.source := by
        unfold Spec.Llama2c.pipeBytes KernelData.pipe?; dsimp only; rw [(FreadKernelKeep.kept (l := l) fr).pipes]
      refine ⟨nIn, bufIn, ⟨by unfold field; dsimp only; rw [h8, h16]; exact hBuf.extent,
        fun hne => by unfold field; dsimp only; rw [h8]; exact fr.readable (hBuf.readable hne), fun i hi => ?_⟩, hPipes ▸ hEqIn⟩
      unfold field; dsimp only; rw [h8]
      rcases stK.staticIn.readBounds with ⟨z8, z16⟩ | ⟨hLoIn, hMidIn, hHiIn⟩
      · have ext0 := hBuf.extent; rw [z8, z16] at ext0; simp at ext0; omega
      · have hExt : (field k stdin 16 64).toNat = (field k stdin 8 64).toNat + bufIn.length := hBuf.extent
        have hHiIn' : (field k stdin 16 64).toNat ≤ (Musl.Stdio.FileKind.stdin.buffer stdin).toNat + 1024 := hHiIn
        have hBufHi : (Musl.Stdio.FileKind.stdin.buffer stdin).toNat + 1024 ≤ 0x4181c0 := by decide
        have hLowIn : (field k stdin 8 64).toNat + bufIn.length ≤ Memory.userLimit := by
          have : (0x4181c0 : Nat) ≤ Memory.userLimit := (by decide)
          omega
        have addrIn := toNat_add_ofNat hLowIn hi
        have hEndIn : (field k stdin 8 64 + BitVec.ofNat 64 i).toNat + 1 ≤ 0x4181c0 := by
          rw [addrIn]; omega
        exact (staticLoad _ 8 hEndIn).trans (hBuf.bytes i hi)
    · have hB := stK.budget
      have hPipes : Spec.Llama2c.pipeBytes { y.machine with external := d.mem } l.ports.sink =
          Spec.Llama2c.pipeBytes { y.machine with external := k } l.ports.sink := by
        unfold Spec.Llama2c.pipeBytes KernelData.pipe?; dsimp only; rw [(FreadKernelKeep.kept (l := l) fr).pipes]
      unfold CutCharge stdoutPending stderrPending filePending at hB ⊢
      dsimp only at hB ⊢
      rw [hPipes, staticLoad (0x417220 + 40) 64 (by decide), staticLoad (0x417220 + 56) 64 (by decide),
        staticLoad (0x417020 + 40) 64 (by decide), staticLoad (0x417020 + 56) 64 (by decide)]
      exact hB
  have pristineD : Llama2c.Main.BuildTokenizerSampler.Pristine l { y.machine with external := d.mem } := by
    have hP (id : PipeId) : Spec.Llama2c.pipeBytes { y.machine with external := d.mem } id =
        Spec.Llama2c.pipeBytes { y.machine with external := k } id := by
      unfold Spec.Llama2c.pipeBytes KernelData.pipe?; dsimp only; rw [(FreadKernelKeep.kept (l := l) fr).pipes]
    exact fileK.pristine.ofFields (hP _) (hP _)
      (by unfold field; dsimp only; rw [staticLoad (stdin + 8#64) 64 (by decide), staticLoad (stdin + 16#64) 64 (by decide)]; exact fileK.pristine.empty)
      (fun f hf off hoff => by
        unfold field; dsimp only
        apply staticLoad
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hoff
        rcases hf with rfl | rfl <;> rcases hoff with rfl | rfl <;> decide)
  exact ⟨pages, unreadK, ⟨room, current, cursD, whole, en, ret, dfEq, fpEq, dstEq, sizeEq, spEq, fsEq, errnoEq,
    staticBelow, dataDest, tpDest, staticFile, slabDest, slabFile, geo,
    fpEq ▸ fpTop, by rw [dstNat, numSize]; omega, by rw [spNat]; omega,
    by rw [spNat, dstNat]; omega, by rw [dstNat, numSize, spNat]; omega, ready, readRoom, own, stdioD, pristineD⟩⟩

/-! ## FILE list-link preservation across `FreadCurrent.regularSpec` -/

theorem linksPreserved {l : Launch} {c above initial id pages bytes o log}
    (h : RegularFileRoom c above .tokenizer) (geo : StdioLayout (heapEnv l) 0x418078 c.rsp 2208 above)
    (start : RegularRefillCurrent c above initial id pages bytes c.mem)
    (whole : Writable Img.code c.mem (Fread.fp c) allocationBytes) (ready : FreadCurrent.RegularReady c)
    (below : dataBase + dataLen ≤ c.rsp.toNat - 2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.dst c, (Fread.size c).toNat))
    (tpDest : NumDisjoint (Llama2c.word c.args 53, 8) (Fread.dst c, (Fread.size c).toNat))
    (dataFile : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.fp c, allocationBytes))
    (slabDest : NumDisjoint ((0x416fa0 : Ptr), 0x1220) (Fread.dst c, (Fread.size c).toNat))
    (slabFile : NumDisjoint ((0x416fa0 : Ptr), 0x1220) (Fread.fp c, allocationBytes))
    (fixed : Musl.errnoSlotOf c.args c.mem = 0x4180ac)
    (post : FreadCurrent.regularSpec.post c o log) :
    field o.store (Fread.fp c) 104 64 = field c.mem (Fread.fp c) 104 64 ∧
    field o.store (Fread.fp c) 112 64 = field c.mem (Fread.fp c) 112 64 := by
  have modeRet := File.retainStreams h geo slabDest slabFile (fun _ hw => File.modeStreamWrite h hw)
  have bufRet := h.retained below dataDest dataFile
  have rdLink (off : Nat) (ho : off = 104 ∨ off = 112) : (Fread.fp c + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := by
    have ha := toNat_add_ofNat h.allocated.1 (i := off) (by change off < 1264; omega)
    have hfl := h.allocated.1; change (Fread.fp c).toNat + 1264 ≤ Memory.userLimit at hfl
    rw [ha]; omega
  have keepLink {m m' : KernelData} {W : List Range} (view : Memory.space m = Memory.space c.mem)
      (ld : ∀ ptr bits, ptr.toNat + bits / 8 ≤ Memory.userLimit →
        (∀ w ∈ W, Apart m ptr (bits / 8) w.1 w.2) → memLoad m' ptr bits = memLoad m ptr bits)
      (ret : RegularRetained c.mem (Fread.fp c) [⟨Fread.fp c, .tokenizer⟩] W) :
      field m' (Fread.fp c) 104 64 = field m (Fread.fp c) 104 64 ∧
      field m' (Fread.fp c) 112 64 = field m (Fread.fp c) 112 64 :=
    ⟨ld _ 64 (rdLink 104 (.inl rfl)) (fun w hw => by
        change Apart m (Fread.fp c + 104#64) 8 w.1 w.2
        exact Apart.of_space' view (ret.links ⟨Fread.fp c, .tokenizer⟩ List.mem_cons_self 104 (by decide) w hw)),
     ld _ 64 (rdLink 112 (.inr rfl)) (fun w hw => by
        change Apart m (Fread.fp c + 112#64) 8 w.1 w.2
        exact Apart.of_space' view (ret.links ⟨Fread.fp c, .tokenizer⟩ List.mem_cons_self 112 (by decide) w hw))⟩
  have modeLink {m u} (view : Memory.space m = Memory.space c.mem) (mode : Fread.ModeResult c m u) :
      field u.store (Fread.fp c) 104 64 = field m (Fread.fp c) 104 64 ∧
      field u.store (Fread.fp c) 112 64 = field m (Fread.fp c) 112 64 :=
    keepLink view (fun _ _ => mode.exactFrame.load) modeRet
  have stepLink {n m prior a u rs} (past : FreadCurrent.History c n m prior) (step : FreadCurrent.RefillStep c n m a u rs) :
      field u.store (Fread.fp c) 104 64 = field m (Fread.fp c) 104 64 ∧
      field u.store (Fread.fp c) 112 64 = field m (Fread.fp c) 112 64 := by
    obtain ⟨oriented, mode, v, loop, child⟩ := step.oriented
    obtain ⟨bound, here⟩ := start.history h whole ready.entry below dataDest tpDest dataFile past
    have live := here.oriented h mode child
    have lt : n.toNat < (Fread.size c).toNat := by
      apply Nat.lt_of_le_of_ne bound
      intro eq; apply step.ready.input.positive
      rw [child.count, BitVec.eq_of_toNat_eq eq, BitVec.sub_self]; rfl
    have bufEq : a.buf = regularBuf c := by
      have b := step.ready.input.buffer; rw [child.file, live.file.buf] at b; exact b.symm
    have fs := callbackFS loop child
    have tls : Tls a.caller.mem (Llama2c.word a.caller.args 53) c.rsp 2208 above := fs ▸ live.tls
    have cbRet := File.retainStreams h geo slabDest slabFile (W := ReadFile.footprint a.caller a.buf) (fun w hw => by
      rcases h.callbackFields child lt w (bufEq ▸ hw) with st | out | fld | err
      · left
        change (c.rsp - BitVec.ofNat 64 2208).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (c.rsp - BitVec.ofNat 64 2208).toNat + (2208 + above)
        rw [h.window.base]; have := h.window.low; omega
      · exact .inr (.inl ⟨by dsimp; omega, out.2⟩)
      · exact .inr (.inr (.inl fld))
      · have prep := (callbackPreparedTls (buf := regularBuf c) child (h.window.of_space live.view) tls).2
        rw [prep, fs, live.errnoEntry, fixed] at err
        exact .inr (.inr (.inr err)))
    have h1 := modeLink here.view mode
    have link : KeptBytes oriented.store a.caller.mem [(Fread.childSlot c, 8)] := child.memory ▸ KeptBytes.store _ _ _
    have h2 : field a.caller.mem (Fread.fp c) 104 64 = field oriented.store (Fread.fp c) 104 64 ∧
        field a.caller.mem (Fread.fp c) 112 64 = field oriented.store (Fread.fp c) 112 64 :=
      ⟨link.load (rdLink 104 (.inl rfl)) (fun w hw => by
          obtain rfl := List.mem_singleton.mp hw
          exact Apart.of_space' (mode.frame.space.trans here.view) (modeRet.links ⟨Fread.fp c, .tokenizer⟩ List.mem_cons_self 104 (by decide) _ List.mem_cons_self)),
       link.load (rdLink 112 (.inr rfl)) (fun w hw => by
          obtain rfl := List.mem_singleton.mp hw
          exact Apart.of_space' (mode.frame.space.trans here.view) (modeRet.links ⟨Fread.fp c, .tokenizer⟩ List.mem_cons_self 112 (by decide) _ List.mem_cons_self))⟩
    have h3 := keepLink live.view (ReadFileCurrent.timerPostMemory step.result step.ready).2 cbRet
    exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
  have histLink : ∀ {n m rs}, FreadCurrent.History c n m rs →
      field m (Fread.fp c) 104 64 = field c.mem (Fread.fp c) 104 64 ∧
      field m (Fread.fp c) 112 64 = field c.mem (Fread.fp c) 112 64 := by
    intro n m rs past
    induction past with
    | start init =>
      have memFp : Fread.represented [⟨Fread.fp c, .tokenizer⟩] (Fread.fp c) :=
        .inr (.inr (.inr ⟨_, List.mem_cons_self, rfl⟩))
      exact ⟨init.fieldEq ready.entry bufRet h.rep memFp 104 64 (by decide) (by decide) (.inr (by decide)),
             init.fieldEq ready.entry bufRet h.rep memFp 112 64 (by decide) (by decide) (.inr (by decide))⟩
    | next prev step _ ih =>
      have s := stepLink prev step
      exact ⟨s.1.trans ih.1, s.2.trans ih.2⟩
  obtain ⟨nominal, _, res, _, finalTimes, _⟩ := post
  have loadFin (p_ : Ptr) : memLoad o.store p_ 64 = memLoad nominal.store p_ 64 :=
    Musl.memLoad_of_memory finalTimes.memory.1 finalTimes.memory.2.1 p_ 64
  have nomLink : field nominal.store (Fread.fp c) 104 64 = field c.mem (Fread.fp c) 104 64 ∧
      field nominal.store (Fread.fp c) 112 64 = field c.mem (Fread.fp c) 112 64 := by
    cases res with
    | full past _ => exact histLink past
    | sticky past _ stopped _ =>
      obtain ⟨_, mode, _, store⟩ := stopped
      have h1 := histLink past
      have h2 := modeLink (start.history h whole ready.entry below dataDest tpDest dataFile past).2.view mode
      rw [store]; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    | stopped past _ step _ store _ =>
      have h1 := histLink past
      have h2 := stepLink past step
      rw [store]; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  exact ⟨(loadFin _).trans nomLink.1, (loadFin _).trans nomLink.2⟩

/-! ## Public theorems: `headerReadReady` and `headerReadPost` -/

/-- **Header `fread` readiness (B3)** on `FreadCurrent.RegularReady`, with zero
    `SingleSpaceId` / global `CodeApart` requirement. -/
theorem headerReadReady {l entry H₀ start J x tables fp v p k w} {y : State image}
    (cut : CutState l .tokenizer entry H₀)
    (h : HeaderEntry l entry H₀ start J x tables fp)
    (run₀ : Running x l.tid (Build.block 8 Fn.build_tokenizer.b8 v x.machine.external entryStack))
    (times : TimersExpired x.machine.external k)
    (args : Build.ReadArgs .header v w k)
    (stored : y.machine.external = Build.pushed v (Build.Field.header.store v k) Build.Field.header.pc)
    (frame80 : TokFrame l entry H₀ (start ++ p) J y.machine 80)
    (physY : AllocatorReplies.PhysicalFacts l y.machine)
    (fileK : FileStateAt l J { y.machine with external := k } fp 0) :
    FreadCurrent.RegularReady (Build.readCtx .header v w k) := by
  obtain ⟨_, _, setup⟩ := buildHeaderSetup cut h run₀ times args stored frame80 physY fileK
  exact setup.ready

/-- **Header `fread` postcondition (B3)** on `FreadCurrent.regularSpec`, proving
    `TokMem`, `BytesKept K`, `PipeStdioInv`, short-read `ExitFile.consumed`, and
    full-read `FileStateAt ... 4` + exact header bytes. -/
theorem headerReadPost {l entry H₀ start J x tables fp v p k w} {y : State image} {out rs} (K : List Range)
    (cut : CutState l .tokenizer entry H₀)
    (h : HeaderEntry l entry H₀ start J x tables fp)
    (run₀ : Running x l.tid (Build.block 8 Fn.build_tokenizer.b8 v x.machine.external entryStack))
    (times : TimersExpired x.machine.external k)
    (args : Build.ReadArgs .header v w k)
    (stored : y.machine.external = Build.pushed v (Build.Field.header.store v k) Build.Field.header.pc)
    (hK : ∀ r ∈ K, InWindow (reg (atPrefix l entry) .rsp + 8 + 968) 1048 56 r ∧
      NumDisjoint r (Build.Field.header.dst v k, (Build.Field.header.size v).toNat))
    (frame80 : TokFrame l entry H₀ (start ++ p) J y.machine 80)
    (physY : AllocatorReplies.PhysicalFacts l y.machine)
    (fileK : FileStateAt l J { y.machine with external := k } fp 0)
    (post : FreadCurrent.regularSpec.post (Build.readCtx .header v w k) out rs) :
    TokMem l entry J out.store ∧
    BytesKept y.machine.external out.store K ∧
    PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] { y.machine with external := out.store } ∧
    (Llama2c.word out.values 0 = 0 → ExitFile.consumed out.store fp) ∧
    (Llama2c.word out.values 0 = 1 →
      FileStateAt l J { y.machine with external := out.store } fp 4 ∧
      ∀ i < 4, memLoad out.store (Build.Field.header.dst v k + BitVec.ofNat 64 i) 8 =
        (Spec.Llama2c.tokBytes.toList.getD i 0).toBitVec) := by
  obtain ⟨pages, unread, setup⟩ := buildHeaderSetup cut h run₀ times args stored frame80 physY fileK
  let slot := cut.extra.1
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let outerRsp := S + 8 + 968
  let d := Build.readCtx .header v w k
  have memEq : d.mem = y.machine.external := stored.symm
  have winD : Window d.mem outerRsp 32712 56 := memEq ▸ frame80.heap.window
  have invD : HeapInv (heapEnv l) d.mem J := memEq ▸ frame80.heap.inv
  have low := winD.low
  have high := winD.high
  have baseLo : 0x419000 ≤ outerRsp.toNat - 32712 := frame80.layout.stackBase
  have spNat : d.rsp.toNat = outerRsp.toNat - 1056 := setup.spEq ▸ winD.at_ (k := 1056) (by decide)
  have sp256Nat : (d.rsp - 256).toNat = outerRsp.toNat - 1312 := by
    have e : d.rsp - 256 = outerRsp - 1312 := by rw [setup.spEq, BitVec.sub_sub]; rfl
    rw [e]; exact winD.at_ (k := 1312) (by decide)
  have dstNat : (Fread.dst d).toNat = outerRsp.toNat - 572 := setup.dstEq ▸ winD.at_ (k := 572) (by decide)
  have size4 : (Fread.size d).toNat = 4 := setup.sizeEq ▸ rfl
  have fpLow : fp.toNat + allocationBytes ≤ Memory.userLimit := by
    have h1 := setup.fpTop
    rw [setup.fpEq] at h1
    have h2 : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
    change fp.toNat + 1264 ≤ Memory.userLimit
    omega
  have wLow : ∀ r ∈ freadWrites d, r.1.toNat + r.2 ≤ Memory.userLimit := by
    intro r hr
    simp only [freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · dsimp only; rw [sp256Nat]; omega
    · rw [setup.fpEq]; exact fpLow
    · dsimp only; rw [dstNat, size4]; omega
    · rw [setup.errnoEq]; decide
  have apartFread {a_ : Ptr} {len : Nat} (hlo : a_.toNat + len ≤ Memory.userLimit)
      (hSp : NumDisjoint (a_, len) (d.rsp - 256, 256))
      (hFp : NumDisjoint (a_, len) (fp, allocationBytes))
      (hDst : NumDisjoint (a_, len) (Fread.dst d, 4))
      (hErr : NumDisjoint (a_, len) (0x4180ac, 4)) :
      ∀ r ∈ freadWrites d, Apart d.mem a_ len r.1 r.2 := by
    intro r hr
    apply winD.injective.apart hlo (wLow r hr)
    simp only [freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hSp
    · rw [setup.fpEq]; exact hFp
    · rw [size4]; exact hDst
    · rw [setup.errnoEq]; exact hErr
  have hFsApart : ∀ r ∈ freadWrites d, Apart d.mem (Llama2c.word d.args 53) 8 r.1 r.2 := by
    rw [setup.fsEq]
    exact apartFread (by decide) (.inl (by rw [sp256Nat]; change 0x418078 + 8 ≤ outerRsp.toNat - 1312; omega))
      (by simpa only [setup.fsEq, setup.fpEq] using setup.refill.tpFile)
      (.inl (by rw [dstNat]; change 0x418078 + 8 ≤ outerRsp.toNat - 572; omega))
      (by unfold NumDisjoint; decide)
  obtain ⟨frOut, viewOut⟩ := FreadCurrent.freadCurrent_frame setup.ready (by rw [spNat]; omega)
    (by rw [spNat]; omega) (setup.fpEq ▸ fpLow) (by rw [dstNat, size4]; omega) hFsApart post
  have kkOut := freadCurrent_kernelKeep (l := l) post
  obtain ⟨repOut, onFull, onZero⟩ := progressResult setup.readRoom setup.ready setup.refill.toRefillKernelCurrent setup.room.rep setup.cursor post
  rw [setup.fpEq] at repOut onZero
  have fpStackGap : NumDisjoint (fp, allocationBytes) (windowRange outerRsp 32712 56) :=
    alloc_foreign invD setup.own frame80.layout.stackForeign
  have fpDataGap : NumDisjoint (fp, allocationBytes) (0x416fa0, 0x1220) :=
    alloc_foreign invD setup.own ⟨_, frame80.layout.dataSeg, Nat.le_refl _, Nat.le_refl _⟩
  -- Helper: any readable range with NumDisjoint from all 4 freadWrites keeps its bytes & loads
  have keepRangeBytes {a_ : Ptr} {len : Nat} (rd : Readable d.mem a_ len)
      (hSp : NumDisjoint (a_, len) (d.rsp - 256, 256))
      (hFp : NumDisjoint (a_, len) (fp, allocationBytes))
      (hDst : NumDisjoint (a_, len) (Fread.dst d, 4))
      (hErr : NumDisjoint (a_, len) (0x4180ac, 4)) :
      ∀ i < len, memByte out.store (a_ + BitVec.ofNat 64 i) = memByte d.mem (a_ + BitVec.ofNat 64 i) := by
    intro i hi
    have addr := toNat_add_ofNat rd.1 hi
    have hlo1 : (a_ + BitVec.ofNat 64 i).toNat < Memory.userLimit := by rw [addr]; have := rd.1; omega
    have hm1 : Mapped d.mem (a_ + BitVec.ofNat 64 i) 1 := Mapped.of_readable (rd.sub (by rw [addr]; omega) (by rw [addr]; omega))
    have hap := apartFread rd.1 hSp hFp hDst hErr
    exact frOut.bytes _ hlo1 (hm1.2 0 (by decide)) (fun r hr =>
      ((hap r hr).symm.sub rd.1 (by rw [addr]; omega) (by rw [addr]; omega)).symm)
  have keepLoad {a_ : Ptr} {bits : Nat} (rd : Readable d.mem a_ (bits / 8))
      (hSp : NumDisjoint (a_, bits / 8) (d.rsp - 256, 256))
      (hFp : NumDisjoint (a_, bits / 8) (fp, allocationBytes))
      (hDst : NumDisjoint (a_, bits / 8) (Fread.dst d, 4))
      (hErr : NumDisjoint (a_, bits / 8) (0x4180ac, 4)) :
      memLoad out.store a_ bits = memLoad d.mem a_ bits :=
    frOut.load (Mapped.of_readable rd) (apartFread rd.1 hSp hFp hDst hErr)
  -- Helper for any range in [0x416fa0, 0x4180ac)
  have dataSegKeep {a_ : Ptr} {bits : Nat} (rd : Readable d.mem a_ (bits / 8))
      (hLo : 0x416fa0 ≤ a_.toNat) (hHi : a_.toNat + bits / 8 ≤ 0x4180ac) :
      memLoad out.store a_ bits = memLoad d.mem a_ bits := by
    have part : Within (a_, bits / 8) (0x416fa0, 0x1220) := ⟨hLo, by change a_.toNat + bits / 8 ≤ 0x416fa0 + 0x1220; omega⟩
    exact keepLoad rd (.inl (by change a_.toNat + bits / 8 ≤ (d.rsp - 256).toNat; rw [sp256Nat]; omega))
      (NumDisjoint.within part ⟨Nat.le_refl _, Nat.le_refl _⟩ fpDataGap.symm)
      (.inl (by change a_.toNat + bits / 8 ≤ (Fread.dst d).toNat; rw [dstNat]; omega)) (.inl hHi)
  -- 1. BytesKept y.machine.external out.store K
  have dstHeaderEq : Build.Field.header.dst v k = Fread.dst d := args.dst.symm
  have keptK : BytesKept y.machine.external out.store K := by
    intro r hr i hi
    obtain ⟨hIn, hDisjDst⟩ := hK r hr
    rw [dstHeaderEq, show (Build.Field.header.size v).toNat = 4 from rfl] at hDisjDst
    obtain ⟨j, hj, hn, hEq⟩ := hIn
    have rNat : r.1.toNat = outerRsp.toNat - j := hEq ▸ winD.at_ (by omega)
    have rdR : Readable d.mem r.1 r.2 := hEq ▸ winD.readAt (by omega) hn
    have part : Within r (windowRange outerRsp 32712 56) := HeapHere.within winD ⟨j, by omega, hn, hEq⟩
    have hSp : NumDisjoint r (d.rsp - 256, 256) := .inr (by rw [sp256Nat, rNat]; omega)
    have hFp : NumDisjoint r (fp, allocationBytes) := NumDisjoint.within part ⟨Nat.le_refl _, Nat.le_refl _⟩ fpStackGap.symm
    have hErr : NumDisjoint r (0x4180ac, 4) := .inr (by change 0x4180ac + 4 ≤ r.1.toNat; rw [rNat]; omega)
    have hb := keepRangeBytes rdR hSp hFp hDisjDst hErr i hi
    rw [← memEq]; exact hb
  -- 2. HeapInv and HeapHere on out.store
  have heapSafeW : ∀ r ∈ freadWrites d, r.1.toNat + r.2 ≤ Memory.userLimit ∧ ∀ f ∈ J.fields, NumDisjoint f.range r := by
    intro r hr
    refine ⟨wLow r hr, ?_⟩
    simp only [freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have inW : InWindow outerRsp 32712 56 (d.rsp - 256, 256) :=
        ⟨1312, by decide, by change 256 ≤ 1312 + 56; decide, by rw [setup.spEq, BitVec.sub_sub]; rfl⟩
      exact (frame80.heap.windowSafe inW).2.1
    · rw [setup.fpEq]
      exact (allocSafe invD setup.own ⟨Nat.le_refl _, Nat.le_refl _⟩
        (by simpa only [setup.fsEq, setup.fpEq] using setup.refill.tpFile) fpLow).2.1
    · have inW : InWindow outerRsp 32712 56 (Fread.dst d, (Fread.size d).toNat) :=
        ⟨572, by decide, by change (Fread.size d).toNat ≤ 572 + 56; rw [size4]; decide, setup.dstEq⟩
      exact (frame80.heap.windowSafe inW).2.1
    · rw [setup.errnoEq]
      exact fun f hf => fieldApart invD.1.layout frame80.heap.errnoOff hf
  have invOut : HeapInv (heapEnv l) out.store J := by
    have rd {p_ n_} (a_ : Readable d.mem p_ n_) : Readable out.store p_ n_ := ⟨a_.1, Accessible.of_space' viewOut a_.2⟩
    have wr {p_ n_} (a_ : Writable (heapEnv l).code d.mem p_ n_) : Writable (heapEnv l).code out.store p_ n_ :=
      ⟨a_.1, Accessible.of_space' viewOut a_.2.1, fun q hq => Apart.of_space' viewOut (a_.2.2 q hq)⟩
    have mem := invD.2.1
    have data := invD.2.2
    refine ⟨invD.1, ⟨?_, fun regR hReg yes => ⟨rd (mem.rw regR hReg yes).1, wr (mem.rw regR hReg yes).2⟩,
      rd mem.ctxRW.1, wr mem.ctxRW.2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      have fld := mem.fields f hf
      have width : 8 * f.width / 8 = f.width := by omega
      refine ⟨rd fld.1, (frOut.load (n := 8 * f.width) (by rw [width]; exact Mapped.of_readable fld.1) ?_).trans fld.2⟩
      rw [width]; exact fun r hr => winD.injective.apart fld.1.1 (heapSafeW r hr).1 ((heapSafeW r hr).2 f hf)
    · rw [viewOut]; exact data.budget
    · intro regR hReg x_ lo_ hi_ p_ off_ found
      rw [kkOut.fs]; exact data.noFile regR hReg x_ lo_ hi_ p_ off_ (viewOut ▸ found)
    · intro regR hReg x_ lo_ hi_; rw [viewOut]; exact data.regionsAnon regR hReg x_ lo_ hi_
    · intro x_ hx_
      obtain ⟨pos_, cov⟩ := data.foreignMapped x_ hx_
      exact ⟨pos_, fun i hi => viewOut ▸ cov i hi⟩
    · intro sp actual
      obtain ⟨old, initial_, _⟩ := (memEq ▸ frame80.heap.sys).space
      have selected : sp = old := by
        have hv : (out.store.currentSpace?).getD {} = (d.mem.currentSpace?).getD {} := viewOut
        rw [actual, initial_] at hv
        exact hv
      exact selected ▸ data.brk old initial_
  have sysOut : HeapSys out.store := by
    -- Derived directly from FreadCurrent.regularSpec: either full, sticky, or stopped preserves RefillKernelCurrent
    obtain ⟨nominal, _, res, _, finalTimes, _⟩ := post
    have nomSys : RefillKernelCurrent nominal.store l.ports.tokenizer pages Spec.Llama2c.tokBytes.toList l.initial := by
      cases res with
      | full past _ => exact (progressHistory setup.readRoom setup.ready setup.refill.toRefillKernelCurrent setup.room.rep setup.cursor past).toRefillKernelCurrent
      | sticky past lt stopped _ =>
        obtain ⟨_, mode, _, store⟩ := stopped
        have hP := progressHistory setup.readRoom setup.ready setup.refill.toRefillKernelCurrent setup.room.rep setup.cursor past
        have roomM := (setup.ready.iteration _ _ _ past lt).room
        rw [store]
        exact hP.toRefillKernelCurrent.kept mode.frame (fun w hw => by
          simp only [Fread.modeWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · exact roomM.linkWrite
          · exact roomM.saveWrite
          · exact hP.file.writable)
      | stopped past _ step _ store _ =>
        rw [store]
        exact (progressRefill setup.readRoom setup.ready past step
          (progressHistory setup.readRoom setup.ready setup.refill.toRefillKernelCurrent setup.room.rep setup.cursor past)).toRefillKernelCurrent
    exact (nomSys.timers finalTimes).sys
  have errnoOut : ErrnoOk (heapEnv l) out.store 0x418078 := by
    have old := memEq ▸ frame80.heap.errno
    have rd1 : Readable out.store 0x418078 8 := ⟨old.1.1, Accessible.of_space' viewOut old.1.2⟩
    have rd2 : Readable out.store 0x4180ac 4 := ⟨old.2.2.1.1, Accessible.of_space' viewOut old.2.2.1.2⟩
    have wr2 : Writable (heapEnv l).code out.store 0x4180ac 4 :=
      ⟨old.2.2.2.1, Accessible.of_space' viewOut old.2.2.2.2.1, fun q hq => Apart.of_space' viewOut (old.2.2.2.2.2 q hq)⟩
    have val1 : memLoad out.store 0x418078 64 = 0x418078 :=
      (dataSegKeep old.1 (by decide) (by decide)).trans old.2.1
    exact ⟨rd1, val1, rd2, wr2⟩
  have heapOut : HeapHere (heapEnv l) J 0x418078 (frameKeep s₀) out.store outerRsp 32712 56 :=
    ⟨winD.of_space viewOut, invOut, sysOut, errnoOut, frame80.heap.tpOut, frame80.heap.stackOff,
     frame80.heap.tpOff, frame80.heap.errnoOff, fun z => absurd z (Llama2c.Calls.initOfAlloc invD setup.own), frame80.heap.keepOff,
     fun r hr => ⟨(memEq ▸ frame80.heap.keepMapped r hr).1, Accessible.of_space' viewOut (memEq ▸ frame80.heap.keepMapped r hr).2⟩⟩
  -- 3. `TokMem` components
  have savedWord {dOff val : Nat} (small : dOff ≤ 80) (fits : val < 2 ^ 64)
      (old : Composition.Word y.machine (S - BitVec.ofNat 64 dOff) 8 val)
      (s' : KernelState) (hs' : s'.external = out.store) :
      Composition.Word s' (S - BitVec.ofNat 64 dOff) 8 val := by
    have addrEq : S - BitVec.ofNat 64 dOff = outerRsp - BitVec.ofNat 64 (976 + dOff) := by
      dsimp [outerRsp]; rw [BitVec.ofNat_add]; bv_omega
    have aNat : (S - BitVec.ofNat 64 dOff).toNat = outerRsp.toNat - (976 + dOff) :=
      addrEq ▸ winD.at_ (by omega)
    have rdD : Readable d.mem (S - BitVec.ofNat 64 dOff) 8 := addrEq ▸ winD.readAt (by omega) (by omega)
    have rdO : Readable out.store (S - BitVec.ofNat 64 dOff) 8 := ⟨rdD.1, Accessible.of_space' viewOut rdD.2⟩
    have part : Within (S - BitVec.ofNat 64 dOff, 8) (windowRange outerRsp 32712 56) :=
      HeapHere.within winD ⟨976 + dOff, by omega, by omega, addrEq⟩
    have eqLoad := keepLoad (bits := 64) rdD
      (.inr (by rw [sp256Nat, aNat]; omega))
      (NumDisjoint.within part ⟨Nat.le_refl _, Nat.le_refl _⟩ fpStackGap.symm)
      (.inl (by rw [dstNat, aNat]; omega))
      (.inr (by change 0x4180ac + 4 ≤ (S - BitVec.ofNat 64 dOff).toNat; rw [aNat]; omega))
    have hTop : (S - BitVec.ofNat 64 dOff).toNat + 8 ≤ AddressSpace.userAddressLimit := by
      have hS : outerRsp.toNat + 56 ≤ AddressSpace.userAddressLimit := slot.top
      rw [aNat]; omega
    exact keepPhysicalWord (s := y.machine) (z := s') fits (memEq ▸ rdD) (hs' ▸ rdO) hTop
      (by rw [hs', ← memEq]; exact eqLoad) old
  have keptFrame : BytesKept s₀.external out.store (frameKeep s₀) := by
    intro r hr i hi
    have prev := frame80.kept r hr i hi
    rw [← memEq] at prev
    refine Eq.trans ?_ prev
    have rd1 := memEq ▸ frame80.heap.keepMapped r hr
    have hOff := frame80.heap.keepOff r hr
    have hFp : NumDisjoint r (fp, allocationBytes) := by
      obtain ⟨regR, hReg, _, hLo, hHi⟩ := invD.1.allocsGroup (fp, allocationBytes) setup.own
      have hDisjReg := hOff.1 regR hReg
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨hLo, hHi⟩ (keepRange_apart hDisjReg)
    have hErr : NumDisjoint r (0x4180ac, 4) := by
      have hE := hOff.2.2; unfold errnoAddr at hE; simpa using hE
    have hStackAndDst : NumDisjoint r (d.rsp - 256, 256) ∧ NumDisjoint r (Fread.dst d, 4) ∧ Readable d.mem r.1 r.2 := by
      simp only [frameKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have e : base = outerRsp - 968 := by dsimp [base, outerRsp]; bv_omega
        have n : base.toNat = outerRsp.toNat - 968 := e ▸ winD.at_ (k := 968) (by decide)
        exact ⟨.inr (by rw [sp256Nat, n]; omega), .inl (by rw [dstNat, n]; omega),
          show Readable d.mem base 368 from e ▸ winD.readAt (k := 968) (by decide) (by decide)⟩
      · have e : base + 912 = outerRsp - 56 := by dsimp [base, outerRsp]; bv_omega
        have n : (base + 912).toNat = outerRsp.toNat - 56 := e ▸ winD.at_ (k := 56) (by decide)
        exact ⟨.inr (by rw [sp256Nat, n]; omega), .inr (by rw [dstNat, n]; omega),
          show Readable d.mem (base + 912) 64 from e ▸ winD.readAt (k := 56) (by decide) (by decide)⟩
      · have hArgv : outerRsp.toNat ≤ (memLoad s₀.external (base + 8) 64).toNat := slot.argvHigh
        exact ⟨.inr (by change (d.rsp - 256).toNat + 256 ≤ (memLoad s₀.external (base + 8) 64).toNat; rw [sp256Nat]; omega),
               .inr (by change (Fread.dst d).toNat + 4 ≤ (memLoad s₀.external (base + 8) 64).toNat; rw [dstNat]; omega), rd1⟩
      · exact ⟨.inl (by rw [sp256Nat]; change Llama2c.Main.Mode.Test.generate.literal.toNat + 9 ≤ _; have : Llama2c.Main.Mode.Test.generate.literal.toNat + 9 ≤ 0x416360 := (by decide); omega),
               .inl (by rw [dstNat]; change Llama2c.Main.Mode.Test.generate.literal.toNat + 9 ≤ _; have : Llama2c.Main.Mode.Test.generate.literal.toNat + 9 ≤ 0x416360 := (by decide); omega), rd1⟩
      · exact ⟨.inl (by rw [sp256Nat]; change Llama2c.Main.Mode.Test.chat.literal.toNat + 5 ≤ _; have : Llama2c.Main.Mode.Test.chat.literal.toNat + 5 ≤ 0x416360 := (by decide); omega),
               .inl (by rw [dstNat]; change Llama2c.Main.Mode.Test.chat.literal.toNat + 5 ≤ _; have : Llama2c.Main.Mode.Test.chat.literal.toNat + 5 ≤ 0x416360 := (by decide); omega), rd1⟩
      · have e : base - 1729 = outerRsp - 2697 := by dsimp [base, outerRsp]; bv_omega
        have n : (base - 1729).toNat = outerRsp.toNat - 2697 := e ▸ winD.at_ (k := 2697) (by decide)
        exact ⟨.inl (by rw [sp256Nat, n]; omega), .inl (by rw [dstNat, n]; omega),
          show Readable d.mem (base - 1729) 1 from e ▸ winD.readAt (k := 2697) (by decide) (by decide)⟩
      · have e : base - 1217 = outerRsp - 2185 := by dsimp [base, outerRsp]; bv_omega
        have n : (base - 1217).toNat = outerRsp.toNat - 2185 := e ▸ winD.at_ (k := 2185) (by decide)
        exact ⟨.inl (by rw [sp256Nat, n]; omega), .inl (by rw [dstNat, n]; omega),
          show Readable d.mem (base - 1217) 1 from e ▸ winD.readAt (k := 2185) (by decide) (by decide)⟩
    exact keepRangeBytes hStackAndDst.2.2 hStackAndDst.1 hFp hStackAndDst.2.1 hErr i hi
  have builtOut : TransformerMem l J out.store base := by
    have bD := memEq ▸ frame80.built
    have keepBase (off bits : Nat) (fit : off + bits / 8 ≤ 368) :
        memLoad out.store (base + BitVec.ofNat 64 off) bits = memLoad d.mem (base + BitVec.ofNat 64 off) bits := by
      have e : base = outerRsp - 968 := by dsimp [base, outerRsp]; bv_omega
      have n : base.toNat = outerRsp.toNat - 968 := e ▸ winD.at_ (k := 968) (by decide)
      have rdB : Readable d.mem base 368 := e ▸ winD.readAt (k := 968) (by decide) (by decide)
      have h369 : base.toNat + 369 ≤ Memory.userLimit := by rw [n]; omega
      have ha : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := toNat_add_ofNat h369 (by omega)
      have rdSub : Readable d.mem (base + BitVec.ofNat 64 off) (bits / 8) := rdB.sub (by rw [ha]; omega) (by rw [ha]; omega)
      have part : Within (base + BitVec.ofNat 64 off, bits / 8) (windowRange outerRsp 32712 56) := by
        change (outerRsp - 32712#64).toNat ≤ _ ∧ _ ≤ (outerRsp - 32712#64).toNat + (32712 + 56)
        rw [winD.base, ha, n]; omega
      exact keepLoad rdSub (.inr (by rw [sp256Nat, ha, n]; omega))
        (NumDisjoint.within part ⟨Nat.le_refl _, Nat.le_refl _⟩ fpStackGap.symm)
        (.inl (by rw [dstNat, ha, n]; omega))
        (.inr (by change 0x4180ac + 4 ≤ _; rw [ha, n]; omega))
    have tfEq (i : Nat) (hi : i < 26) :
        transformerField out.store (base + 80) i = transformerField d.mem (base + 80) i := by
      unfold transformerField
      dsimp only
      let off := if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)
      have hOff : 80 + off + 8 ≤ 368 := by
        dsimp [off]
        by_cases h1 : i < 2
        · simp [h1]; omega
        · by_cases h2 : i < 9
          · simp [h1, h2]; omega
          · by_cases h3 : i = 9
            · simp [h3]
            · simp [h1, h2, h3]; omega
      have hAddr : base + 80 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (80 + off) := by
        rw [BitVec.ofNat_add]; bv_omega
      change memLoad out.store (base + 80 + BitVec.ofNat 64 off) 64 = memLoad d.mem (base + 80 + BitVec.ofNat 64 off) 64
      rw [hAddr]; exact keepBase (80 + off) 64 hOff
    have mBaseEq : modelBase out.store base = modelBase d.mem base := by
      unfold modelBase
      have hAddr : base + 80 + 272 = base + BitVec.ofNat 64 352 := by bv_omega
      rw [hAddr]; exact keepBase 352 64 (by decide)
    refine ⟨fun i hi => by rw [tfEq i hi]; exact bD.owns i hi,
      fun i hi j hj => by rw [tfEq i hi, tfEq j (by omega)]; exact bD.distinct i hi j hj,
      by rw [tfEq 9 (by decide)]; exact bD.classifier,
      by have hA : base + 80 + 264 = base + BitVec.ofNat 64 344 := by bv_omega
         rw [hA]; exact (keepBase 344 32 (by decide)).trans (by rw [← hA]; exact bD.fd),
      kkOut.desc 3 _ bD.descriptor,
      by have hA : base + 80 + 280 = base + BitVec.ofNat 64 360 := by bv_omega
         rw [hA]; exact (keepBase 360 64 (by decide)).trans (by rw [← hA]; exact bD.length),
      ?_⟩
    rw [mBaseEq]
    exact ⟨bD.mapping.1, bD.mapping.2.1, bD.mapping.2.2.1, bD.mapping.2.2.2.1,
      ⟨bD.mapping.2.2.2.2.1, Accessible.of_space' viewOut bD.mapping.2.2.2.2.2⟩⟩
  have shutOut : ExitReads out.store := by
    have sh := memEq ▸ frame80.shutdown
    exact ⟨⟨⟨sh.fini.1.1, Accessible.of_space' viewOut sh.fini.1.2⟩, (dataSegKeep sh.fini.1 (by decide) (by decide)).trans sh.fini.2⟩,
      ⟨⟨sh.weak.1.1, Accessible.of_space' viewOut sh.weak.1.2⟩, (dataSegKeep sh.weak.1 (by decide) (by decide)).trans sh.weak.2⟩,
      ⟨⟨sh.lock.1.1, Accessible.of_space' viewOut sh.lock.1.2⟩, (dataSegKeep sh.lock.1 (by decide) (by decide)).trans sh.lock.2⟩,
      ⟨sh.tid.1, Accessible.of_space' viewOut sh.tid.2⟩,
      ⟨sh.flag.1, Accessible.of_space' viewOut sh.flag.2⟩⟩
  have tidOut : memLoad out.store 0x4180a8 32 = BitVec.ofNat 32 l.tid.val :=
    (dataSegKeep (memEq ▸ frame80.shutdown.tid) (by decide) (by decide)).trans (memEq ▸ frame80.tid)
  have bcOut : BeforeChat out.store := by
    have bc := memEq ▸ frame80.beforeChat
    have stD := setup.stdioD
    exact bc.ofFields
      (dataSegKeep (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide))
      (dataSegKeep (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide))
      (dataSegKeep (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide))
  have tokMem : TokMem l entry J out.store :=
    ⟨fun save hs s' eq' => savedWord (by simp only [builderSaves, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (BitVec.isLt _) (frame80.saved save hs) s' eq',
     fun s' eq' => by simpa [S] using savedWord (dOff := 0) (by decide) (by decide) (by simpa [S] using frame80.ret) s' eq',
     heapOut, keptFrame, builtOut, shutOut, tidOut, bcOut⟩
  -- 4. `PipeStdioInv` on `out.store`
  have linksOut := linksPreserved setup.room setup.nestedLayout setup.refill setup.whole setup.ready
    setup.below setup.dataDest setup.tpDest setup.staticFile setup.slabDest setup.slabFile setup.errnoEq post
  rw [setup.fpEq] at linksOut
  have stD := setup.stdioD
  have staticRepOut {p_ : Ptr} {kind : Musl.Stdio.FileKind} (rep : FileRep d.mem p_ kind)
      (hLo : 0x416fa0 ≤ p_.toNat) (hHi : p_.toNat + 232 ≤ 0x4180ac) : FileRep out.store p_ kind :=
    rep.ofFields viewOut (fun off bits h => by
      have hle : off + bits / 8 ≤ 232 := h
      have h233 : p_.toNat + 233 ≤ Memory.userLimit := by
        have : (0x4180ac : Nat) + 1 ≤ Memory.userLimit := (by decide)
        omega
      have ha := toNat_add_ofNat h233 (i := off) (by omega)
      exact dataSegKeep (rep.readable.sub (by rw [ha]; omega) (by change _ + bits / 8 ≤ p_.toNat + 232; rw [ha]; omega))
        (by rw [ha]; omega) (by rw [ha]; omega))
  have stdioOut : PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] { y.machine with external := out.store } := by
    refine ⟨staticRepOut stD.staticIn (by decide) (by decide),
      staticRepOut stD.staticOut (by decide) (by decide),
      staticRepOut stD.staticErr (by decide) (by decide),
      fun pair hp => ⟨⟨(stD.references pair hp).1.1, Accessible.of_space' viewOut (stD.references pair hp).1.2⟩,
        (dataSegKeep (stD.references pair hp).1 (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (stD.references pair hp).2⟩,
      kkOut.pipeFrame { y.machine with external := d.mem } rfl stD.pipes,
      (dataSegKeep (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide)).trans stD.stderrLbf,
      ⟨⟨stD.noThreads.1.1, Accessible.of_space' viewOut stD.noThreads.1.2⟩,
        (dataSegKeep stD.noThreads.1 (by decide) (by decide)).trans stD.noThreads.2⟩,
      ⟨⟨stD.needLocks.1.1, Accessible.of_space' viewOut stD.needLocks.1.2⟩,
        (dataSegKeep stD.needLocks.1 (by decide) (by decide)).trans stD.needLocks.2⟩,
      ⟨⟨stD.listLock.1.1, Accessible.of_space' viewOut stD.listLock.1.2⟩,
        (dataSegKeep stD.listLock.1 (by decide) (by decide)).trans stD.listLock.2⟩,
      ⟨⟨stD.listHead.1.1, Accessible.of_space' viewOut stD.listHead.1.2⟩,
        ⟨stD.listHead.2.1, Accessible.of_space' viewOut stD.listHead.2.2.1, fun q hq => Apart.of_space' viewOut (stD.listHead.2.2.2 q hq)⟩⟩,
      ?_, stD.distinct, stD.kinds, stD.two, ?_, ?_, ?_, ?_, ?_⟩
    · have hHead := dataSegKeep (a_ := 0x4177c0) (bits := 64) stD.listHead.1 (by decide) (by decide)
      have hL := stD.links
      simp only [Linked] at hL ⊢
      rw [hHead, linksOut.1, linksOut.2]; exact hL
    · intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨.inr rfl, setup.own, repOut, kkOut.desc 4 _ (stD.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self).2.2.2⟩
    · intro g hg g' hg' hne
      obtain rfl := List.mem_singleton.mp hg; obtain rfl := List.mem_singleton.mp hg'; exact (hne rfl).elim
    · intro g hg r hr
      exact Apart.of_space' viewOut (stD.staticApart g hg r hr)
    · obtain ⟨nIn, bufIn, hBuf, hEqIn⟩ := stD.input
      have h8 := dataSegKeep (a_ := stdin + 8#64) (bits := 64) (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide)
      have h16 := dataSegKeep (a_ := stdin + 16#64) (bits := 64) (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide)
      have hPipes : Spec.Llama2c.pipeBytes { y.machine with external := out.store } l.ports.source =
          Spec.Llama2c.pipeBytes { y.machine with external := d.mem } l.ports.source := by
        unfold Spec.Llama2c.pipeBytes KernelData.pipe?; dsimp only; rw [kkOut.pipes]
      refine ⟨nIn, bufIn, ⟨by unfold field; dsimp only; rw [h8, h16]; exact hBuf.extent,
        fun hne => by unfold field; dsimp only; rw [h8]; exact ⟨(hBuf.readable hne).1, Accessible.of_space' viewOut (hBuf.readable hne).2⟩,
        fun i hi => ?_⟩, hPipes ▸ hEqIn⟩
      unfold field; dsimp only; rw [h8]
      rcases stD.staticIn.readBounds with ⟨z8, z16⟩ | ⟨hLoIn, hMidIn, hHiIn⟩
      · have ext0 := hBuf.extent; rw [z8, z16] at ext0; simp at ext0; omega
      · have hne : bufIn ≠ [] := by intro he; rw [he] at hi; simp at hi
        have rdBuf : Readable d.mem (field d.mem stdin 8 64) bufIn.length := hBuf.readable hne
        have addrIn := toNat_add_ofNat rdBuf.1 hi
        have hLoIn' : (Musl.Stdio.FileKind.stdin.buffer stdin).toNat ≤ (field d.mem stdin 8 64).toNat := hLoIn
        have hHiIn' : (field d.mem stdin 16 64).toNat ≤ (Musl.Stdio.FileKind.stdin.buffer stdin).toNat + 1024 := hHiIn
        have hBufLo : (Musl.Stdio.FileKind.stdin.buffer stdin).toNat = 0x4177e8 := by decide
        have hBufHi : (Musl.Stdio.FileKind.stdin.buffer stdin).toNat + 1024 ≤ 0x4180ac := by decide
        have hExt : (field d.mem stdin 16 64).toNat = (field d.mem stdin 8 64).toNat + bufIn.length := hBuf.extent
        unfold field at rdBuf addrIn hLoIn' hHiIn' hExt
        exact (dataSegKeep (rdBuf.sub (by rw [addrIn]; omega) (by rw [addrIn]; omega))
          (by rw [addrIn]; omega) (by rw [addrIn]; omega)).trans (hBuf.bytes i hi)
    · have hB := stD.budget
      have hPipes : Spec.Llama2c.pipeBytes { y.machine with external := out.store } l.ports.sink =
          Spec.Llama2c.pipeBytes { y.machine with external := d.mem } l.ports.sink := by
        unfold Spec.Llama2c.pipeBytes KernelData.pipe?; dsimp only; rw [kkOut.pipes]
      unfold CutCharge stdoutPending stderrPending filePending at hB ⊢
      dsimp only at hB ⊢
      rw [hPipes,
        dataSegKeep (a_ := 0x417220 + 40) (bits := 64) (stD.staticOut.readable.sub (by decide) (by decide)) (by decide) (by decide),
        dataSegKeep (a_ := 0x417220 + 56) (bits := 64) (stD.staticOut.readable.sub (by decide) (by decide)) (by decide) (by decide),
        dataSegKeep (a_ := 0x417020 + 40) (bits := 64) (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide),
        dataSegKeep (a_ := 0x417020 + 56) (bits := 64) (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide)]
      exact hB
  -- 5. Full-read `FileStateAt ... 4` + exact bytes
  have onFullOut : Llama2c.word out.values 0 = 1 →
      FileStateAt l J { y.machine with external := out.store } fp 4 ∧
      ∀ i < 4, memLoad out.store (Build.Field.header.dst v k + BitVec.ofNat 64 i) 8 =
        (Spec.Llama2c.tokBytes.toList.getD i 0).toBitVec := by
    intro isOne
    have prog := onFull isOne
    obtain ⟨leftOut, cursOut, _⟩ := prog.cursor
    rw [setup.fpEq, size4, Nat.zero_add] at cursOut
    have hP (id : PipeId) : Spec.Llama2c.pipeBytes { y.machine with external := out.store } id =
        Spec.Llama2c.pipeBytes { y.machine with external := d.mem } id := by
      unfold Spec.Llama2c.pipeBytes KernelData.pipe?; dsimp only; rw [kkOut.pipes]
    have pristineOut : Llama2c.Main.BuildTokenizerSampler.Pristine l { y.machine with external := out.store } :=
      setup.pristineD.ofFields (hP _) (hP _)
        (by unfold field; dsimp only
            rw [dataSegKeep (a_ := stdin + 8#64) (bits := 64) (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide),
                dataSegKeep (a_ := stdin + 16#64) (bits := 64) (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide)]
            exact setup.pristineD.empty)
        (fun f hf off hoff => by
          unfold field; dsimp only
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hoff
          rcases hf with rfl | rfl <;> rcases hoff with rfl | rfl
          · exact dataSegKeep (stD.staticOut.readable.sub (by decide) (by decide)) (by decide) (by decide)
          · exact dataSegKeep (stD.staticOut.readable.sub (by decide) (by decide)) (by decide) (by decide)
          · exact dataSegKeep (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide)
          · exact dataSegKeep (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide))
    refine ⟨⟨stdioOut, ⟨leftOut, cursOut⟩, pristineOut⟩, fun i hi => ?_⟩
    rw [dstHeaderEq]
    simpa only [Nat.zero_add] using prog.destination i (by rw [size4]; exact hi)
  exact ⟨tokMem, keptK, stdioOut, onZero, onFullOut⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
