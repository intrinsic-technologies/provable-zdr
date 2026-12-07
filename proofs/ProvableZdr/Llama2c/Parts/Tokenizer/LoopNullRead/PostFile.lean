import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Frame
import ProvableZdr.Llama2c.BuildTokenizer.FileStreamsFrame
import ProvableZdr.Llama2c.ReadCheckpoint.CallbackScratch

/-! The tokenizer FILE and the kernel after a returning null read.

Only an empty window returns: the mode helper orients the FILE with equal read
cursors, then EOF is sticky or the read callback returns zero. Neither moves a
cursor or a list link, and the kernel keeps its tables, pipes and heap. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler ProvableZdr.Mallocng ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Calls
open ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine
open ProvableZdr.Llama2c.ReadCheckpoint (FreadFileRoom StdioLayout callbackFS callbackPreparedTls regularBuf
  callbackScratchPieces)

set_option maxRecDepth 16000

/-! ### Page zero -/

/-- A mapped range lies above the unmapped page zero. -/
theorem aboveHole {m : KernelData} {a : Ptr} {n : Nat} (hole : (Memory.space m).mappingAt? 0 = none)
    (mapped : Basic.Frame.Mapped m a n) (pos : 0 < n) : 4096 ≤ a.toNat := by
  apply Nat.le_of_not_lt
  intro lt
  have h := mapped.2 0 pos
  have z : (a.toNat + 0) / BackingStore.pageSize = 0 := Nat.div_eq_of_lt (by
    show a.toNat + 0 < 4096; omega)
  simp only [AddressSpace.mappingAt?] at h hole
  rw [z] at h
  exact h hole

/-! ### The kernel across the read callback -/

theorem nullCallbackKeep {l : Launch} {a : NullCallback.Activation} {o rs}
    (r : NullCallback.Timer.Ready a) (p : NullCallback.Timer.spec.post a o rs) :
    FreadKernelKeep l a.caller.mem o.store := by
  obtain ⟨start, nominal, elapsed, ⟨_, _, tid, raw, m, v, logged, _, returned⟩, after, _⟩ := p
  obtain ⟨before, _, _, _, _, cur, inc, _, _, _, _, eff, back⟩ := logged
  have across := ReadFile.Across.of_dataAfter elapsed inc cur eff.data back
  obtain ⟨_, stores, _⟩ := returned.writes r.scratch across
  exact ((((((FreadKernelKeep.kept (ReadRequest.frame a.caller a.buf)).trans (.timers elapsed)).trans
    (.phase inc (inc.current.symm.trans cur))).trans (.data eff.data)).trans
    (.phase back (eff.data.current.trans cur))).trans (.kept stores)).trans (.timers after)

theorem nullKernelKeep {l : Launch} {c : Call} {o rs} (post : NullRead.spec.post c o rs) :
    FreadKernelKeep l c.mem o.store := by
  obtain ⟨_, nominal, _, _, _, short, finalTimes, _⟩ := post
  have nomKeep : FreadKernelKeep l c.mem nominal.store := by
    cases short with
    | sticky o mode _ store =>
      rw [store]; exact (FreadKernelKeep.kept (Fread.initialFrame c)).trans (.kept mode.frame)
    | callback refill result store =>
      obtain ⟨u, _, mode, _, _, child⟩ := refill.site
      rw [store]
      exact (((FreadKernelKeep.kept (Fread.initialFrame c)).trans (.kept mode.frame)).trans
        (.kept (child.memory ▸ KeptBytes.store u.store (Fread.childSlot c) Fread.dataPC))).trans
        (nullCallbackKeep refill.ready result)
  exact nomKeep.trans (.timers finalTimes)

private theorem phaseSys {m k t} (h : HeapSys m) (ph : PhaseChanged m k t) (current : m.current = some t) :
    HeapSys k := by
  obtain ⟨mem, ready, proc⟩ := phaseSame ph current
  exact mem.heapSys h (ready h.ready) proc

private theorem timersSys {m k} (h : HeapSys m) (e : TimersExpired m k) : HeapSys k := by
  obtain ⟨mem, ready, proc⟩ := timersSameMem e
  exact mem.heapSys h (ready h.ready) proc

private theorem dataSys {c k buf size pages raw out} {f : ReadFileVector.File c k}
    (h : HeapSys k) (effect : ReadFile.Data f buf size pages raw out) : HeapSys out := by
  cases effect with
  | error => exact h
  | copied n mid _ _ _ stores _ _ =>
    have h' := h.of_kept stores
    have mem : SameMem mid (mid.setOpenFileOffset f.file.entry.openFileId f.file.openFile (f.file.openFile.offset+n)) :=
      ⟨rfl, rfl, rfl⟩
    apply mem.heapSys h' _ rfl
    exact ⟨h'.ready.quiet, noKvm_setOpenFileOffset h'.ready.kvm _ _ _
      (fun obj => by rw [f.file.targetIsFile]; intro e; cases e), h'.ready.noHandler⟩

theorem nullCallbackSys {a : NullCallback.Activation} {o rs} (h : HeapSys a.caller.mem)
    (r : NullCallback.Timer.Ready a) (p : NullCallback.Timer.spec.post a o rs) : HeapSys o.store := by
  obtain ⟨start, nominal, elapsed, ⟨_, _, tid, raw, m, v, logged, _, returned⟩, after, _⟩ := p
  obtain ⟨before, _, _, _, _, cur, inc, _, _, _, _, eff, back⟩ := logged
  have across := ReadFile.Across.of_dataAfter elapsed inc cur eff.data back
  obtain ⟨_, stores, _⟩ := returned.writes r.scratch across
  have s1 := timersSys (h.of_kept (ReadRequest.frame a.caller a.buf)) elapsed
  have s2 := phaseSys s1 inc (inc.current.symm.trans cur)
  have s3 := phaseSys (dataSys s2 eff.data) back (eff.data.current.trans cur)
  exact timersSys (s3.of_kept stores) after

/-! ### The FILE across the read callback -/

/-- `NullCallback.returnedFile` with expiries around the callback. -/
theorem timerReturnedFile {a : NullCallback.Activation} {o rs kind} (ready : NullCallback.Timer.Ready a)
    (post : NullCallback.Timer.spec.post a o rs)
    (extra : ReadFile.ScratchApart a.caller a.buf) (rep : FileRep a.caller.mem (Llama2c.word a.caller.args 7) kind) :
    FileRep o.store (Llama2c.word a.caller.args 7) kind ∧
      ∀ off bits : Nat, 4 ≤ off → 0 < bits / 8 → off + bits / 8 ≤ Musl.Stdio.fileBytes →
        field o.store (Llama2c.word a.caller.args 7) off bits = field a.caller.mem (Llama2c.word a.caller.args 7) off bits := by
  let c := a.caller
  let fp := Llama2c.word c.args 7
  obtain ⟨start, nominal, elapsed, ⟨_, _, tid, raw, m, v, logged, nonpos, actual⟩, after, _⟩ := post
  obtain ⟨_, _, _, _, _, cur, inc, _, _, _, _, eff, back⟩ := logged
  have across := ReadFile.Across.of_dataAfter elapsed inc cur eff.data back
  obtain ⟨_, stores, _⟩ := actual.writes ready.scratch across
  have viewN : Memory.space nominal.store = Memory.space c.mem := stores.space.trans across.space
  have old (off bits : Nat) (nz : 0 < bits / 8) (hi : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field m fp off bits = field c.mem fp off bits := by
    have low := (ready.input.file.readAt off _ hi nz).1
    apply (across.load _ _ low (fun r hr => (ready.input.file.apartFrame (ready.layout.file r hr) off _ hi nz).symm)).trans
    apply (ReadRequest.frame c a.buf).load low
    intro r hr; obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hr
    exact (ready.input.file.apartFrame (ready.input.separate pair.1) off _ hi nz).symm
  obtain ⟨_, sp, fs, actions⟩ := actual
  rw [ite_eq_right nonpos] at actions
  have fr := actions.2.2.1
  have stable (off bits : Nat) (past : 4 ≤ off) (nz : 0 < bits / 8) (hi : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field nominal.store fp off bits = field c.mem fp off bits := by
    apply (fr.load (ready.input.file.readAt off _ hi nz).1 ?_).trans (old _ _ nz hi)
    intro w hw
    apply Apart.of_space' across.space
    rcases List.mem_append.mp hw with active | flag
    · exact (ready.input.file.apartFrame (extra w (ready.scratch.activeSubset across sp fs w active)) off _ hi nz).symm
    · obtain rfl := List.mem_singleton.mp flag
      simpa using ready.input.file.apartAt off _ 0 4 hi (by decide) nz (by decide) (.inr past)
  have nomRep : FileRep nominal.store fp kind := by
    refine rep.ofFieldsWithFlags viewN ?_ (fun off bits bd => stable off bits (by omega) bd.2.1 bd.2.2)
    have orig : memLoad m fp 32 = field c.mem fp 0 32 := by simpa [field] using old 0 32 (by decide) (by decide)
    have mark := actions.2.1
    change memLoad nominal.store fp 32 = memLoad m fp 32 ||| (if decide (Musl.ErrorResult (Llama2c.word v 0)) then 32 else 16) at mark
    have atZero : field nominal.store fp 0 32 = memLoad nominal.store fp 32 := by simp [field]
    change field nominal.store fp 0 32 &&& ~~~(48 : BitVec 32) = _
    rw [atZero, mark, orig, BitVec.and_or_distrib_right]
    split <;> simpa only [show ((32 : BitVec 32) &&& ~~~48) = 0#32 by decide,
      show ((16 : BitVec 32) &&& ~~~48) = 0#32 by decide, BitVec.or_zero] using rep.flags
  have fin (off bits : Nat) : field o.store fp off bits = field nominal.store fp off bits :=
    Musl.memLoad_of_memory after.memory.1 after.memory.2.1 _ _
  refine ⟨nomRep.ofFields (congrArg (·.getD {}) after.memory.1) (fun off bits _ => fin off bits), ?_⟩
  intro off bits past nz hi
  exact (fin off bits).trans (stable off bits past nz hi)

/-! ### The FILE across the whole null read -/

/-- The orientation store keeps every FILE word below the mode field. -/
theorem initialField {c above} (h : FreadFileRoom c above .tokenizer) (off : Nat) (ho : off + 8 ≤ 136) :
    field (Fread.marked c) (Fread.fp c) off 64 = field c.mem (Fread.fp c) off 64 := by
  have fa := fileAccessOf h.rep h.window.injective
  have top := h.top
  unfold field
  apply (Fread.initialFrame c).load (fa.readAt off 8 (by omega) (by decide)).1
  intro r hr
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp hr
  cases a with
  | saved i =>
    exact (fa.apartFrame (h.stackFile (k := 8 * i.val) (n := 8) (by have := i.isLt; omega) (by omega))
      off 8 (by omega) (by decide)).symm
  | flag => exact (fa.apartFrame (h.stackFile (k := 68) (n := 4) (by decide) (by omega)) off 8 (by omega) (by decide)).symm
  | mode => exact fa.apartAt off 8 136 4 (by omega) (by decide) (by decide) (by decide) (.inl ho)
  | count | call | pos | endPos | dst | src => simp [Fread.initialRegions, Fread.savedRegions] at member

/-- **The FILE and the heap kernel after a returning null read.** -/
theorem nullFileFacts {l J d fp pos pages unread o rs}
    (setup : NullSetup l J d fp pos pages unread) (one : Llama2c.word d.args 2 = 1)
    (positive : 0 < (Fread.size d).toNat) (small : (Fread.size d).toNat ≤ 28) (null : Fread.dst d = 0)
    (hole : (Memory.space d.mem).mappingAt? 0 = none)
    (post : NullRead.spec.post d o rs) :
    FileRep o.store fp .tokenizer ∧ ExitFile.consumed o.store fp ∧
    field o.store fp 104 64 = field d.mem fp 104 64 ∧ field o.store fp 112 64 = field d.mem fp 112 64 ∧
    HeapSys o.store := by
  have h := setup.room
  have sizeNe : Fread.size d ≠ 0 := fun z => by rw [z] at positive; exact absurd positive (by decide)
  have stream := markedFileNull h one sizeNe
  have init := Fread.initialFrame d
  have room := h.modeRoom init.space
  have fp4096 : 4096 ≤ (Fread.fp d).toNat :=
    aboveHole hole (Basic.Frame.Mapped.of_readable h.allocated) (by decide)
  have dl : (Fread.dst d).toNat + (Fread.size d).toNat ≤ Memory.userLimit := by
    rw [null]; change 0 + (Fread.size d).toNat ≤ Memory.userLimit
    have : 28 ≤ Memory.userLimit := by decide
    omega
  have gap : NumDisjoint (Fread.dst d, (Fread.size d).toNat) (Fread.fp d, allocationBytes) := by
    rw [null]; left; change 0 + (Fread.size d).toNat ≤ (Fread.fp d).toNat; omega
  have dest : NumDisjoint ((0x416fa0 : Ptr), 0x1220) (Fread.dst d, (Fread.size d).toNat) := by
    rw [null]; right; change 0 + (Fread.size d).toNat ≤ 0x416fa0; omega
  have modeRet := File.retainStreamsRoom h dl gap setup.nestedLayout dest setup.slabFile
    (fun _ hw => File.modeFileStreamWrite h hw)
  have rdLink (off : Nat) (ho : off = 104 ∨ off = 112) :
      (Fread.fp d + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := by
    have ha := toNat_add_ofNat h.allocated.1 (i := off) (by change off < 1264; omega)
    have hfl := h.allocated.1; change (Fread.fp d).toNat + 1264 ≤ Memory.userLimit at hfl
    rw [ha]; omega
  -- Mode helper: oriented FILE, equal cursors, kept links.
  have modeFacts {u} (mode : Fread.ModeResult d (Fread.marked d) u) :
      FileRep u.store (Fread.fp d) .tokenizer ∧ ExitFile.consumed u.store (Fread.fp d) ∧
      field u.store (Fread.fp d) 104 64 = field d.mem (Fread.fp d) 104 64 ∧
      field u.store (Fread.fp d) 112 64 = field d.mem (Fread.fp d) 112 64 := by
    obtain ⟨rep1, _, s8, s16⟩ := mode.stream room stream
    have link (off : Nat) (ho : off = 104 ∨ off = 112) :
        field u.store (Fread.fp d) off 64 = field d.mem (Fread.fp d) off 64 := by
      refine Eq.trans ?_ (initialField h off (by omega))
      apply mode.exactFrame.load (rdLink off ho)
      intro w hw
      apply Apart.of_space' init.space
      exact modeRet.links ⟨Fread.fp d, .tokenizer⟩ List.mem_cons_self off (by rcases ho with rfl | rfl <;> decide) w hw
    exact ⟨rep1, s8.trans s16.symm, link 104 (.inl rfl), link 112 (.inr rfl)⟩
  have sysD : HeapSys d.mem := setup.refill.sys
  obtain ⟨_, nominal, _, _, _, short, finalTimes, _⟩ := post
  have nomFacts : FileRep nominal.store (Fread.fp d) .tokenizer ∧ ExitFile.consumed nominal.store (Fread.fp d) ∧
      field nominal.store (Fread.fp d) 104 64 = field d.mem (Fread.fp d) 104 64 ∧
      field nominal.store (Fread.fp d) 112 64 = field d.mem (Fread.fp d) 112 64 ∧ HeapSys nominal.store := by
    cases short with
    | sticky u mode _ store =>
      rw [store]
      exact ⟨(modeFacts mode).1, (modeFacts mode).2.1, (modeFacts mode).2.2.1, (modeFacts mode).2.2.2,
        (sysD.of_kept init).of_kept mode.frame⟩
    | @callback a _ _ refill result store =>
      rw [store]
      obtain ⟨u, x, mode, _, loop, child⟩ := refill.site
      obtain ⟨rep1, cons1, l104, l112⟩ := modeFacts mode
      have push : KeptBytes u.store a.caller.mem [(Fread.childSlot d, 8)] := child.memory ▸ KeptBytes.store _ _ _
      have pushField (off : Nat) (hi : off + 8 ≤ Musl.Stdio.fileBytes) :
          field a.caller.mem (Fread.fp d) off 64 = field u.store (Fread.fp d) off 64 := by
        apply push.load (room.file.readAt off 8 hi (by decide)).1
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact Apart.of_space' mode.frame.space (room.file.apartFrame room.linkFile off 8 hi (by decide)).symm
      have here := markedCurrent setup.refill h stream
      have live := orientedNull here h mode child
      have fs := callbackFS loop child
      have tls : Tls a.caller.mem (Llama2c.word a.caller.args 53) d.rsp 2208 1112 := fs ▸ live.tls
      have win := h.window.of_space live.view
      have bufEq : a.buf = regularBuf d := by
        have b := refill.ready.input.buffer; rw [child.file, live.file.buf] at b; exact b.symm
      have prep := (callbackPreparedTls (buf := regularBuf d) child win tls).2
      have errnoFile := fs ▸ live.errnoFile
      have extra : ReadFile.ScratchApart a.caller a.buf := by
        rw [bufEq]
        intro r hr
        rcases callbackScratchPieces child hr with ⟨k, hk, rfl⟩ | rfl
        · have bound : k ≤ 2208 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
          rw [child.file]
          exact Apart.of_space' live.view (h.stackFile (k := k) (n := 8) bound (by have := h.top; omega))
        · dsimp only [Prod.fst, Prod.snd]; rw [prep, child.file]
          exact win.injective.apart tls.errnoWrite.1 h.rep.readable.1 (NumDisjoint.within
            ⟨Nat.le_refl _, Nat.le_refl _⟩
            (show Within (Fread.fp d, Musl.Stdio.fileBytes) (Fread.fp d, allocationBytes) from
              ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩) errnoFile)
      obtain ⟨repN, keepN⟩ := timerReturnedFile refill.ready result extra (child.file ▸ live.file)
      rw [child.file] at repN keepN
      have f8 := (keepN 8 64 (by decide) (by decide) (by decide)).trans (pushField 8 (by decide))
      have f16 := (keepN 16 64 (by decide) (by decide) (by decide)).trans (pushField 16 (by decide))
      have f104 := (keepN 104 64 (by decide) (by decide) (by decide)).trans (pushField 104 (by decide))
      have f112 := (keepN 112 64 (by decide) (by decide) (by decide)).trans (pushField 112 (by decide))
      refine ⟨repN, f8.trans (cons1.trans f16.symm), f104.trans l104, f112.trans l112, ?_⟩
      exact nullCallbackSys (((sysD.of_kept init).of_kept mode.frame).of_kept push) refill.ready result
  obtain ⟨repN, consN, l104, l112, sysN⟩ := nomFacts
  have fin (off : Nat) : field o.store (Fread.fp d) off 64 = field nominal.store (Fread.fp d) off 64 :=
    Musl.memLoad_of_memory finalTimes.memory.1 finalTimes.memory.2.1 _ _
  rw [← setup.fpEq]
  refine ⟨repN.ofFields (congrArg (·.getD {}) finalTimes.memory.1) (fun off bits _ =>
      Musl.memLoad_of_memory finalTimes.memory.1 finalTimes.memory.2.1 _ _),
    (fin 8).trans (consN.trans (fin 16).symm), (fin 104).trans l104, (fin 112).trans l112,
    timersSys sysN finalTimes⟩

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
