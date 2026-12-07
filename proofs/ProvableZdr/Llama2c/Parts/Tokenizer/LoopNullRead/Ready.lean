import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopReadProof
import ProvableZdr.Llama2c.BuildTokenizer.Machine.NullGame
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TokFaultExit
import ProvableZdr.Llama2c.BuildTokenizer.BuildNullSource

/-! The null read's precondition (`NullRead.spec.pre`).

The FILE, its kernel offset and the TLS words come from the loop's frame as
in the regular read's setup, but over `FreadFileRoom` only: the destination
is the unmapped page zero. An empty window enters the read callback, whose
source uses the current address space and the writable FILE buffer. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler ProvableZdr.Mallocng ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Calls
open ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine
open ProvableZdr.Llama2c.ReadCheckpoint (FileImage FreadFileRoom StdioLayout callbackFS
  callbackPreparedTls regularBuf)

set_option maxRecDepth 16000

/-! ### The oriented FILE over `FreadFileRoom` -/

theorem modeAccessNull {c above initial inode pages bytes m}
    (here : RegularRefillCurrent c above initial inode pages bytes m)
    (h : FreadFileRoom c above .tokenizer) (r : Range)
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

theorem orientedNull {c above initial inode pages bytes m n o v d}
    (here : RegularRefillCurrent c above initial inode pages bytes m)
    (h : FreadFileRoom c above .tokenizer) (oriented : Fread.ModeResult c m o)
    (child : Fread.DataChild c n v o.store d) :
    RegularRefillCurrent c above initial inode pages bytes d.mem :=
  here.kept (oriented.frame.trans (child.memory ▸ KeptBytes.store o.store (Fread.childSlot c) Fread.dataPC))
    (h.callbackFile here.view here.file oriented child) (modeAccessNull here h)

/-- The register saves, lock and FILE orientation store before the callback. -/
theorem initialWritesNull {c above fs} (h : FreadFileRoom c above .tokenizer)
    (tls : Tls c.mem fs c.rsp 2208 above) (separate : NumDisjoint (fs, 8) (Fread.fp c, allocationBytes))
    (a : Fread.Region) (member : a ∈ Fread.initialRegions) :
    Writable Img.code c.mem (a.range c).1 (a.range c).2 ∧ Apart c.mem fs 8 (a.range c).1 (a.range c).2 := by
  have w := h.window
  have stack (k n : Nat) (depth : k ≤ 2208) (fit : n ≤ k) :
      Writable Img.code c.mem (c.rsp - BitVec.ofNat 64 k) n ∧ Apart c.mem fs 8 (c.rsp - BitVec.ofNat 64 k) n :=
    ⟨w.writeAt depth fit, w.outApart tls.fsOut (x := (c.rsp - BitVec.ofNat 64 k, n)) ⟨k, depth, by dsimp; omega, rfl⟩⟩
  cases a with
  | saved i =>
    have nz : i.val ≠ 0 := by
      intro eq; have zero : i = 0 := Fin.ext eq
      subst i; exact (by decide : Fread.Region.saved 0 ∉ Fread.initialRegions) member
    exact stack (8 * i.val) 8 (by have := i.isLt; omega) (by omega)
  | flag => exact stack 68 4 (by decide) (by decide)
  | mode =>
    have access := fileAccessOf h.rep w.injective
    have big := h.allocated.1
    have slot : (Fread.fp c + 136).toNat = (Fread.fp c).toNat + 136 := toNat_add_ofNat big (by decide : 136 < allocationBytes)
    have gap := separate
    change fs.toNat + 8 ≤ (Fread.fp c).toNat ∨ (Fread.fp c).toNat + 1264 ≤ fs.toNat at gap
    refine ⟨access.writeAt 136 4 (by decide) (by decide),
      w.injective.apart tls.fsRead.1 (access.readAt 136 4 (by decide) (by decide)).1 ?_⟩
    change fs.toNat + 8 ≤ (Fread.fp c + 136).toNat ∨ (Fread.fp c + 136).toNat + 4 ≤ fs.toNat
    omega
  | count | call | pos | endPos | dst | src => simp [Fread.initialRegions, Fread.savedRegions] at member

theorem markedFileNull {c above} (f : FreadFileRoom c above .tokenizer) (one : Llama2c.word c.args 2 = 1)
    (size : Fread.size c ≠ 0) : FileRep (Fread.marked c) (Fread.fp c) .tokenizer := by
  have entry := f.entry one size
  have frame := Fread.prepFrame c
  have rep := f.rep.ofFieldsWithFlags frame.space
    (by rw [Fread.prepField entry 0 32 (by decide) (by decide)]; exact f.rep.flags)
    (fun off bits h => Fread.prepField entry off bits h.2.1 h.2.2)
  exact Towrite.markedRep (WriteRequest.fileAccessOfSpace entry.file frame.space) rep

theorem markedCurrent {c above initial inode pages bytes}
    (start : RegularRefillCurrent c above initial inode pages bytes c.mem)
    (h : FreadFileRoom c above .tokenizer) (file : FileRep (Fread.marked c) (Fread.fp c) .tokenizer) :
    RegularRefillCurrent c above initial inode pages bytes (Fread.marked c) := by
  refine start.kept (Fread.initialFrame c) file ?_
  intro r hr
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp hr
  exact initialWritesNull h start.tls start.tpFile a member

/-! ### The entry facts -/

/-- Entry facts of the null loop `fread` on `d = Build.readCtx f v w k`. -/
structure NullSetup (l : Launch) (J : HeapState) (d : Call) (fp : Ptr) (pos : Nat)
    (pages : ReadFileVector.Pages) (unread : Nat) : Prop where
  room : FreadFileRoom d 1112 .tokenizer
  refill : RegularRefillCurrent d 1112 l.initial l.ports.tokenizer pages Spec.Llama2c.tokBytes.toList d.mem
  cursor : File.Cursor d.mem (Fread.fp d) l.ports.tokenizer Spec.Llama2c.tokBytes.toList pos unread
  ret : d.Returnable
  fpEq : Fread.fp d = fp
  fsEq : Llama2c.word d.args 53 = 0x418078
  errnoEq : Musl.errnoSlotOf d.args d.mem = 0x4180ac
  below : dataBase + dataLen ≤ d.rsp.toNat - 2208
  staticFile : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.fp d, allocationBytes)
  slabFile : NumDisjoint ((0x416fa0 : Ptr), 0x1220) (Fread.fp d, allocationBytes)
  nestedLayout : StdioLayout (heapEnv l) 0x418078 d.rsp 2208 1112
  fpTop : (Fread.fp d).toNat + 1264 ≤ AddressSpace.userAddressLimit
  stackTop : d.rsp.toNat + 1112 ≤ AddressSpace.userAddressLimit
  regTmp : RegularTmpfs l.initial.external.fileSystem l.ports.tokenizer
  own : (fp, allocationBytes) ∈ J.allocs

theorem buildNullSetup {l entry H₀ ds J fp pos} {y : State image} {d : Call}
    (cut : CutState l .tokenizer entry H₀)
    (memEq : d.mem = y.machine.external)
    (fpArg : Fread.fp d = fp)
    (spArg : d.rsp = reg (atPrefix l entry) .rsp - 80)
    (fsArg : Llama2c.word d.args 53 = 0x418078)
    (retWord : memLoad d.mem d.rsp 64 = 0x404459 ∨ memLoad d.mem d.rsp 64 = 0x4044af)
    (frame80 : TokFrame l entry H₀ ds J y.machine 80)
    (physY : AllocatorReplies.PhysicalFacts l y.machine)
    (fileY : FileStateAt l J y.machine fp pos) :
    ∃ pages unread, NullSetup l J d fp pos pages unread := by
  let slot := cut.extra.1
  let S := reg (atPrefix l entry) .rsp
  let outerRsp := S + 8 + 968
  have spEq : d.rsp = outerRsp - BitVec.ofNat 64 1056 := by
    rw [spArg]; dsimp [outerRsp, S]; bv_omega
  have winY : Window d.mem outerRsp 32712 56 := memEq ▸ frame80.heap.window
  have layoutOuter : StdioLayout (heapEnv l) 0x418078 outerRsp 32712 56 := frame80.layout
  let outerCall : Call := ⟨d.args.set 4 ⟨64, outerRsp⟩, d.mem⟩
  have outerCallRsp : outerCall.rsp = outerRsp := by simp [outerCall, Call.rsp, Llama2c.word]
  obtain ⟨geo, child⟩ := Build.mainNestedWindow (outer := outerCall) (d := d)
    (outerCallRsp.symm ▸ spEq) (outerCallRsp.symm ▸ layoutOuter) (outerCallRsp.symm ▸ winY) (by decide : 1056 + 2208 ≤ 32712)
  have low := winY.low
  have high := winY.high
  have base := layoutOuter.stackBase
  have topOuter : outerRsp.toNat + 56 ≤ AddressSpace.userAddressLimit := slot.top
  have spNat : d.rsp.toNat = outerRsp.toNat - 1056 := by rw [spEq]; exact winY.at_ (k := 1056) (by decide)
  have ret : d.Returnable := by
    refine ⟨spEq ▸ winY.readAt (k := 1056) (by decide) (by decide), ?_⟩
    change (memLoad d.mem d.rsp 64).toNat < Memory.userLimit
    rcases retWord with e | e <;> rw [e] <;> decide
  obtain ⟨_, own, repY, _⟩ := fileY.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
  have invY : HeapInv (heapEnv l) d.mem J := memEq ▸ frame80.heap.inv
  have fpTop : fp.toNat + 1264 ≤ AddressSpace.userAddressLimit := invY.1.allocBelowTaskSize own
  have fpRead : Readable d.mem fp allocationBytes := (FileHeap.allocationAccess invY own).1
  have fileAt : FileRep d.mem fp .tokenizer := memEq ▸ repY
  have room : FreadFileRoom d 1112 .tokenizer :=
    ⟨child, by decide, .inr rfl, fpArg ▸ fileAt, fpArg ▸ fpRead, fpArg ▸ alloc_foreign invY own geo.stackForeign⟩
  have dataFor : FileHeap.Foreign (heapEnv l) (BitVec.ofNat 64 dataBase) dataLen :=
    ⟨_, layoutOuter.dataSeg, by decide, by decide⟩
  have slabFor : FileHeap.Foreign (heapEnv l) (0x416fa0 : Ptr) 0x1220 :=
    ⟨_, layoutOuter.dataSeg, Nat.le_refl _, Nat.le_refl _⟩
  have tpFor : FileHeap.Foreign (heapEnv l) (0x418078 : Ptr) 8 :=
    ⟨_, layoutOuter.dataSeg, by decide, by decide⟩
  obtain ⟨regTmp, ⟨pages, imgLaunch⟩, _⟩ := tokenizerLaunchFacts l
  have fsY : d.mem.fileSystem = l.initial.external.fileSystem := memEq ▸ frame80.kernel.fileSystem
  have imgY : FileImage d.mem l.ports.tokenizer pages Spec.Llama2c.tokBytes.toList :=
    imgLaunch.preserve fsY (fun pg hp off ho => by rw [memEq]; exact physY.safe.files.2 pg hp off ho)
  have rkc : RefillKernelCurrent d.mem l.ports.tokenizer pages Spec.Llama2c.tokBytes.toList l.initial :=
    ⟨memEq ▸ frame80.heap.sys, fsY, imgY⟩
  obtain ⟨unreadY, cursY⟩ := fileY.cursor
  have cursD : File.Cursor d.mem (Fread.fp d) l.ports.tokenizer Spec.Llama2c.tokBytes.toList pos unreadY := by
    rw [fpArg, memEq]; exact cursY
  have tlsH := memEq ▸ frame80.heap.errno
  have errnoEq : Musl.errnoSlotOf d.args d.mem = 0x4180ac := by
    unfold Musl.errnoSlotOf Musl.errnoSlot
    change memLoad d.mem (Llama2c.word d.args 53) 64 + 52 = 0x4180ac
    rw [fsArg, tlsH.2.1]; decide
  have thread : Tls d.mem (Llama2c.word d.args 53) d.rsp 2208 1112 := by
    have errSlot : Musl.errnoSlot d.mem (Llama2c.word d.args 53) = 0x4180ac := errnoEq
    refine ⟨fsArg ▸ tlsH.1, fsArg ▸ ⟨by decide, .inl (by rw [spNat]; change 0x418078 + 8 ≤ outerRsp.toNat - 1056 - 2208; omega)⟩,
      errSlot ▸ tlsH.2.2.2, errSlot ▸ ⟨by decide, .inl (by rw [spNat]; change 0x4180ac + 4 ≤ outerRsp.toNat - 1056 - 2208; omega)⟩⟩
  have gap {p_ : Ptr} {n_ : Nat} (foreign : FileHeap.Foreign (heapEnv l) p_ n_) :
      NumDisjoint (p_, n_) (Fread.fp d, allocationBytes) := fpArg ▸ (alloc_foreign invY own foreign).symm
  have current : RegularRefillCurrent d 1112 l.initial l.ports.tokenizer pages Spec.Llama2c.tokBytes.toList d.mem := by
    refine ⟨rkc, rfl, room.rep, memEq ▸ tokenizerUnmapped physY,
      ⟨pos + unreadY, cursD.limit, cursD.kernel⟩,
      thread, ?_, ?_, ?_, rfl, rfl⟩
    · rw [fsArg]; exact gap tpFor
    · change NumDisjoint (Llama2c.word d.args 53, 8) (Musl.errnoSlotOf d.args d.mem, 4)
      rw [fsArg, errnoEq]; unfold NumDisjoint; decide
    · change NumDisjoint (Musl.errnoSlotOf d.args d.mem, 4) (Fread.fp d, allocationBytes)
      rw [errnoEq]; exact gap ⟨_, layoutOuter.dataSeg, by decide, by decide⟩
  have staticBelow : dataBase + dataLen ≤ d.rsp.toNat - 2208 := by
    rw [spNat]; unfold dataBase dataLen; omega
  exact ⟨pages, unreadY, ⟨room, current, cursD, ret, fpArg, fsArg, errnoEq, staticBelow, gap dataFor, gap slabFor,
    geo, fpArg ▸ fpTop, by rw [spNat]; omega, regTmp, own⟩⟩

/-! ### The two windows -/

theorem nullLayoutOf {c above} (h : FreadFileRoom c above .tokenizer) (null : Fread.dst c = 0)
    (empty : Fread.first c = Fread.last c) : Fread.Layout c c.mem := by
  have cnt : (Fread.takeCount c).toNat = 0 := by
    rw [Fread.takeCount, Fread.clipped_length, empty, BitVec.sub_self]; rfl
  refine h.layout ?_ ?_ ?_ ?_ <;> rw [null, cnt]
  · exact ⟨by decide, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  · exact ⟨by decide, fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  · left; exact Nat.zero_le _
  · left; exact Nat.zero_le _

/-- The null read's window-selected readiness. -/
theorem nullReady {l J d fp pos pages unread}
    (setup : NullSetup l J d fp pos pages unread)
    (one : Llama2c.word d.args 2 = 1) (positive : 0 < (Fread.size d).toNat) (small : (Fread.size d).toNat ≤ 28)
    (null : Fread.dst d = 0) (hole : (Memory.space d.mem).mappingAt? 0 = none)
    (cur : d.mem.current = some l.tid)
    (process : FaultProcess d.mem l.tid) (low : VectorNull.LowPages (Memory.space d.mem)) :
    if Fread.first d = Fread.last d then NullRead.EmptyReady d else FreadNull.BufferedReady d := by
  have h := setup.room
  have size : Fread.size d ≠ 0 := fun z => by rw [z] at positive; exact absurd positive (by decide)
  have en := h.entry one size
  have procAll : ∀ tid, d.mem.current = some tid → FaultProcess d.mem tid := by
    intro tid c'; obtain rfl := Option.some.inj (c'.symm.trans cur); exact process
  by_cases empty : Fread.first d = Fread.last d
  · rw [ite_eq_left empty]
    have stream := markedFileNull h one size
    have initial := Fread.initialFrame d
    refine ⟨en, setup.ret, nullLayoutOf h null empty, null, empty, h.modeRoom initial.space, stream,
      h.modeFrame initial.space, ?_⟩
    intro o mode _ x loop inner child
    have here := markedCurrent setup.refill h stream
    have live := orientedNull here h mode child
    have fsEq := callbackFS loop child
    have tls : Tls inner.mem (Llama2c.word inner.args 53) d.rsp 2208 1112 := fsEq ▸ live.tls
    have push : KeptBytes o.store inner.mem [(Fread.childSlot d, 8)] := child.memory ▸ KeptBytes.store _ _ _
    have fr := initial.trans (mode.frame.trans push)
    obtain ⟨_, bnd, offset⟩ := live.position
    obtain ⟨sp, src, _⟩ := Build.nullCallbackSourceCurrent h child live.sys live.view
      live.file.bufWrite live.image live.fresh positive small null (fun req => by
        obtain ⟨f, fd, inode, _⟩ := fileOffset_fileOfTmpfs (c := inner) offset
          (live.tree ▸ setup.regTmp) (Nat.le_trans (Nat.add_le_add bnd req) File.frozenOffsetBound)
        exact ⟨f, fd, inode⟩) setup.fpTop setup.stackTop
        (live.view ▸ hole) (.inr (live.view ▸ low))
    have entry := h.callbackEntry here.view here.file mode child positive
    have bound : (Fread.dst d).toNat + (Fread.size d).toNat ≤ Memory.userLimit := by
      rw [null]; change 0 + (Fread.size d).toNat ≤ Memory.userLimit
      have : 28 ≤ Memory.userLimit := by decide
      omega
    have tpDest : NumDisjoint (Llama2c.word inner.args 53, 8) (Fread.dst d, (Fread.size d).toNat) := by
      rw [fsEq, setup.fsEq, null]; right; change 0 + (Fread.size d).toNat ≤ 0x418078; omega
    have destGap : (Fread.dst d).toNat + (Fread.size d).toNat ≤ d.rsp.toNat - 2208 := by
      have b := setup.below
      rw [null]; change 0 + (Fread.size d).toNat ≤ d.rsp.toNat - 2208
      unfold dataBase dataLen at b; omega
    have procInner : ∀ tid, inner.mem.current = some tid → FaultProcess inner.mem tid := by
      intro tid c'
      obtain ⟨_, same⟩ := fr.eq
      have c0 : d.mem.current = some tid := by rw [← c', same]
      obtain rfl := Option.some.inj (c0.symm.trans cur)
      exact process.kept fr
    let a : NullCallback.Activation := ⟨inner, regularBuf d, 4, sp, _, pages, src⟩
    refine ⟨a, rfl, ⟨entry.1, Build.nullCallbackLayout h child live.view positive small null hole,
      h.callbackScratch bound child live.view positive tls tpDest (fsEq ▸ live.tpFile) (fsEq ▸ live.errnoFile),
      entry.2.1, live.sys.ready.quiet, fun t _ => live.sys.ready.noHandler t _, procInner,
      by rw [live.view]; exact low⟩, ?_⟩
    exact h.callbackFrame bound (.inl destGap) child live.view positive
      (callbackPreparedTls child (h.window.of_space live.view) tls).1.errnoOut
  · rw [ite_eq_right empty]
    exact ⟨en, null, empty, h.prefixRead, hole, procAll, low⟩

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
