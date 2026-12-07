import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeaderReadProof
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadCall
import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopReadSeam
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadCall

/-! Regular (`dst ≠ 0`) loop `fread` for the tokenizer record loop (`score`,
    `length`, `piece`) on `FreadCurrent.regularReadSpec`: the generic entry
    setup (`buildLoopSetup`, the loop analogue of `buildHeaderSetup`), with
    the destination either inside a live heap allocation other than the FILE
    or the length scratch word at `S - 60`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng Musl.Stdio Img Llama2c.Calls
open Llama2c.ReadCheckpoint (FileImage FileOffset UnmappedFile RegularFileRoom StdioLayout callbackPositions
  callbackFS callbackPreparedTls regularBuf readDestination)
open Basic.Frame (Survives Mapped)

set_option maxRecDepth 16000

/-! ## Generic `ReadRoomCurrent` for any `RegularFileRoom` destination -/

theorem readRoomCurrentOf {c above initial id pages bytes pos left}
    (h : RegularFileRoom c above .tokenizer)
    (current : RegularRefillCurrent c above initial id pages bytes c.mem)
    (cur : File.Cursor c.mem (Fread.fp c) id bytes pos left)
    (whole : Writable Img.code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase + dataLen ≤ c.rsp.toNat - 2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.dst c, (Fread.size c).toNat))
    (tpDest : NumDisjoint (Llama2c.word c.args 53, 8) (Fread.dst c, (Fread.size c).toNat))
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.fp c, allocationBytes))
    (fixed : Musl.errnoSlotOf c.args c.mem = 0x4180ac)
    (errDest : NumDisjoint (Fread.dst c, (Fread.size c).toNat) ((0x4180ac : Ptr), 4)) :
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
    have gap : NumDisjoint (Fread.dst c, (Fread.size c).toNat) (Musl.errnoSlot a.caller.mem (Llama2c.word a.caller.args 53), 4) := by
      rw [fs, live.errnoEntry, fixed]; exact errDest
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

/-! ## Loop `fread` destinations -/

/-- Where a regular loop read writes: inside a live allocation other than the
    FILE (`score`, `piece`), or the length scratch word at `S - 60`. -/
def LoopDst (l : Launch) (entry : List Decision) (J : HeapState) (fp : Ptr) (dst : Ptr) (size : Nat) : Prop :=
  (∃ allocBase allocLen, (allocBase, allocLen) ∈ J.allocs ∧ allocBase ≠ fp ∧
      Within (dst, size) (allocBase, allocLen)) ∨
    (dst = reg (atPrefix l entry) .rsp - 60 ∧ size = 4)

/-- Entry facts of one regular loop `fread` on `d = Build.readCtx f v w k`. -/
structure LoopSetup (l : Launch) (entry : List Decision) (J : HeapState) (y : State image)
    (d : Call) (fp : Ptr) (pos : Nat) (pages : ReadFileVector.Pages) (unread : Nat) : Prop where
  memEq : d.mem = y.machine.external
  room : RegularFileRoom d 1112 .tokenizer
  refill : RegularRefillCurrent d 1112 l.initial l.ports.tokenizer pages Spec.Llama2c.tokBytes.toList d.mem
  cursor : File.Cursor d.mem (Fread.fp d) l.ports.tokenizer Spec.Llama2c.tokBytes.toList pos unread
  whole : Writable Img.code d.mem (Fread.fp d) allocationBytes
  en : Fread.Entry d
  ret : d.Returnable
  df : d.args[22].get 1 = 0
  fpEq : Fread.fp d = fp
  spEq : d.rsp = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056
  fsEq : Llama2c.word d.args 53 = 0x418078
  errnoEq : Musl.errnoSlotOf d.args d.mem = 0x4180ac
  below : dataBase + dataLen ≤ d.rsp.toNat - 2208
  dataDest : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.dst d, (Fread.size d).toNat)
  tpDest : NumDisjoint (Llama2c.word d.args 53, 8) (Fread.dst d, (Fread.size d).toNat)
  staticFile : NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.fp d, allocationBytes)
  slabDest : NumDisjoint ((0x416fa0 : Ptr), 0x1220) (Fread.dst d, (Fread.size d).toNat)
  slabFile : NumDisjoint ((0x416fa0 : Ptr), 0x1220) (Fread.fp d, allocationBytes)
  nestedLayout : StdioLayout (heapEnv l) 0x418078 d.rsp 2208 1112
  fpTop : (Fread.fp d).toNat + 1264 ≤ AddressSpace.userAddressLimit
  dstTop : (Fread.dst d).toNat + (Fread.size d).toNat ≤ AddressSpace.userAddressLimit
  stackTop : d.rsp.toNat + 1112 ≤ AddressSpace.userAddressLimit
  ready : FreadCurrent.RegularReady d
  readRoom : ReadRoomCurrent d unread
  own : (fp, allocationBytes) ∈ J.allocs

theorem buildLoopSetup {l entry H₀ ds J fp pos} {y : State image} {d : Call}
    (cut : CutState l .tokenizer entry H₀)
    (memEq : d.mem = y.machine.external)
    (fpArg : Fread.fp d = fp)
    (spArg : d.rsp = reg (atPrefix l entry) .rsp - 80)
    (fsArg : Llama2c.word d.args 53 = 0x418078)
    (dfArg : d.args[22].get 1 = 0)
    (retWord : memLoad d.mem d.rsp 64 = 0x404459 ∨ memLoad d.mem d.rsp 64 = 0x40447a ∨
      memLoad d.mem d.rsp 64 = 0x4044af)
    (one : Llama2c.word d.args 2 = 1)
    (positive : 0 < (Fread.size d).toNat) (small : (Fread.size d).toNat ≤ 27)
    (dst : LoopDst l entry J fp (Fread.dst d) (Fread.size d).toNat)
    (frame80 : TokFrame l entry H₀ ds J y.machine 80)
    (physY : AllocatorReplies.PhysicalFacts l y.machine)
    (fileY : FileStateAt l J y.machine fp pos) :
    ∃ pages unread, LoopSetup l entry J y d fp pos pages unread := by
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
    rcases retWord with e | e | e <;> rw [e] <;> decide
  obtain ⟨_, own, repY, _⟩ := fileY.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
  have invY : HeapInv (heapEnv l) d.mem J := memEq ▸ frame80.heap.inv
  have fpTop : fp.toNat + 1264 ≤ AddressSpace.userAddressLimit := invY.1.allocBelowTaskSize own
  have fpRW : Readable d.mem fp allocationBytes ∧ Writable Img.code d.mem fp allocationBytes := by
    obtain ⟨regR, hReg, ⟨o, ho⟩, hLo, hHi⟩ := invY.1.allocsGroup (fp, allocationBytes) own
    obtain ⟨rdR, wrR⟩ := invY.2.1.rw regR hReg (by rw [ho]; rfl)
    exact ⟨rdR.sub hLo hHi, wrR.sub hLo hHi⟩
  have fpApart {p_ : Ptr} {n_ : Nat} (foreign : FileHeap.Foreign (heapEnv l) p_ n_) :
      NumDisjoint (fp, allocationBytes) (p_, n_) := alloc_foreign invY own foreign
  have fileAt : FileRep d.mem fp .tokenizer := memEq ▸ repY
  have dataFor : FileHeap.Foreign (heapEnv l) (BitVec.ofNat 64 dataBase) dataLen :=
    ⟨_, layoutOuter.dataSeg, by decide, by decide⟩
  have slabFor : FileHeap.Foreign (heapEnv l) (0x416fa0 : Ptr) 0x1220 :=
    ⟨_, layoutOuter.dataSeg, Nat.le_refl _, Nat.le_refl _⟩
  have tpFor : FileHeap.Foreign (heapEnv l) (0x418078 : Ptr) 8 :=
    ⟨_, layoutOuter.dataSeg, by decide, by decide⟩
  -- Destination: room and the disjointness / top facts for both cases.
  have destFacts : RegularFileRoom d 1112 .tokenizer ∧
      NumDisjoint (BitVec.ofNat 64 dataBase, dataLen) (Fread.dst d, (Fread.size d).toNat) ∧
      NumDisjoint ((0x418078 : Ptr), 8) (Fread.dst d, (Fread.size d).toNat) ∧
      NumDisjoint ((0x416fa0 : Ptr), 0x1220) (Fread.dst d, (Fread.size d).toNat) ∧
      (Fread.dst d).toNat + (Fread.size d).toNat ≤ AddressSpace.userAddressLimit ∧
      NumDisjoint (Fread.dst d, (Fread.size d).toNat) ((0x4180ac : Ptr), 4) := by
    rcases dst with ⟨aB, aL, dOwn, dNe, sub⟩ | ⟨dEq, sz⟩
    · have room := RegularFileRoom.ofAllocation (H := J) (ptr := aB) (n := aL) child (by decide) geo invY (.inr rfl)
        (fpArg ▸ fileAt) (fpArg ▸ own) dOwn (fpArg ▸ dNe) sub
      have away {p_ : Ptr} {n_ : Nat} (foreign : FileHeap.Foreign (heapEnv l) p_ n_) :
          NumDisjoint (p_, n_) (Fread.dst d, (Fread.size d).toNat) :=
        (NumDisjoint.within sub ⟨Nat.le_refl _, Nat.le_refl _⟩ (alloc_foreign invY dOwn foreign)).symm
      have aTop : aB.toNat + aL ≤ AddressSpace.userAddressLimit := invY.1.allocBelowTaskSize dOwn
      have h2 : (Fread.dst d).toNat + (Fread.size d).toNat ≤ aB.toNat + aL := sub.2
      have errFor : FileHeap.Foreign (heapEnv l) (0x4180ac : Ptr) 4 :=
        ⟨_, layoutOuter.dataSeg, by decide, by decide⟩
      exact ⟨room, away dataFor, away tpFor, away slabFor, by omega, (away errFor).symm⟩
    · have dstNat : (Fread.dst d).toNat = outerRsp.toNat - 1036 := by
        have e : Fread.dst d = outerRsp - BitVec.ofNat 64 1036 := by rw [dEq]; dsimp [outerRsp, S]; bv_omega
        rw [e]; exact winY.at_ (k := 1036) (by decide)
      have put : Writable Img.code d.mem (Fread.dst d) (Fread.size d).toNat := by
        have e : Fread.dst d = outerRsp - BitVec.ofNat 64 1036 := by rw [dEq]; dsimp [outerRsp, S]; bv_omega
        rw [e, sz]; exact winY.writeAt (k := 1036) (by decide) (by decide)
      have room := RegularFileRoom.ofStack child (by decide) (.inr rfl) (fpArg ▸ fileAt) (fpArg ▸ fpRW.1)
        (fpArg ▸ fpApart geo.stackForeign) (by omega) (by rw [sz]; omega) put
      refine ⟨room, ?_, ?_, ?_, by rw [dstNat, sz]; omega, .inr (by change 0x4180ac + 4 ≤ (Fread.dst d).toNat; omega)⟩
      · left; change (BitVec.ofNat 64 dataBase).toNat + dataLen ≤ (Fread.dst d).toNat
        have hdb : (BitVec.ofNat 64 dataBase).toNat = dataBase := by decide
        rw [hdb, dstNat]; unfold dataBase dataLen; omega
      · left; change 0x418078 + 8 ≤ (Fread.dst d).toNat; omega
      · left; change 0x416fa0 + 0x1220 ≤ (Fread.dst d).toNat; omega
  obtain ⟨room, dataDest, tpDest0, slabDest, dstTop, errDest⟩ := destFacts
  have tpDest : NumDisjoint (Llama2c.word d.args 53, 8) (Fread.dst d, (Fread.size d).toNat) := by
    rw [fsArg]; exact tpDest0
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
      NumDisjoint (p_, n_) (Fread.fp d, allocationBytes) := fpArg ▸ (fpApart foreign).symm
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
  have staticFile := gap dataFor
  have slabFile := gap slabFor
  have whole : Writable Img.code d.mem (Fread.fp d) allocationBytes := fpArg ▸ fpRW.2
  have en := room.entry one (by intro z; rw [z] at positive; exact absurd positive (by decide))
  have ready := current.regular room whole en ret dfArg (by omega) regTmp File.frozenOffsetBound
    staticBelow dataDest tpDest staticFile (fpArg ▸ fpTop) dstTop (by rw [spNat]; omega)
  have readRoom := readRoomCurrentOf room current cursD whole en staticBelow dataDest tpDest staticFile
    errnoEq errDest
  exact ⟨pages, unreadY, ⟨memEq, room, current, cursD, whole, en, ret, dfArg, fpArg, spEq, fsArg, errnoEq,
    staticBelow, dataDest, tpDest, staticFile, slabDest, slabFile, geo,
    fpArg ▸ fpTop, dstTop, by rw [spNat]; omega, ready, readRoom, own⟩⟩

/-! ## Post-return facts of a regular loop `fread` -/

/-- The entry frame's FileImage.kept ranges lie apart from `fread`'s stack scratch
    `[S - 336, S - 80)` and from the length scratch word `[S - 60, S - 56)`. -/
theorem frameKeepAway {l entry H₀ ds J} {s : KernelState} (cut : CutState l .tokenizer entry H₀)
    (frame : TokFrame l entry H₀ ds J s 80) :
    ∀ r ∈ frameKeep (atPrefix l entry),
      NumDisjoint r ((reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1312, 256) ∧
      NumDisjoint r ((reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1036, 4) := by
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let outerRsp := S + 8 + 968
  have win : Window s.external outerRsp 32712 56 := frame.heap.window
  have low := win.low
  have high := win.high
  have stackBase : 0x419000 ≤ outerRsp.toNat - 32712 := frame.layout.stackBase
  have n1312 : (outerRsp - BitVec.ofNat 64 1312).toNat = outerRsp.toNat - 1312 := win.at_ (by decide)
  have n1036 : (outerRsp - BitVec.ofNat 64 1036).toNat = outerRsp.toNat - 1036 := win.at_ (by decide)
  intro r hr
  simp only [frameKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e : base = outerRsp - 968 := by dsimp [base, outerRsp]; bv_omega
    have n : base.toNat = outerRsp.toNat - 968 := e ▸ win.at_ (k := 968) (by decide)
    exact ⟨.inr (by change (outerRsp - BitVec.ofNat 64 1312).toNat + 256 ≤ base.toNat; rw [n1312, n]; omega),
      .inr (by change (outerRsp - BitVec.ofNat 64 1036).toNat + 4 ≤ base.toNat; rw [n1036, n]; omega)⟩
  · have e : base + 912 = outerRsp - 56 := by dsimp [base, outerRsp]; bv_omega
    have n : (base + 912).toNat = outerRsp.toNat - 56 := e ▸ win.at_ (k := 56) (by decide)
    exact ⟨.inr (by change (outerRsp - BitVec.ofNat 64 1312).toNat + 256 ≤ (base + 912).toNat; rw [n1312, n]; omega),
      .inr (by change (outerRsp - BitVec.ofNat 64 1036).toNat + 4 ≤ (base + 912).toNat; rw [n1036, n]; omega)⟩
  · have hArgv : outerRsp.toNat ≤ (memLoad s₀.external (base + 8) 64).toNat := cut.extra.1.argvHigh
    exact ⟨.inr (by change (outerRsp - BitVec.ofNat 64 1312).toNat + 256 ≤ (memLoad s₀.external (base + 8) 64).toNat; rw [n1312]; omega),
      .inr (by change (outerRsp - BitVec.ofNat 64 1036).toNat + 4 ≤ (memLoad s₀.external (base + 8) 64).toNat; rw [n1036]; omega)⟩
  · have : Llama2c.Main.Mode.Test.generate.literal.toNat + 9 ≤ 0x416360 := (by decide)
    exact ⟨.inl (by change Llama2c.Main.Mode.Test.generate.literal.toNat + 9 ≤ (outerRsp - BitVec.ofNat 64 1312).toNat; rw [n1312]; omega),
      .inl (by change Llama2c.Main.Mode.Test.generate.literal.toNat + 9 ≤ (outerRsp - BitVec.ofNat 64 1036).toNat; rw [n1036]; omega)⟩
  · have : Llama2c.Main.Mode.Test.chat.literal.toNat + 5 ≤ 0x416360 := (by decide)
    exact ⟨.inl (by change Llama2c.Main.Mode.Test.chat.literal.toNat + 5 ≤ (outerRsp - BitVec.ofNat 64 1312).toNat; rw [n1312]; omega),
      .inl (by change Llama2c.Main.Mode.Test.chat.literal.toNat + 5 ≤ (outerRsp - BitVec.ofNat 64 1036).toNat; rw [n1036]; omega)⟩
  · have e : base - 1729 = outerRsp - 2697 := by dsimp [base, outerRsp]; bv_omega
    have n : (base - 1729).toNat = outerRsp.toNat - 2697 := e ▸ win.at_ (k := 2697) (by decide)
    exact ⟨.inl (by change (base - 1729).toNat + 1 ≤ (outerRsp - BitVec.ofNat 64 1312).toNat; rw [n1312, n]; omega),
      .inl (by change (base - 1729).toNat + 1 ≤ (outerRsp - BitVec.ofNat 64 1036).toNat; rw [n1036, n]; omega)⟩
  · have e : base - 1217 = outerRsp - 2185 := by dsimp [base, outerRsp]; bv_omega
    have n : (base - 1217).toNat = outerRsp.toNat - 2185 := e ▸ win.at_ (k := 2185) (by decide)
    exact ⟨.inl (by change (base - 1217).toNat + 1 ≤ (outerRsp - BitVec.ofNat 64 1312).toNat; rw [n1312, n]; omega),
      .inl (by change (base - 1217).toNat + 1 ≤ (outerRsp - BitVec.ofNat 64 1036).toNat; rw [n1036, n]; omega)⟩

/-- Destination-dependent separation: the destination avoids the heap's
    metadata fields, the entry frame's FileImage.kept ranges and the stack window from
    `S - 56` up. -/
theorem loopDstAway {l entry H₀ ds J fp} {y : State image} {d : Call}
    (cut : CutState l .tokenizer entry H₀)
    (memEq : d.mem = y.machine.external)
    (_fsEq : Llama2c.word d.args 53 = 0x418078)
    (tpDest : NumDisjoint (Llama2c.word d.args 53, 8) (Fread.dst d, (Fread.size d).toNat))
    (dstTop : (Fread.dst d).toNat + (Fread.size d).toNat ≤ AddressSpace.userAddressLimit)
    (dst : LoopDst l entry J fp (Fread.dst d) (Fread.size d).toNat)
    (frame80 : TokFrame l entry H₀ ds J y.machine 80) :
    (∀ f ∈ J.fields, NumDisjoint f.range (Fread.dst d, (Fread.size d).toNat)) ∧
    (∀ r ∈ frameKeep (atPrefix l entry), NumDisjoint r (Fread.dst d, (Fread.size d).toNat)) ∧
    (∀ r : Range, Within r ((reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1032, 1088) →
      NumDisjoint r (Fread.dst d, (Fread.size d).toNat)) := by
  let S := reg (atPrefix l entry) .rsp
  let outerRsp := S + 8 + 968
  have winD : Window d.mem outerRsp 32712 56 := memEq ▸ frame80.heap.window
  have invD : HeapInv (heapEnv l) d.mem J := memEq ▸ frame80.heap.inv
  have low := winD.low
  have high := winD.high
  have n1032 : (outerRsp - BitVec.ofNat 64 1032).toNat = outerRsp.toNat - 1032 := winD.at_ (by decide)
  have lim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  rcases dst with ⟨aB, aL, dOwn, _, sub⟩ | ⟨dEq, sz⟩
  · refine ⟨(allocSafe invD dOwn sub tpDest
      (by show (Fread.dst d).toNat + (Fread.size d).toNat ≤ Memory.userLimit; omega)).2.1, ?_, ?_⟩
    · intro r hr
      have hOff := frame80.heap.keepOff r hr
      obtain ⟨regR, hReg, _, hLo, hHi⟩ := invD.1.allocsGroup (aB, aL) dOwn
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨hLo, hHi⟩ (keepRange_apart (hOff.1 regR hReg)))
    · intro r hr
      have away := alloc_foreign invD dOwn frame80.layout.stackForeign
      have inWin : Within r (windowRange outerRsp 32712 56) := by
        change (outerRsp - BitVec.ofNat 64 32712).toNat ≤ r.1.toNat ∧
          r.1.toNat + r.2 ≤ (outerRsp - BitVec.ofNat 64 32712).toNat + (32712 + 56)
        have h1 := hr.1; have h2 := hr.2
        change (outerRsp - BitVec.ofNat 64 1032).toNat ≤ r.1.toNat at h1
        change r.1.toNat + r.2 ≤ (outerRsp - BitVec.ofNat 64 1032).toNat + 1088 at h2
        rw [winD.base]; rw [n1032] at h1 h2; omega
      exact (NumDisjoint.within sub inWin away).symm
  · have e : Fread.dst d = outerRsp - BitVec.ofNat 64 1036 := by rw [dEq]; dsimp [outerRsp, S]; bv_omega
    have dstNat : (Fread.dst d).toNat = outerRsp.toNat - 1036 := by rw [e]; exact winD.at_ (k := 1036) (by decide)
    refine ⟨?_, ?_, ?_⟩
    · have inW : InWindow outerRsp 32712 56 (Fread.dst d, (Fread.size d).toNat) :=
        ⟨1036, by decide, by show (Fread.size d).toNat ≤ 1036 + 56; omega, e⟩
      exact (frame80.heap.windowSafe inW).2.1
    · intro r hr
      have := (frameKeepAway cut frame80 r hr).2
      rw [e, sz]; exact this
    · intro r hr
      have h1 := hr.1
      change (outerRsp - BitVec.ofNat 64 1032).toNat ≤ r.1.toNat at h1
      rw [n1032] at h1
      exact .inr (by change (Fread.dst d).toNat + (Fread.size d).toNat ≤ r.1.toNat; rw [dstNat, sz]; omega)

/-- **Post-return facts of a regular loop `fread`** on
    `FreadCurrent.regularSpec`: the frame's memory, the `PipeStdioInv`, the
    short-read consumption, the full-read cursor and delivered bytes, the
    space and pipes, and byte preservation outside the four written ranges. -/
theorem loopReadPost {l entry H₀ ds J fp pos pages unread} {y : State image} {d : Call} {out rs}
    (cut : CutState l .tokenizer entry H₀)
    (setup : LoopSetup l entry J y d fp pos pages unread)
    (dst : LoopDst l entry J fp (Fread.dst d) (Fread.size d).toNat)
    (frame80 : TokFrame l entry H₀ ds J y.machine 80)
    (fileY : FileStateAt l J y.machine fp pos)
    (post : FreadCurrent.regularSpec.post d out rs) :
    TokMem l entry J out.store ∧
    PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] { y.machine with external := out.store } ∧
    (Llama2c.word out.values 0 = 0 → ExitFile.consumed out.store fp) ∧
    (Llama2c.word out.values 0 = 1 →
      FileStateAt l J { y.machine with external := out.store } fp (pos + (Fread.size d).toNat) ∧
      ∀ i < (Fread.size d).toNat, memLoad out.store (Fread.dst d + BitVec.ofNat 64 i) 8 =
        (Spec.Llama2c.tokBytes.toList.getD (pos + i) 0).toBitVec) ∧
    Memory.space out.store = Memory.space d.mem ∧ out.store.pipes = d.mem.pipes ∧
    (∀ p : Ptr, p.toNat < Memory.userLimit →
      Apart d.mem p 1 (Fread.dst d) (Fread.size d).toNat →
      Apart d.mem p 1 fp allocationBytes → Apart d.mem p 1 0x4180ac 4 →
      ((reg (atPrefix l entry) .rsp - 80).toNat ≤ p.toNat ∨
        p.toNat < (reg (atPrefix l entry) .rsp + 8 + 968).toNat - 32712) →
      memByte out.store p = memByte d.mem p) := by
  let slot := cut.extra.1
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let outerRsp := S + 8 + 968
  have memEq := setup.memEq
  have winD : Window d.mem outerRsp 32712 56 := memEq ▸ frame80.heap.window
  have invD : HeapInv (heapEnv l) d.mem J := memEq ▸ frame80.heap.inv
  have low := winD.low
  have high := winD.high
  have stackBase : 0x419000 ≤ outerRsp.toNat - 32712 := frame80.layout.stackBase
  have topOuter : outerRsp.toNat + 56 ≤ AddressSpace.userAddressLimit := slot.top
  have limLe : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have spNat : d.rsp.toNat = outerRsp.toNat - 1056 := setup.spEq ▸ winD.at_ (k := 1056) (by decide)
  have sp256Nat : (d.rsp - 256).toNat = outerRsp.toNat - 1312 := by
    have e : d.rsp - 256 = outerRsp - 1312 := by rw [setup.spEq, BitVec.sub_sub]; rfl
    rw [e]; exact winD.at_ (k := 1312) (by decide)
  have dstTop := setup.dstTop
  have fpLow : fp.toNat + allocationBytes ≤ Memory.userLimit := by
    have h1 := setup.fpTop
    rw [setup.fpEq] at h1
    change fp.toNat + 1264 ≤ Memory.userLimit
    omega
  obtain ⟨awayFields, awayKeep, awayTop⟩ :=
    loopDstAway cut memEq setup.fsEq setup.tpDest setup.dstTop dst frame80
  have stD : PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] { y.machine with external := d.mem } :=
    fileY.stdio.sameStore memEq
  have pristineD : Llama2c.Main.BuildTokenizerSampler.Pristine l { y.machine with external := d.mem } :=
    fileY.pristine.sameStore memEq
  have wLow : ∀ r ∈ Basic.Frame.freadWrites d, r.1.toNat + r.2 ≤ Memory.userLimit := by
    intro r hr
    simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · dsimp only; rw [sp256Nat]; omega
    · rw [setup.fpEq]; exact fpLow
    · dsimp only; omega
    · rw [setup.errnoEq]; decide
  have apartFread {a_ : Ptr} {len : Nat} (hlo : a_.toNat + len ≤ Memory.userLimit)
      (hSp : NumDisjoint (a_, len) (d.rsp - 256, 256))
      (hFp : NumDisjoint (a_, len) (fp, allocationBytes))
      (hDst : NumDisjoint (a_, len) (Fread.dst d, (Fread.size d).toNat))
      (hErr : NumDisjoint (a_, len) (0x4180ac, 4)) :
      ∀ r ∈ Basic.Frame.freadWrites d, Apart d.mem a_ len r.1 r.2 := by
    intro r hr
    apply winD.injective.apart hlo (wLow r hr)
    simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hSp
    · rw [setup.fpEq]; exact hFp
    · exact hDst
    · rw [setup.errnoEq]; exact hErr
  have fsDst : NumDisjoint ((0x418078 : Ptr), 8) (Fread.dst d, (Fread.size d).toNat) := by
    have h := setup.tpDest; rw [setup.fsEq] at h; exact h
  have hFsApart : ∀ r ∈ Basic.Frame.freadWrites d, Apart d.mem (Llama2c.word d.args 53) 8 r.1 r.2 := by
    rw [setup.fsEq]
    exact apartFread (by decide) (.inl (by rw [sp256Nat]; change 0x418078 + 8 ≤ outerRsp.toNat - 1312; omega))
      (by simpa only [setup.fsEq, setup.fpEq] using setup.refill.tpFile) fsDst
      (by unfold NumDisjoint; decide)
  obtain ⟨frOut, viewOut⟩ := FreadCurrent.freadCurrent_frame setup.ready (by rw [spNat]; omega)
    (by rw [spNat]; omega) (setup.fpEq ▸ fpLow) (by omega) hFsApart post
  have kkOut := freadCurrent_kernelKeep (l := l) post
  obtain ⟨repOut, onFull, onZero⟩ := progressResult setup.readRoom setup.ready setup.refill.toRefillKernelCurrent setup.room.rep setup.cursor post
  rw [setup.fpEq] at repOut onZero
  have fpStackGap : NumDisjoint (fp, allocationBytes) (windowRange outerRsp 32712 56) :=
    alloc_foreign invD setup.own frame80.layout.stackForeign
  have fpDataGap : NumDisjoint (fp, allocationBytes) (0x416fa0, 0x1220) :=
    alloc_foreign invD setup.own ⟨_, frame80.layout.dataSeg, Nat.le_refl _, Nat.le_refl _⟩
  have keepRangeBytes {a_ : Ptr} {len : Nat} (rd : Readable d.mem a_ len)
      (hSp : NumDisjoint (a_, len) (d.rsp - 256, 256))
      (hFp : NumDisjoint (a_, len) (fp, allocationBytes))
      (hDst : NumDisjoint (a_, len) (Fread.dst d, (Fread.size d).toNat))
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
      (hDst : NumDisjoint (a_, bits / 8) (Fread.dst d, (Fread.size d).toNat))
      (hErr : NumDisjoint (a_, bits / 8) (0x4180ac, 4)) :
      memLoad out.store a_ bits = memLoad d.mem a_ bits :=
    frOut.load (Mapped.of_readable rd) (apartFread rd.1 hSp hFp hDst hErr)
  have dataSegKeep {a_ : Ptr} {bits : Nat} (rd : Readable d.mem a_ (bits / 8))
      (hLo : 0x416fa0 ≤ a_.toNat) (hHi : a_.toNat + bits / 8 ≤ 0x4180ac) :
      memLoad out.store a_ bits = memLoad d.mem a_ bits := by
    have part : Within (a_, bits / 8) (0x416fa0, 0x1220) := ⟨hLo, by change a_.toNat + bits / 8 ≤ 0x416fa0 + 0x1220; omega⟩
    exact keepLoad rd (.inl (by change a_.toNat + bits / 8 ≤ (d.rsp - 256).toNat; rw [sp256Nat]; omega))
      (NumDisjoint.within part ⟨Nat.le_refl _, Nat.le_refl _⟩ fpDataGap.symm)
      (NumDisjoint.within part ⟨Nat.le_refl _, Nat.le_refl _⟩ setup.slabDest) (.inl hHi)
  -- Calls.Window ranges from `S - 56` up keep their loads.
  have topKeep {a_ : Ptr} {bits j : Nat} (hj : j ≤ 1032) (hn : bits / 8 ≤ j + 56)
      (aNat : a_.toNat = outerRsp.toNat - j) (rdD : Readable d.mem a_ (bits / 8)) :
      memLoad out.store a_ bits = memLoad d.mem a_ bits := by
    have part : Within (a_, bits / 8) (windowRange outerRsp 32712 56) := by
      change (outerRsp - BitVec.ofNat 64 32712).toNat ≤ a_.toNat ∧
        a_.toNat + bits / 8 ≤ (outerRsp - BitVec.ofNat 64 32712).toNat + (32712 + 56)
      rw [winD.base, aNat]; omega
    exact keepLoad rdD (.inr (by rw [sp256Nat, aNat]; omega))
      (NumDisjoint.within part ⟨Nat.le_refl _, Nat.le_refl _⟩ fpStackGap.symm)
      (awayTop _ (by
        change (outerRsp - BitVec.ofNat 64 1032).toNat ≤ a_.toNat ∧
          a_.toNat + bits / 8 ≤ (outerRsp - BitVec.ofNat 64 1032).toNat + 1088
        rw [winD.at_ (k := 1032) (by decide), aNat]; omega))
      (.inr (by change 0x4180ac + 4 ≤ a_.toNat; rw [aNat]; omega))
  -- HeapInv and HeapHere on out.store
  have heapSafeW : ∀ r ∈ Basic.Frame.freadWrites d, r.1.toNat + r.2 ≤ Memory.userLimit ∧ ∀ f ∈ J.fields, NumDisjoint f.range r := by
    intro r hr
    refine ⟨wLow r hr, ?_⟩
    simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have inW : InWindow outerRsp 32712 56 (d.rsp - 256, 256) :=
        ⟨1312, by decide, by change 256 ≤ 1312 + 56; decide, by rw [setup.spEq, BitVec.sub_sub]; rfl⟩
      exact (frame80.heap.windowSafe inW).2.1
    · rw [setup.fpEq]
      exact (allocSafe invD setup.own ⟨Nat.le_refl _, Nat.le_refl _⟩
        (by simpa only [setup.fsEq, setup.fpEq] using setup.refill.tpFile) fpLow).2.1
    · exact awayFields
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
  -- `TokMem` components
  have savedWord {dOff val : Nat} (small : dOff ≤ 56) (fits : val < 2 ^ 64)
      (old : Composition.Word y.machine (S - BitVec.ofNat 64 dOff) 8 val)
      (s' : KernelState) (hs' : s'.external = out.store) :
      Composition.Word s' (S - BitVec.ofNat 64 dOff) 8 val := by
    have addrEq : S - BitVec.ofNat 64 dOff = outerRsp - BitVec.ofNat 64 (976 + dOff) := by
      dsimp [outerRsp]; rw [BitVec.ofNat_add]; bv_omega
    have aNat : (S - BitVec.ofNat 64 dOff).toNat = outerRsp.toNat - (976 + dOff) :=
      addrEq ▸ winD.at_ (by omega)
    have rdD : Readable d.mem (S - BitVec.ofNat 64 dOff) 8 := addrEq ▸ winD.readAt (by omega) (by omega)
    have rdO : Readable out.store (S - BitVec.ofNat 64 dOff) 8 := ⟨rdD.1, Accessible.of_space' viewOut rdD.2⟩
    have eqLoad : memLoad out.store (S - BitVec.ofNat 64 dOff) 64 = memLoad d.mem (S - BitVec.ofNat 64 dOff) 64 :=
      topKeep (j := 976 + dOff) (by omega) (by omega) aNat rdD
    have hTop : (S - BitVec.ofNat 64 dOff).toNat + 8 ≤ AddressSpace.userAddressLimit := by
      rw [aNat]; omega
    exact keepPhysicalWord (s := y.machine) (z := s') fits (memEq ▸ rdD) (hs' ▸ rdO) hTop
      (by rw [hs', ← memEq]; exact eqLoad) old
  have keptFrame : BytesKept s₀.external out.store (frameKeep s₀) := by
    intro r hr i hi
    have prev := frame80.kept r hr i hi
    rw [← memEq] at prev
    refine Eq.trans ?_ prev
    have rdMax : Readable d.mem r.1 (max 1 r.2) := memEq ▸ frame80.heap.keepMapped r hr
    have rd1 : Readable d.mem r.1 r.2 := rdMax.sub (Nat.le_refl _) (by omega)
    have hOff := frame80.heap.keepOff r hr
    have hFp : NumDisjoint r (fp, allocationBytes) := by
      obtain ⟨regR, hReg, _, hLo, hHi⟩ := invD.1.allocsGroup (fp, allocationBytes) setup.own
      have hDisjReg := hOff.1 regR hReg
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨hLo, hHi⟩ (keepRange_apart hDisjReg)
    have hErr : NumDisjoint r (0x4180ac, 4) := by
      have hE := hOff.2.2; unfold errnoAddr at hE; simpa using hE
    have hSp : NumDisjoint r (d.rsp - 256, 256) := by
      have e : d.rsp - 256 = outerRsp - BitVec.ofNat 64 1312 := by rw [setup.spEq, BitVec.sub_sub]; rfl
      rw [e]; exact (frameKeepAway cut frame80 r hr).1
    exact keepRangeBytes rd1 hSp hFp (awayKeep r hr) hErr i hi
  have builtOut : TransformerMem l J out.store base := by
    have bD := memEq ▸ frame80.built
    have keepBase (off bits : Nat) (fit : off + bits / 8 ≤ 368) :
        memLoad out.store (base + BitVec.ofNat 64 off) bits = memLoad d.mem (base + BitVec.ofNat 64 off) bits := by
      have e : base = outerRsp - 968 := by dsimp [base, outerRsp]; bv_omega
      have n : base.toNat = outerRsp.toNat - 968 := e ▸ winD.at_ (k := 968) (by decide)
      have rdB : Readable d.mem base 368 := e ▸ winD.readAt (k := 968) (by decide) (by decide)
      have h369 : base.toNat + 369 ≤ Memory.userLimit := by rw [n]; omega
      have ha : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := toNat_add_ofNat h369 (by omega)
      have rdSub : Readable d.mem (base + BitVec.ofNat 64 off) (bits / 8) :=
        rdB.sub (by rw [ha]; omega) (by rw [ha]; omega)
      exact topKeep (j := 968 - off) (by omega) (by omega) (by rw [ha, n]; omega) rdSub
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
    exact bc.ofFields
      (dataSegKeep (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide))
      (dataSegKeep (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide))
      (dataSegKeep (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide))
  have tokMem : TokMem l entry J out.store :=
    ⟨fun save hs s' eq' => savedWord (by simp only [builderSaves, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (BitVec.isLt _) (frame80.saved save hs) s' eq',
     fun s' eq' => by simpa [S] using savedWord (dOff := 0) (by decide) (by decide) (by simpa [S] using frame80.ret) s' eq',
     heapOut, keptFrame, builtOut, shutOut, tidOut, bcOut⟩
  -- `PipeStdioInv` on `out.store`
  have linksOut := linksPreserved setup.room setup.nestedLayout setup.refill setup.whole setup.ready
    setup.below setup.dataDest setup.tpDest setup.staticFile setup.slabDest setup.slabFile setup.errnoEq post
  rw [setup.fpEq] at linksOut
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
  -- Full read: cursor and bytes
  have onFullOut : Llama2c.word out.values 0 = 1 →
      FileStateAt l J { y.machine with external := out.store } fp (pos + (Fread.size d).toNat) ∧
      ∀ i < (Fread.size d).toNat, memLoad out.store (Fread.dst d + BitVec.ofNat 64 i) 8 =
        (Spec.Llama2c.tokBytes.toList.getD (pos + i) 0).toBitVec := by
    intro isOne
    have prog := onFull isOne
    obtain ⟨leftOut, cursOut, _⟩ := prog.cursor
    rw [setup.fpEq] at cursOut
    have hP (id : PipeId) : Spec.Llama2c.pipeBytes { y.machine with external := out.store } id =
        Spec.Llama2c.pipeBytes { y.machine with external := d.mem } id := by
      unfold Spec.Llama2c.pipeBytes KernelData.pipe?; dsimp only; rw [kkOut.pipes]
    have pristineOut : Llama2c.Main.BuildTokenizerSampler.Pristine l { y.machine with external := out.store } :=
      pristineD.ofFields (hP _) (hP _)
        (by unfold field; dsimp only
            rw [dataSegKeep (a_ := stdin + 8#64) (bits := 64) (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide),
                dataSegKeep (a_ := stdin + 16#64) (bits := 64) (stD.staticIn.readable.sub (by decide) (by decide)) (by decide) (by decide)]
            exact pristineD.empty)
        (fun f hf off hoff => by
          unfold field; dsimp only
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hoff
          rcases hf with rfl | rfl <;> rcases hoff with rfl | rfl
          · exact dataSegKeep (stD.staticOut.readable.sub (by decide) (by decide)) (by decide) (by decide)
          · exact dataSegKeep (stD.staticOut.readable.sub (by decide) (by decide)) (by decide) (by decide)
          · exact dataSegKeep (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide)
          · exact dataSegKeep (stD.staticErr.readable.sub (by decide) (by decide)) (by decide) (by decide))
    exact ⟨⟨stdioOut, ⟨leftOut, cursOut⟩, pristineOut⟩, fun i hi => prog.destination i hi⟩
  -- Byte preservation outside the written ranges
  have keptBytes : ∀ p : Ptr, p.toNat < Memory.userLimit →
      Apart d.mem p 1 (Fread.dst d) (Fread.size d).toNat →
      Apart d.mem p 1 fp allocationBytes → Apart d.mem p 1 0x4180ac 4 →
      ((reg (atPrefix l entry) .rsp - 80).toNat ≤ p.toNat ∨
        p.toNat < (reg (atPrefix l entry) .rsp + 8 + 968).toNat - 32712) →
      memByte out.store p = memByte d.mem p := by
    intro p lo aDst aFp aErr side
    have s80 : (reg (atPrefix l entry) .rsp - 80).toNat = outerRsp.toNat - 1056 := by
      have e : reg (atPrefix l entry) .rsp - 80 = outerRsp - BitVec.ofNat 64 1056 := by dsimp [outerRsp, S, s₀]; bv_omega
      rw [e]; exact winD.at_ (k := 1056) (by decide)
    have hSp : NumDisjoint (p, 1) (d.rsp - 256, 256) := by
      rcases side with h | h
      · rw [s80] at h
        exact .inr (by change (d.rsp - 256).toNat + 256 ≤ p.toNat; rw [sp256Nat]; omega)
      · change p.toNat < outerRsp.toNat - 32712 at h
        exact .inl (by change p.toNat + 1 ≤ (d.rsp - 256).toNat; rw [sp256Nat]; omega)
    by_cases mapped : (Memory.space d.mem).mappingAt? p.toNat = none
    · rw [memByte_kernel _ _ lo, memByte_kernel _ _ lo, viewOut]
      have loc : Memory.location (Memory.space d.mem) p.toNat = none := by
        simp only [Memory.location, AddressSpace.resolve, mapped, Option.bind_none, Option.map_none]
      simp only [Memory.byte, loc]
    · refine frOut.bytes p lo mapped (fun r hr => ?_)
      simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact winD.injective.apart (by omega) (by dsimp only; rw [sp256Nat]; omega) hSp
      · rw [setup.fpEq]; exact aFp
      · exact aDst
      · rw [setup.errnoEq]; exact aErr
  exact ⟨tokMem, stdioOut, onZero, onFullOut, viewOut, kkOut.pipes, keptBytes⟩

/-! ## The regular loop read from `fread`'s entry to the guard block -/

theorem loopPopRead {c : Call} {f : Build.Field} {o rs}
    (post : FreadCurrent.regularReadSpec.post c o rs) (returnPC : c.ret = f.pc) (outer : Build.Frames) :
    Thread.ret image (Build.frames (f.label+1) f.pc outer) o =
      .next (Build.block (f.label+1) f.afterBody o.values o.store outer) := by
  obtain ⟨nominal, abi, _, _, _, same⟩ := post
  have tag := congrArg (fun z : Fread.Out => z.tag) same
  change o.tag = nominal.tag at tag
  unfold Build.frames
  rw [Thread.ret_call, tag, abi.1, returnPC, ite_eq_left (by cases f <;> decide), Thread.enter_of_func Build.lookup]
  cases f <;> rfl

/-- Launch-uniform budget of one regular loop `fread` (at most 27 bytes). -/
noncomputable def loopRegularBudget (l : Launch) : Nat :=
  callsBudget image "fread" FreadCurrent.regularReadSpec 27 + 1 + armedCount l.initial.external

/-- **Regular loop `fread`** (`LoopReadSeam.regularRead`) from the public
    entry to the guard block, on `FreadCurrent.regularReadSpec` over the
    13-function `freadClosure` (`tokFreadToCut`). -/
theorem loopRegularRead {l entry H₀} (cut : CutState l .tokenizer entry H₀)
    {f : Build.Field} {dsY : List Decision} {J : HeapState} {y : State image}
    {v w : Regs} {k : KernelData} {fp : Ptr} {pos : Nat} {b : Nat}
    (hf : f = .score ∨ f = .length ∨ f = .piece)
    (positive : 0 < (f.size v).toNat) (small : (f.size v).toNat ≤ 27)
    (_inFile : pos + (f.size v).toNat ≤ Spec.Llama2c.tokLen)
    (dstCase : (∃ allocBase allocLen, (allocBase, allocLen) ∈ J.allocs ∧ allocBase ≠ fp ∧
          Within (f.dst v k, (f.size v).toNat) (allocBase, allocLen)) ∨
       (f = .length ∧ f.dst v k = reg (atPrefix l entry) .rsp - 60 ∧ (f.size v).toNat = 4))
    (fileArg : f.file v = fp)
    (slotEq : Build.slot v = reg (atPrefix l entry) .rsp - 80)
    (v53 : Llama2c.word v 53 = 0x418078)
    (v22 : v[22].get 1 = 0)
    (retWord : memLoad y.machine.external (reg (atPrefix l entry) .rsp - 80) 64 = f.pc)
    (frame80 : TokFrame l entry H₀ dsY J y.machine 80)
    (_heapY : HeapAt l dsY J)
    (physY : AllocatorReplies.PhysicalFacts l y.machine)
    (fileY : FileStateAt l J y.machine fp pos)
    (args : Build.ReadArgs f v w k)
    (stored : y.machine.external = Build.pushed v (f.store v k) f.pc)
    (ex : (Ladder.trace P l.initial dsY).ending = .exhausted)
    (eqn : atPrefix l dsY = y.machine)
    (ag : Agrees instrs.lifting y)
    (run : Running y l.tid (freadTarget f w (Build.pushed v (f.store v k) f.pc)))
    (only : OnlyTask y.machine l.tid)
    (next : ∀ {ds1 y1 out},
      LoopRegularPost l entry H₀ f dsY J y v w k fp pos ds1 y1 out →
      TokCont l entry ds1 y1.machine b) :
    TokCont l entry dsY y.machine (b + loopRegularBudget l) := by
  let d : Call := Build.readCtx f v w k
  have memEq : d.mem = y.machine.external := stored.symm
  have dstEq : Fread.dst d = f.dst v k := args.dst
  have sizeEq : Fread.size d = f.size v := args.size
  have fpArg : Fread.fp d = fp := args.file.trans fileArg
  have spArg : d.rsp = reg (atPrefix l entry) .rsp - 80 := args.stack.trans slotEq
  have fsArg : Llama2c.word d.args 53 = 0x418078 := by
    have c := congrArg Prod.fst args.controls
    simp only [savedControls] at c
    exact c.trans v53
  have dfArg : d.args[22].get 1 = 0 := (congrArg (Value.get 1) args.df).trans v22
  have retD : d.ret = f.pc := by
    change memLoad d.mem d.rsp 64 = f.pc
    rw [spArg, memEq]; exact retWord
  have retWord' : memLoad d.mem d.rsp 64 = 0x404459 ∨ memLoad d.mem d.rsp 64 = 0x40447a ∨
      memLoad d.mem d.rsp 64 = 0x4044af := by
    have e : memLoad d.mem d.rsp 64 = f.pc := retD
    rcases hf with rfl | rfl | rfl
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  have dst : LoopDst l entry J fp (Fread.dst d) (Fread.size d).toNat := by
    rw [dstEq, sizeEq]
    rcases dstCase with h | ⟨_, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨h1, h2⟩
  obtain ⟨pages, unread, setup⟩ := buildLoopSetup cut memEq fpArg spArg fsArg dfArg retWord' args.one
    (by rw [sizeEq]; exact positive) (by rw [sizeEq]; exact small) dst frame80 physY fileY
  have pre : FreadCurrent.regularReadSpec.pre d w y.machine.external := ⟨⟨rfl, stored⟩, setup.ready⟩
  have fn : image.func "fread" = some (Img.Fn.fread.ir Img.place_fread) := rfl
  have enter : Thread.enterFn image "fread" w y.machine.external (Build.frames (f.label+1) f.pc entryStack) =
      some (freadTarget f w (Build.pushed v (f.store v k) f.pc)) := by
    rw [stored, Thread.enterFn_of_func fn, Thread.enter_of_func fn]; rfl
  have rspY : reg y.machine .rsp = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 80 := frame80.rsp
  have winY := frame80.heap.window
  have stackBase : 0x419000 ≤ (reg (atPrefix l entry) .rsp + 8 + 968).toNat - 32712 := frame80.layout.stackBase
  have floor : 0x401000 + freadClosure.names.maxDepth + 8 ≤ (reg y.machine .rsp).toNat := by
    have e : reg (atPrefix l entry) .rsp - BitVec.ofNat 64 80 =
        (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056 := by bv_omega
    rw [rspY, e, winY.at_ (k := 1056) (by decide)]
    change 0x401000 + Certificates.FileReader.Closure.fileMaxDepth + 8 ≤ _
    unfold Certificates.FileReader.Closure.fileMaxDepth
    have := winY.low
    omega
  have sizeLe : FreadCurrent.regularReadSpec.size d ≤ 27 := by
    change (Fread.size d).toNat ≤ 27; rw [sizeEq]; exact small
  have armed : armedCount y.machine.external ≤ armedCount l.initial.external := frame80.kernel.armedBound
  have result := tokFreadToCut (l := l) (ds := dsY) (x := y) (outer := Build.frames (f.label+1) f.pc entryStack)
    (c := d) (args := w) (stop := TokStop l entry) (b := b) (limit := 27)
    sizeLe pre enter ex eqn ag run only floor physY frame80.kernel
    (by
      intro p z acc u out q inside hist agZ runZ ret post
      refine ⟨_, loopPopRead post retD entryStack, ?_⟩
      intro i y1 go ag1 run1 only1 ex1 at1 store1 phys1 kern1 walk1 noE1
      obtain ⟨tokMem, stdioOut, onZero, onFullOut, viewOut, pipesOut, keptBytes⟩ :=
        loopReadPost cut setup dst frame80 fileY post
      obtain ⟨nominal, abi, res, df, _, same⟩ := post
      have vals : out.values = nominal.values := by rw [same]
      have outcome : Llama2c.word out.values 0 = 0 ∨ Llama2c.word out.values 0 = 1 := by
        rw [vals]
        cases res with
        | full _ count => exact .inr count
        | sticky _ _ _ count => exact .inl count
        | stopped _ _ _ _ _ count => exact .inl count
      apply next
      exact {
        exhausted := ex1
        state := at1
        agrees := ag1
        running := store1 ▸ run1
        only := only1
        store := store1
        mem := store1 ▸ tokMem
        physical := phys1
        kernel := kern1
        walk := walk1
        noEntry := noE1
        stdio := stdioOut.sameStore store1.symm
        rsp := by rw [vals, abi.2.1]; rfl
        saved := by rw [vals]; exact abi.2.2
        df := by rw [vals]; exact df
        outcome := outcome
        space := by rw [← store1, viewOut, memEq]
        pipes := by rw [← store1, pipesOut, memEq]
        keptByte := fun p lo aDst aFp aErr side => by
          rw [← store1, ← memEq]
          rw [← memEq, ← dstEq, ← sizeEq] at aDst
          rw [← memEq] at aFp aErr
          exact keptBytes p lo aDst aFp aErr side
        short := fun z0 => store1 ▸ onZero z0
        full := fun one => by
          obtain ⟨fileOut, bytes⟩ := onFullOut one
          rw [sizeEq] at fileOut
          refine ⟨fileOut.reframe store1.symm, fun t ht => ?_⟩
          rw [← store1, ← dstEq]
          exact bytes t (by rw [sizeEq]; exact ht) })
  exact indexedToCutWeaken result (by unfold loopRegularBudget; omega)

/-- `LoopReadSeam` with its regular read discharged by `loopRegularRead`;
    only the NULL-destination read remains as an input. -/
theorem loopReadSeamOf {l entry H₀} (cut : CutState l .tokenizer entry H₀) {nullBudget : Nat}
    (null :
    ∀ {f : Build.Field} {dsY : List Decision} {J : HeapState} {y : State image}
      {v w : Regs} {k : KernelData} {fp : Ptr} {pos : Nat},
      (f = .score ∨ f = .piece) →
      0 < (f.size v).toNat → (f.size v).toNat ≤ 27 →
      f.dst v k = 0 →
      (Memory.space y.machine.external).mappingAt? 0 = none →
      f.file v = fp →
      Build.slot v = reg (atPrefix l entry) .rsp - 80 →
      Llama2c.word v 5 = reg (atPrefix l entry) .rsp + 8 + 368 →
      Llama2c.word v 53 = 0x418078 →
      v[22].get 1 = 0 →
      memLoad y.machine.external (reg (atPrefix l entry) .rsp - 80) 64 = f.pc →
      TokFrame l entry H₀ dsY J y.machine 80 →
      HeapAt l dsY J →
      AllocatorReplies.PhysicalFacts l y.machine →
      FileStateAt l J y.machine fp pos →
      Build.ReadArgs f v w k →
      y.machine.external = Build.pushed v (f.store v k) f.pc →
      (Ladder.trace P l.initial dsY).ending = .exhausted →
      atPrefix l dsY = y.machine →
      Agrees instrs.lifting y →
      Running y l.tid (freadTarget f w (Build.pushed v (f.store v k) f.pc)) →
      OnlyTask y.machine l.tid →
      TokCont l entry dsY y.machine nullBudget) :
    LoopReadSeam (loopRegularBudget l) nullBudget l entry H₀ :=
  ⟨fun hf pos sm inF dc fa se v53 v22 rw fr hp ph fi ar st ex eq ag ru on nx =>
      loopRegularRead cut hf pos sm inF dc fa se v53 v22 rw fr hp ph fi ar st ex eq ag ru on nx,
    null⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
