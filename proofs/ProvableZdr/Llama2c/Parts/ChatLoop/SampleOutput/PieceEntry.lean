import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Stack

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior
open Musl.Stdio Llama2c.Calls Llama2c.ChatLoop.Output

open Musl.Fmt
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

theorem callBounds {l entry store w} (s : Compute.Greedy.Site) (p : ChatPersistent l entry store)
    (sp : word w 4 = Alloc.sp (chatCaller entry)) :
    StackWrites entry (Output.callWrites s (word w 4)) := by
  have h64 := sp_add_toNat_ps p 64 (by decide)
  have h8 := sp_sub_toNat_ps p 8 (by decide)
  change (Alloc.sp (chatCaller entry) + 64#64).toNat = (mainBase entry + 968).toNat - 3288 at h64
  change (Alloc.sp (chatCaller entry) - 8#64).toNat = (mainBase entry + 968).toNat - 3360 at h8
  obtain ⟨_,start,low,_,_⟩ := p.frameNat
  rw [sp]
  intro r hr
  cases s <;> simp [Output.callWrites,Output.spillWrites] at hr
  · subst r
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩,.inl (by dsimp only; omega)⟩
  · rcases hr with rfl | rfl
    · exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩,.inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
    · exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩,.inl (by dsimp only; omega)⟩

theorem pieceEntry {l entry H} {s : Compute.Greedy.Site} {out w : Regs} {store0 store : KernelData} {sc : ScanCall} {call : Call} {phase}
    (hTokObj : word (chatCaller entry).args 6 = mainBase entry + 368)
    (hSid : (s.index out).toNat < 32000)
    (p0 : ChatPersistent l entry store0)
    (pS : ChatPersistent l entry store)
    (pC : ChatPersistent l entry call.mem)
    (stdioC : PipeStdioInv l (FileHeap.owns H) [] {l.initial with external := call.mem})
    (inputC : ChatInputAt l {l.initial with external := call.mem} phase)
    (taskC : CallsTaskEntry call.mem l.tid)
    (hW4 : word w 4 = Alloc.sp (chatCaller entry))
    (hWFs : word w 53 = 0x418078)
    (hWDf : w[22].get 1 = 0)
    (hPieceEq : sc.piece.bytes = Output.selectedBytes s out)
    (hPtrEq : Decode.Filter.pointer s w = Decode.Scan.outputPtr sc.piece (word (chatCaller entry).args 6)
      (if (Decode.Lookup.previous s out == 1) && ((Calls.Tokenizer.piece (s.index out).toNat).headD 0).toBitVec == 32
       then Decode.source s out store0 (memLoad store0 (word (chatCaller entry).args 6) 64) + 1
       else Decode.source s out store0 (memLoad store0 (word (chatCaller entry).args 6) 64)))

    (hText : CString store (Decode.Filter.pointer s w) (Decode.Scan.outputBytes sc.piece))
    (args : Output.CallArgs s .print w store call)
    (hBudget : Loop.pipeSpent l call.mem + (Decode.Scan.outputBytes sc.piece).length ≤ Spec.Llama2c.outMax) :
    PrintEntry l entry H call (.piece (Decode.Filter.pointer s w) (Decode.Scan.outputBytes sc.piece)) phase := by
  have hLow := pS.window.low; have hHi := pS.window.high; have hSb := pS.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact pS.window.at_ (by decide : 3352 ≤ 32712)
  have hSp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [hSpEq]; exact bv_sub_sub_ps _ 3352 8
  have hSp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hSp8Eq]; exact pS.window.at_ (by decide : 3360 ≤ 32712)
  have hCRsp : call.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [args.rsp, hW4, hSpEq]; exact bv_sub_sub_ps _ 3352 8
  obtain ⟨hFmtArg, hPieceArg, hAl0⟩ := args.format rfl
  have hCFs : word call.args 53 = 0x418078 := (congrArg Prod.fst args.saved.2.2.2.2.2.2).trans hWFs
  have hCDf : (call.args[22]'(by decide)).get 1 = 0 := by rw [args.df]; exact hWDf

  have hCallFr := args.frame
  have hCW := callBounds s pS hW4
  have hCallHigh : ∀ r ∈ Output.callWrites s (word w 4), 0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit := by
    intro r hr
    have b := (hCW r hr).1
    exact ⟨by omega,by omega⟩
  let ptr := Decode.Filter.pointer s w
  let bs := Decode.Scan.outputBytes sc.piece
  have hPieceFacts : ptr ≠ 0 ∧ bs.length ≤ 32 ∧
      PieceSrcAway entry (Alloc.sp (chatCaller entry) - 8) ptr (bs.length + 1) ∧
      (∀ r ∈ Output.callWrites s (word w 4), Apart store ptr (bs.length + 1) r.1 r.2) := by
    have hTokEq : word (chatCaller entry).args 6 = (mainBase entry + 968) - BitVec.ofNat 64 600 := by
      rw [hTokObj]; generalize mainBase entry = mb; bv_omega
    have hTokNat : (word (chatCaller entry).args 6).toNat = (mainBase entry + 968).toNat - 600 := by
      rw [hTokEq]; exact pS.window.at_ (by decide : 600 ≤ 32712)
    have hTokRd544 : Readable store (word (chatCaller entry).args 6) 544 := by
      rw [hTokEq]; exact pS.window.readAt (k := 600) (n := 544) (by decide) (by decide)
    cases hRes : sc.piece.result.2 with
    | some x =>
      have hPtrX : ptr = Decode.byteAddress (word (chatCaller entry).args 6) x := by
        dsimp only [ptr]; rw [hPtrEq]; simp [Decode.Scan.outputPtr, hRes]
      have hBsX : bs = Decode.single x := by dsimp only [bs]; simp [Decode.Scan.outputBytes, hRes]
      have hx := x.toNat_lt
      have hBOff : Decode.byteAddress (word (chatCaller entry).args 6) x =
          word (chatCaller entry).args 6 + BitVec.ofNat 64 (2 * x.toNat + 32) := by
        unfold Decode.byteAddress; rw [BitVec.ofNat_add]; exact BitVec.add_assoc ..
      have hBAddr : ptr.toNat = (word (chatCaller entry).args 6).toNat + (2 * x.toNat + 32) := by
        rw [hPtrX, hBOff]; exact toNat_add_ofNat hTokRd544.1 (by omega)
      have hSz : bs.length ≤ 1 := by rw [hBsX]; unfold Decode.single; split <;> simp
      have hTop := pS.top
      refine ⟨fun hZ => by rw [hZ] at hBAddr; simp at hBAddr, by omega,
        PieceSrcAway.of_above pS (by omega) (by omega) (by omega), fun r hr => ?_⟩
      have b2 := (hCW r hr).1.2
      exact pS.window.injective.apart hText.2.1.1 (hCallHigh r hr).2 (.inr (by dsimp only; omega))
    | none =>
      have hBsLen : bs.length ≤ 32 := by
        have h1 : bs.length ≤ sc.piece.bytes.length := Decode.Scan.outputLength sc.piece
        have hTrim : ∀ xs : List UInt8, (Decode.strip xs).length ≤ xs.length := by
          intro xs; cases xs with | nil => decide | cons b tl => by_cases h : b = 32 <;> simp [Decode.strip, h]
        have h2 : (Calls.Tokenizer.piece (s.index out).toNat).length ≤ 32 :=
          Nat.le_trans (Calls.Tokenizer.pieceSize (s.index out).toNat hSid).2.1 (by decide : Spec.Llama2c.maxPiece ≤ 32)
        rw [hPieceEq] at h1
        unfold Output.selectedBytes at h1
        dsimp only at h1
        split at h1
        · exact Nat.le_trans h1 (Nat.le_trans (hTrim _) h2)
        · exact Nat.le_trans h1 h2
      obtain ⟨H0', hs0'⟩ := p0.heapState
      obtain ⟨t, sorted, hVoc0, _, _, _, hRec0, _, _, _⟩ := hs0'.tokenizer
      have hBase0 : memLoad store0 (word (chatCaller entry).args 6) 64 = t.vocab := by rw [hTokObj]; exact hVoc0
      have hEntry0 := hRec0.entries (s.index out).toNat hSid
      have hOwn0 : (t.ptr store0 (s.index out).toNat, (Calls.Tokenizer.piece (s.index out).toNat).length + 1) ∈ H0'.allocs := hEntry0.owned
      have hSrc0Eq : Decode.source s out store0 (memLoad store0 (word (chatCaller entry).args 6) 64) =
          t.ptr store0 (s.index out).toNat := by rw [hBase0]; rfl
      have hPtr0 : ptr =
          (if (Decode.Lookup.previous s out == 1) && ((Calls.Tokenizer.piece (s.index out).toNat).headD 0).toBitVec == 32
           then t.ptr store0 (s.index out).toNat + 1
           else t.ptr store0 (s.index out).toNat) := by
        dsimp only [ptr]; rw [hPtrEq, hSrc0Eq]; simp [Decode.Scan.outputPtr, hRes]
      have hInAlloc : Within (ptr, bs.length + 1) (t.ptr store0 (s.index out).toNat, (Calls.Tokenizer.piece (s.index out).toNat).length + 1) := by
        have hBsEq0 : bs = Output.selectedBytes s out := by dsimp only [bs]; simp [Decode.Scan.outputBytes, hRes, hPieceEq]
        rw [hPtr0, hBsEq0]
        unfold Output.selectedBytes
        cases hBos : (Decode.Lookup.previous s out == 1) with
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | true =>
          cases hPc : Calls.Tokenizer.piece (s.index out).toNat with
          | nil =>
            simp only [Bool.true_and, List.headD_nil, Decode.strip]
            have : ((0 : UInt8).toBitVec == (32 : BitVec 8)) = false := by decide
            rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          | cons hd tl =>
            by_cases h32 : hd = 32
            · subst h32
              have hEq32 : ((32 : UInt8).toBitVec == (32 : BitVec 8)) = true := by decide
              simp only [Bool.true_and, List.headD_cons, hEq32, ↓reduceIte, Decode.strip]
              have hStr0 := hEntry0.string; rw [hPc] at hStr0
              have hP1 : (t.ptr store0 (s.index out).toNat + 1).toNat = (t.ptr store0 (s.index out).toNat).toNat + 1 :=
                toNat_add_ofNat hStr0.2.1.1 (by simp : 1 < (32 :: tl).length + 1)
              unfold Within; dsimp only; rw [hP1]; simp; omega
            · have hNe32 : (hd.toBitVec == (32 : BitVec 8)) = false :=
                beq_eq_false_iff_ne.mpr (fun h => h32 (UInt8.toBitVec_inj.mp h))
              have hStrip : Decode.strip (hd :: tl) = hd :: tl := by
                unfold Decode.strip; split
                · rename_i xs hEq; cases hEq; exact (h32 rfl).elim
                · rfl
              simp only [Bool.true_and, List.headD_cons, hNe32, Bool.false_eq_true, ↓reduceIte, hStrip]
              exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      obtain ⟨reg, hreg, _, hLoR, hHiR⟩ := hs0'.inv.1.allocsGroup _ hOwn0
      have hAbove0 := hs0'.inv.1.regionsAboveZero reg hreg
      have hSubReg : Within (ptr, bs.length + 1) reg.range := ⟨Nat.le_trans hLoR hInAlloc.1, Nat.le_trans hInAlloc.2 hHiR⟩
      have hPtrNe0 : ptr ≠ 0 := by
        intro hZ
        have h1 : reg.base.toNat ≤ ptr.toNat := hSubReg.1
        rw [hZ] at h1
        have : BackingStore.pageSize = 4096 := rfl
        have : (0 : BitVec 64).toNat = 0 := rfl
        omega
      have hAway : PieceSrcAway entry (Alloc.sp (chatCaller entry) - 8) ptr (bs.length + 1) :=
        PieceSrcAway.of_alloc p0 hs0'.inv hOwn0 hInAlloc (by rw [hSp8Nat]; omega)
      refine ⟨hPtrNe0, hBsLen, hAway, fun r hr => ?_⟩
      obtain ⟨fx, hfx, fxLo, fxHi⟩ := p0.layout.stackForeign
      rw [p0.window.base] at fxLo fxHi
      have b1 := (hCW r hr).1.1; have b2 := (hCW r hr).1.2
      have hInFx : Within r fx := ⟨by omega, by omega⟩
      have hDisj := NumDisjoint.within hSubReg hInFx (hs0'.inv.1.regionsForeign reg hreg fx hfx)
      exact pS.window.injective.apart hText.2.1.1 (hCallHigh r hr).2 hDisj
  obtain ⟨hPtrNe0, hBsLe32, hPtrAway, hPtrApart⟩ := hPieceFacts
  have hTextCall : CString call.mem ptr bs := Trinkle.unchangedString hText hCallFr hPtrApart
  have hPrintEntry : Print.Entry call := by
    have hReg : Musl.Fmt.Region call.mem (Alloc.sp (chatCaller entry) - 232) 232 := by
      have hEq : Alloc.sp (chatCaller entry) - 232 = (mainBase entry + 968) - BitVec.ofNat 64 3584 := by
        rw [hSpEq]; change _ - BitVec.ofNat 64 232 = _; exact bv_sub_sub_ps _ 3352 232
      rw [hEq]; exact ⟨pC.window.readAt (k := 3584) (n := 232) (by decide) (by decide),
        pC.window.writeAt (k := 3584) (n := 232) (by decide) (by decide),
        fun x y _ _ => pC.window.injective x y trivial trivial⟩
    exact Guide.printFrame hReg (args.rsp.trans (by rw [hW4])) hAl0 args.canReturn

  exact ⟨hPrintEntry,hFmtArg,fun a b eq => by cases eq; exact ⟨hPieceArg,hPtrNe0,hTextCall,hPtrAway,hBsLe32⟩,
    hCFs,hCDf,hCRsp,pC,stdioC,inputC,taskC,hBudget⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
