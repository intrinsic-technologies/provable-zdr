import ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine.Line
import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.Timers
import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.Callee
import ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine.Returned

namespace ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.ChatLoop Musl.Stdio Mallocng Parts.Chat Parts.Chat.NativePrompt
open GuideGateway

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

structure Post (l : Launch) (entry : KernelState) (t : Turn) (w : Regs) (m : KernelData) : Prop where
  origin : Prepared l entry t
  persistent : ChatPersistent l entry m
  result : ∃ phase bytes, MemoryAt l entry t m phase ∧
    bytes.length < 512 ∧ CString m (guideDestPtr entry t.site) bytes ∧
    word w 4 = Alloc.sp (chatCaller entry) ∧ w[22] = t.v[22] ∧
    word w 5 = word t.v 5 ∧ word w 12 = word t.v 12 ∧ word w 13 = word t.v 13 ∧ word w 15 = word t.v 15 ∧
    (t.site ≠ .first → word w 14 = word t.v 14) ∧ savedControls w = savedControls t.v ∧
    (t.site = .system → word w 3 = Alloc.sp (chatCaller entry) + 144) ∧
    (t.site = .first → word w 3 = word t.v 3) ∧
    (t.site = .first → memLoad m (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656) ∧
    Loop.pipeSpent l m + stillDue t ≤ turnBudget t

private theorem bv_sub_sub_p (x : BitVec 64) (a b : Nat) :
    x - BitVec.ofNat 64 a - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv_sub_add_p (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    x - BitVec.ofNat 64 a + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  have eq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [eq]; bv_omega


theorem trimPost {l ds t g p x} (source : ReadBackOf l ds t g p x) :
    ∃ (out : Public.Out) (w : Regs) (n : KernelData), Mark l ds t.J t.visits p x ∧
      Running x l.tid (Guide.LineCall.result t.site out.values out.store mainCaller) ∧
      Walk l (5*511+31) (Guide.LineCall.result t.site out.values out.store mainCaller)
        (Guide.Strip.block t.site .next w n mainCaller) ∧ Post l (atPrefix l ds) t w n ∧
      memLoad n (mainBase (atPrefix l ds) + 384) 64 = memLoad out.store (mainBase (atPrefix l ds) + 384) 64 := by
  obtain ⟨out,nextPhase,gate,abiF,hDfF,hRes,sentOut,fbkOut,spOut,fsOut,stdioOut,taskOut,spentOut,mark,run⟩ := source
  have actual : out.store = x.machine.external := (ScratchDepth.Interior.running_relation mark.agrees run).store
  have pOut : ChatPersistent l (atPrefix l ds) out.store := by rw [actual]; exact mark.persistent
  have reserve := markReserve (pos := t.pos) mark (Nat.le_trans gate.origin.visits (Nat.le_of_lt gate.origin.pos))
  rw [←actual] at reserve
  have inv : HeapInv (heapEnv l) out.store t.J := by rw [actual,←mark.machine]; exact mark.paid.selected.1.inv
  obtain ⟨o1,c,u⟩ := g
  obtain ⟨site,tokens,pos,J,visits,sys,v,m,phase⟩ := t
  obtain ⟨origin,gw,g,hDestPtr,hSaved1,hSp1,hDfU,_,memory,hFirstSlotPushed,spentPushed⟩ := gate
  dsimp only at *
  change FgetsGeom (atPrefix l ds) c (guideDestOff site) at g
  have hLow : 32712 ≤ (mainBase (atPrefix l ds) + 968).toNat := pOut.window.low
  have hHi := pOut.window.high
  have hSb := pOut.layout.stackBase
  have hSpEq := chatCaller_sp_eq (atPrefix l ds)
  change _ ≤ (mainBase (atPrefix l ds) + 968).toNat at hLow
  change (mainBase (atPrefix l ds) + 968).toNat + 56 ≤ _ at hHi
  have hSpNat : (Alloc.sp (chatCaller (atPrefix l ds))).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3352 := by
    rw [hSpEq]; exact pOut.window.at_ (by decide : 3352 ≤ 32712)
  have hOffNat (off : Nat) (ho : off ≤ 2384) :
      (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off).toNat =
        (mainBase (atPrefix l ds) + 968).toNat - (3352 - off) := by
    rw [hSpEq, bv_sub_add_p _ 3352 off (by omega)]
    exact pOut.window.at_ (by omega)
  have hSpOut : word out.values 4 = Alloc.sp (chatCaller (atPrefix l ds)) := by
    have h1 : word out.values 4 = c.rsp + 8 := abiF.2.1
    rw [h1, gw.args.rsp, hSp1]; generalize Alloc.sp (chatCaller (atPrefix l ds)) = x; bv_omega
  have hSavedOut : CalleeSavedKept c.args out.values := abiF.2.2
  have hSpOutEq : word out.values 4 = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3352 :=
    hSpOut.trans hSpEq
  have hOut8Eq : word out.values 4 - 8 = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3360 := by
    rw [hSpOutEq]; change _ - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_p]
  have hOut8Nat : (word out.values 4 - 8).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3360 := by
    rw [hOut8Eq]; exact pOut.window.at_ (by decide : 3360 ≤ 32712)
  have hSp48B := g.sp48_bounds pOut
  have hDstB := g.dest_bounds pOut
  have hDstNat : (Fgets.dest c).toNat = (mainBase (atPrefix l ds) + 968).toNat - guideDestOff site := by
    rw [g.hDst]; exact pOut.window.at_ (by have := g.hDstHi; omega)
  have hKeepFrameOut : ∀ off bits, off + bits / 8 ≤ 2384 →
      (off + bits / 8 ≤ guideDestFrameOff site ∨ guideDestFrameOff site + 512 ≤ off) →
      memLoad out.store (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) bits =
        memLoad (Fgets.pushed c) (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) bits := by
    intro off bits hFit hOutDst
    have hONat := hOffNat off (by omega)
    have hDisj : (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off).toNat + bits / 8 ≤ (Fgets.dest c).toNat ∨
        (Fgets.dest c).toNat + 512 ≤ (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off).toNat := by
      cases site <;> simp only [guideDestOff, guideDestFrameOff, ↓reduceIte, reduceCtorEq] at hDstNat hOutDst
      all_goals
        rcases hOutDst with h1 | h2
        · left; omega
        · right; omega
    exact ((reverseKept fbkOut).loadAboveOutsideDest pOut hSp48B.2.1 (by omega) (by omega) hDisj).symm
  have hPtrOut : Guide.LineCall.pointer site out.values out.store = Fgets.dest c := by
    unfold Guide.LineCall.pointer
    cases site with
    | system =>
      simp only [↓reduceIte]
      have hBx : word out.values 3 = word c.args 3 := hSavedOut.1
      rw [hBx, gw.args.bx]; simp only [↓reduceIte]; rw [← gw.args.buffer]
    | first =>
      simp only [reduceCtorEq, ↓reduceIte, hSpOut]
      have h16 := hKeepFrameOut 16 64 (by decide) (.inl (by decide))
      exact h16.trans ((hFirstSlotPushed rfl).trans (by rw [hDestPtr]; rfl))
    | again =>
      simp only [reduceCtorEq, ↓reduceIte, hSpOut]
      have h16 := hKeepFrameOut 16 64 (by decide) (.inl (by decide))
      exact (h16.trans (memory.previous rfl)).trans (by rw [hDestPtr]; rfl)
  have hSlotOut : Musl.Fmt.Region out.store (word out.values 4 - 8) 8 := by
    rw [hOut8Eq]; exact pOut.regionAt (off := 3360) (len := 8) (by decide) (by decide)
  have hLocal16Out : Readable out.store (word out.values 4 + 16) 8 := by
    have hEq16 : word out.values 4 + 16 = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3336 := by
      rw [hSpOutEq]; generalize mainBase (atPrefix l ds) + 968 = x; bv_omega
    rw [hEq16]
    exact pOut.window.readAt (by decide) (by decide)
  have hApartOut : Apart out.store (Fgets.dest c) 512 (word out.values 4 - 8) 8 := by
    have := g.hDstHi
    exact pOut.window.injective.apart hDstB.2.2 (by omega) (.inr (by dsimp only; omega))
  have hFileApartOut : ∀ j < 512, ∀ off ∈ ([8, 16] : List Nat),
      ∀ w ∈ ([(word out.values 4 - 8, 8), (Fgets.dest c + BitVec.ofNat 64 j, 1)] : List Range),
        Apart out.store (stdin + BitVec.ofNat 64 off) 8 w.1 w.2 := by
    intro j hj off hoff w hw
    have hOffVal : off = 8 ∨ off = 16 := by simp at hoff; exact hoff
    have hOffHi : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases hOffVal with rfl | rfl <;> decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact pOut.apartFromStatic hOffHi ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have aEq := toNat_add_ofNat hDstB.2.2 hj
      exact pOut.apartFromStatic hOffHi ⟨by dsimp only; rw [aEq]; omega, by dsimp only; rw [aEq]; omega⟩
  have hBufApartOut : ∀ j < 512, ∀ i,
      (field out.store stdin 8 64).toNat + i < (field out.store stdin 16 64).toNat →
      ∀ w ∈ ([(word out.values 4 - 8, 8), (Fgets.dest c + BitVec.ofNat 64 j, 1)] : List Range),
        Apart out.store (field out.store stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2 := by
    intro j hj i hi w hw
    have hRepOut : FileRep out.store stdin .stdin := stdioOut.staticIn
    have hLB := ChatPersistent.stdinLiveByteBound hRepOut hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact pOut.apartFromStatic hLB ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have aEq := toNat_add_ofNat hDstB.2.2 hj
      exact pOut.apartFromStatic hLB ⟨by dsimp only; rw [aEq]; omega, by dsimp only; rw [aEq]; omega⟩
  obtain ⟨w, n, bytes, stepsTrim, hLen, hStr, _, hSpW, hDfW, hTrim, hInputN⟩ :=
    caller site out.values (by change Basic.Space.FilesApart out.store; rw [actual]; exact mark.phys.kernel.filesApart) hRes (g.dest_ne_zero pOut) hPtrOut hSlotOut hLocal16Out
      hApartOut hFileApartOut hBufApartOut (g.dest_region pOut).read (fun _ => sentOut)
  have hTrimFacts :
      ChatPersistent l (atPrefix l ds) n ∧
      PipeStdioInv l (FileHeap.owns J) [] { l.initial with external := n } ∧
      CallsTaskEntry n l.tid ∧
      Loop.pipeSpent l n = Loop.pipeSpent l out.store ∧
      (∀ off bits, off + bits / 8 ≤ 2384 →
        (off + bits / 8 ≤ guideDestFrameOff site ∨ guideDestFrameOff site + 512 ≤ off) →
        memLoad n (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) bits =
          memLoad out.store (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) bits) ∧
      n.currentSpace? = out.store.currentSpace? ∧
      n.fileSystem = out.store.fileSystem ∧
      word w 5 = word out.values 5 ∧ word w 12 = word out.values 12 ∧
      word w 13 = word out.values 13 ∧ word w 15 = word out.values 15 ∧
      savedControls w = savedControls out.values ∧
      (site = .system → word w 3 = word out.values 3) ∧
      (site = .first → word w 3 = word out.values 3) ∧
      (site ≠ .first → word w 14 = word out.values 14) ∧
      (∀ H', ChatVisitHeap l (atPrefix l ds) out.store H' → ChatVisitHeap l (atPrefix l ds) n H' ∧
        memLoad n (mainBase (atPrefix l ds) + 384) 64 = memLoad out.store (mainBase (atPrefix l ds) + 384) 64) := by
    cases hTrim with
    | failed hKeep hEqN =>
      subst hEqN
      exact ⟨pOut, stdioOut, taskOut, rfl, fun _ _ _ _ => rfl, rfl, rfl,
        congrArg (Value.get 64) hKeep.2.2.1,
        congrArg (Value.get 64) hKeep.2.2.2.1,
        congrArg (Value.get 64) hKeep.2.2.2.2.1,
        congrArg (Value.get 64) hKeep.2.2.2.2.2.2.1,
        hKeep.2.2.2.2.2.2.2,
        fun _ => congrArg (Value.get 64) hKeep.1,
        fun _ => congrArg (Value.get 64) hKeep.1,
        fun _ => congrArg (Value.get 64) hKeep.2.2.2.2.2.1,
        fun _ visit => ⟨visit, rfl⟩⟩
    | line hRegsT kTrim =>
      have hBAddr := toNat_add_ofNat hDstB.2.2 hLen
      have hTrimHi : ∀ r ∈ ([(word out.values 4 - 8, 8), (Fgets.dest c + BitVec.ofNat 64 bytes.length, 1)] : List Range),
          0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · exact ⟨by dsimp only; rw [hBAddr]; omega, by dsimp only; rw [hBAddr]; omega⟩
      have hTrimLocal : ∀ r ∈ ([(word out.values 4 - 8, 8), (Fgets.dest c + BitVec.ofNat 64 bytes.length, 1)] : List Range),
          ChatLocalWrite (atPrefix l ds) r := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact (pOut.belowChatSp_facts (w := (word out.values 4 - 8, 8)) (k := 3360)
            (by decide) (by decide) (by dsimp only; decide) hOut8Eq).1
        · exact g.destSub_localWrite pOut (by omega)
      have hUsrSentN : memLoad n (Alloc.sp (chatCaller (atPrefix l ds)) + 1167) 8 = 0 := by
        by_cases hHit : Fgets.dest c + BitVec.ofNat 64 bytes.length = Alloc.sp (chatCaller (atPrefix l ds)) + 1167
        · rw [← hHit]
          have hNul := hStr.2.2 bytes.length (by simp)
          have hEnd : (bytes ++ [0])[bytes.length]'(by simp) = 0 := by simp
          rw [hEnd] at hNul; exact hNul
        · have hEqU : memLoad n (Alloc.sp (chatCaller (atPrefix l ds)) + 1167) 8 =
              memLoad out.store (Alloc.sp (chatCaller (atPrefix l ds)) + 1167) 8 := by
            apply kTrim.load
              (by change _ + 1 ≤ _; rw [show (Alloc.sp (chatCaller (atPrefix l ds)) + 1167).toNat = (mainBase (atPrefix l ds) + 968).toNat - 2185 from hOffNat 1167 (by decide)]; omega)
            intro r hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact pOut.window.injective.apart
                (by rw [show (Alloc.sp (chatCaller (atPrefix l ds)) + 1167).toNat = (mainBase (atPrefix l ds) + 968).toNat - 2185 from hOffNat 1167 (by decide)]; omega)
                (by dsimp only; omega)
                (.inr (by dsimp only; rw [show (Alloc.sp (chatCaller (atPrefix l ds)) + 1167).toNat = (mainBase (atPrefix l ds) + 968).toNat - 2185 from hOffNat 1167 (by decide)]; omega))
            · have hNeNat : (Fgets.dest c + BitVec.ofNat 64 bytes.length).toNat ≠
                  (Alloc.sp (chatCaller (atPrefix l ds)) + 1167).toNat := fun he => hHit (BitVec.eq_of_toNat_eq he)
              exact pOut.window.injective.apart
                (by rw [show (Alloc.sp (chatCaller (atPrefix l ds)) + 1167).toNat = (mainBase (atPrefix l ds) + 968).toNat - 2185 from hOffNat 1167 (by decide)]; omega)
                (by dsimp only; rw [hBAddr]; omega)
                (by unfold NumDisjoint; dsimp only; omega)
          exact hEqU.trans pOut.userSentinel
      have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
      have hLoadInT {off bits : Nat} (hb : 0 < bits / 8) (hf : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
          field n stdin off bits = field out.store stdin off bits := by
        have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
        apply kTrim.load (by rw [addr]; have : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := (by decide); omega)
        intro r hr
        exact pOut.apartFromStatic (by rw [addr]; omega) (hTrimHi r hr)
      obtain ⟨_, eqT⟩ := kTrim.eq
      have hEofN : (field n stdin 0 32 &&& (16 : BitVec 32)) ≠ 0 →
          Spec.Llama2c.pipeBytes { l.initial with external := n } l.ports.source = [] ∧
          field n stdin 8 64 = field n stdin 16 64 := by
        rw [hLoadInT (by decide) (by decide), hLoadInT (by decide) (by decide), hLoadInT (by decide) (by decide)]
        simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, eqT] using pOut.stdinEof
      have pN : ChatPersistent l (atPrefix l ds) n := pOut.afterLocalWritesWith kTrim hTrimLocal hEofN hUsrSentN
      have hRepOut : FileRep out.store stdin .stdin := stdioOut.staticIn
      have hKsN : { ({ l.initial with external := out.store }) with external := n } =
          { l.initial with external := n } := rfl
      have stdioN : PipeStdioInv l (FileHeap.owns J) [] { l.initial with external := n } :=
        hKsN ▸ Prompt.stackWindow (s := { l.initial with external := out.store }) stdioOut kTrim (pOut.stackApart hTrimHi)
          (fun i hi r hr => pOut.apartFromStatic (ChatPersistent.stdinLiveByteBound hRepOut hi) (hTrimHi r hr))
      have hKeepT : ∀ off bits, off + bits / 8 ≤ 2384 →
          (off + bits / 8 ≤ guideDestFrameOff site ∨ guideDestFrameOff site + 512 ≤ off) →
          memLoad n (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) bits =
            memLoad out.store (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) bits := by
        intro off bits hFit hOutDst
        have hONat := hOffNat off (by omega)
        apply kTrim.load (by omega)
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact pOut.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
        · have hDisj : NumDisjoint (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off, bits / 8)
              (Fgets.dest c + BitVec.ofNat 64 bytes.length, 1) := by
            cases site <;> simp only [guideDestOff, guideDestFrameOff, ↓reduceIte, reduceCtorEq] at hDstNat hOutDst
            all_goals
              rcases hOutDst with h1 | h2
              · left; dsimp only; rw [hBAddr]; omega
              · right; dsimp only; rw [hBAddr]; omega
          exact pOut.window.injective.apart (by omega) (by dsimp only; rw [hBAddr]; omega) hDisj
      exact ⟨pN, stdioN, taskEntry_of_kept kTrim taskOut,
        pipeSpent_eq_of_highWrites pOut.window.injective kTrim hTrimHi,
        hKeepT, by rw [eqT]; rfl, by rw [eqT],
        hRegsT.bp, hRegsT.r12, hRegsT.r13, hRegsT.r15, hRegsT.controls,
        fun h => by simpa [h] using hRegsT.bx,
        fun h => by simpa [h] using hRegsT.bx,
        fun h => by simpa [h] using hRegsT.r14,
        fun _ visit => visit.afterKept pOut kTrim hTrimLocal⟩
  obtain ⟨pN, stdioN, taskN, spentN, hKeepT, spN, fsN,
    hW5, hW12, hW13, hW15, hWCtrl, hW3Sys, hW3First, hW14, visitT⟩ := hTrimFacts

  have old := memory.visit
  obtain ⟨hMain,_,_,_,_⟩ := pOut.frameNat
  have behind : guideDestOff site ≤ 3208 := by cases site <;> decide
  have visit := visitReturned pOut old inv spOut fsOut (reverseKept fbkOut) hSp48B.2.1
    (by omega) (by omega) (by omega) (hKeepFrameOut 8 64 (by decide) (.inl (by cases site <;> decide)))
  obtain ⟨vN,eN⟩ := visitT J visit
  have frameN : FrameKept (atPrefix l ds) site (Fgets.pushed c) n :=
    fun a b fit away _ => (hKeepT a b fit away).trans (hKeepFrameOut a b fit away)
  have hDfAll : w[22] = v[22] := hDfW.trans (hDfF.trans hDfU)
  have hRegs1 : word out.values 5 = word v 5 ∧ word out.values 12 = word v 12 ∧
      word out.values 13 = word v 13 ∧ word out.values 14 = word v 14 ∧
      word out.values 15 = word v 15 ∧ savedControls out.values = savedControls v :=
    ⟨hSavedOut.2.1.trans ((congrArg (Value.get 64) gw.args.bp).trans hSaved1.2.1),
     hSavedOut.2.2.1.trans ((congrArg (Value.get 64) gw.args.r12).trans hSaved1.2.2.1),
     hSavedOut.2.2.2.1.trans ((congrArg (Value.get 64) gw.args.r13).trans hSaved1.2.2.2.1),
     hSavedOut.2.2.2.2.1.trans ((congrArg (Value.get 64) gw.args.r14).trans hSaved1.2.2.2.2.1),
     hSavedOut.2.2.2.2.2.1.trans ((congrArg (Value.get 64) gw.args.r15).trans hSaved1.2.2.2.2.2.1),
     hSavedOut.2.2.2.2.2.2.trans (gw.args.controls.trans hSaved1.2.2.2.2.2.2)⟩

  refine ⟨out,w,n,mark,run,stepsTrim,⟨origin,pN,?_⟩,eN⟩
  refine ⟨nextPhase,bytes,⟨slotsOfFrame memory.toSlots origin.sysFit (spN.trans spOut) frameN,
    stdioN,hInputN,taskN,vN,reserve.transport (pOut.sameProcess pN) eN⟩,hLen,hDestPtr ▸ hStr,
    hSpW.trans hSpOut,hDfAll,hW5.trans hRegs1.1,hW12.trans hRegs1.2.1,hW13.trans hRegs1.2.2.1,
    hW15.trans hRegs1.2.2.2.2.1,fun h => (hW14 h).trans hRegs1.2.2.2.1,
    hWCtrl.trans hRegs1.2.2.2.2.2,?_,?_,?_,?_⟩
  · intro h
    change site = .system at h
    rw [(hW3Sys h).trans hSavedOut.1,gw.args.bx,h]
    simp [Guide.dest,hSp1]
  · intro h
    change site = .first at h
    rw [(hW3First h).trans hSavedOut.1,gw.args.bx,h]
    exact hSaved1.1
  · intro h
    exact (hKeepT 16 64 (by decide) (.inl (by cases site <;> decide))).trans
      ((hKeepFrameOut 16 64 (by decide) (.inl (by cases site <;> decide))).trans (hFirstSlotPushed h))
  · rw [spentN,spentOut]
    exact Nat.le_trans (Nat.add_le_add_right spentPushed _) origin.spent

end ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUserProofs LinuxUserProofs.VM
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt GuideGateway TrimLine

/-- Preserve the caller slots through strlen and LF removal or the NULL branch. -/
theorem trimLine {l ds}
    (pure : PureTransport l ds) :
    Trim l ds := by
  intro t g p x source
  obtain ⟨out,w,m,mark,run,⟨n,_,steps,path⟩,post,sorted⟩ := trimPost source
  cases n with
  | zero =>
    have labels := congrArg Thread.label (ReturnBlock.unique (.zero _) steps)
    change t.site.readBack = Guide.Strip.label t.site .next at labels
    have distinct (s : Guide.Site) : s.readBack ≠ Guide.Strip.label s .next := by cases s <;> decide
    exact False.elim (distinct t.site labels)
  | succ n =>
    apply mapChunk (pure mark.cursor run steps path)
    rintro q y ⟨cur,active,times⟩
    change TimersExpired m y.machine.external at times
    obtain ⟨origin,persist,phase,bs,memory,fit,str,sp,df,bp,r12,r13,r15,r14,controls,bxSys,bxFirst,slot,spent⟩ := post
    have kept := timerStore times
    have text : CString y.machine.external (guideDestPtr (atPrefix l ds) t.site) bs :=
      ⟨str.1,⟨str.2.1.1,Accessible.of_space' (congrArg (·.getD {}) kept.2.1) str.2.1.2⟩,
        fun i hi => (kept.1 _ _).trans (str.2.2 i hi)⟩
    have last := memoryTimers times persist memory
    refine ⟨w,y.machine.external,phase,bs,origin,last,fit,text,sp,df,bp,r12,r13,r15,r14,controls,
      bxSys,bxFirst,fun h => (kept.1 _ _).trans (slot h),?_,?_,active⟩
    · rw [Guide.spentAfterTimers l times]; exact spent
    · apply cur.mark (persist.afterTimers times) last.visit.mainHeap.inv
      have actual : out.store = x.machine.external := (ScratchDepth.Interior.running_relation mark.agrees run).store
      rw [kept.1,sorted,actual]; exact mark.sorted

end ProvableZdr.Llama2c.Parts.ChatLoop
