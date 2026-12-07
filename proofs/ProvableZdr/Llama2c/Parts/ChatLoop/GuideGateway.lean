import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.Timers
import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.Callee

import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.ReadPath
import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.Print
import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.Slots

namespace ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Llama2c.ChatLoop Musl.Stdio Mallocng Parts.Chat Parts.Chat.NativePrompt

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

private theorem bv_sub_sub_p (x : BitVec 64) (a b : Nat) :
    x - BitVec.ofNat 64 a - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv_sub_add_p (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    x - BitVec.ofNat 64 a + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  have eq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [eq]; bv_omega

private theorem mainBase_usrSent_eqG (entry : KernelState) :
    Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
  rw [chatCaller_sp_eq]; generalize mainBase entry = x; bv_omega

private theorem load_from_above_p {m k : KernelData} {lo : Nat}
    (hAbove : ∀ x : Ptr, lo ≤ x.toNat → x.toNat < Memory.userLimit → memByte k x = memByte m x)
    {a : Ptr} {bits : Nat} (hFit : a.toNat + bits / 8 ≤ Memory.userLimit) (hLo : lo ≤ a.toNat) :
    memLoad k a bits = memLoad m a bits := by
  apply memLoad_congr; intro i hi
  have addr := toNat_add_ofNat hFit hi
  exact hAbove _ (by rw [addr]; omega) (by rw [addr]; omega)

private theorem guideDestPtr_eq (entry : KernelState) (site : Guide.Site) :
    guideDestPtr entry site = (mainBase entry + 968) - BitVec.ofNat 64 (guideDestOff site) := by
  cases site <;> simp only [guideDestPtr, guideDestOff, ↓reduceIte, reduceCtorEq] <;>
    rw [chatCaller_sp_eq]
  · exact bv_sub_add_p _ 3352 144 (by decide)
  · exact bv_sub_add_p _ 3352 656 (by decide)
  · exact bv_sub_add_p _ 3352 656 (by decide)
theorem setup {l entry t} {o : Public.Out}
    (origin : Prepared l entry t) (p : ChatPersistent l entry t.m)
    (files : Basic.Space.FilesApart o.store) (pO : ChatPersistent l entry o.store)
    (stdioO : PipeStdioInv l (FileHeap.owns t.J) [] {l.initial with external := o.store})
    (inputO : ChatInputAt l {l.initial with external := o.store} t.phase)
    (taskO : CallsTaskEntry o.store l.tid)
    (hSaved1 : CalleeSavedKept t.v o.values)
    (hSp1 : word o.values 4 = Alloc.sp (chatCaller entry))
    (hDfO : o.values[22] = t.v[22])
    (spentO : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l t.m + t.site.bytes.length)
    (sbk1 : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) t.m o.store)
    (sp1 : o.store.currentSpace? = t.m.currentSpace?) (fs1 : o.store.fileSystem = t.m.fileSystem) :
    ∃ c u, GatewayFacts l entry t ⟨o,c,u⟩ ∧ ChatPersistent l entry (Fgets.pushed c) ∧
      memLoad (Fgets.pushed c) (mainBase entry + 384) 64 = memLoad t.m (mainBase entry + 384) 64 ∧
      ∃ n, n ≤ 25 ∧ Checked l n (Guide.after t.site o.values o.store mainCaller)
        (Fgets.block 17 Img.Fn.fgets.b17 u (Fgets.pushed c) (Guide.readFrames t.site mainCaller)) := by
  cases t with
  | mk site tokens pos J visits sys v m phase =>
    have hSpEq := chatCaller_sp_eq entry
    have hLow := p.window.low
    have hHi := p.window.high
    have hSb := p.layout.stackBase
    have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
      rw [hSpEq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
    have hOffNat (off : Nat) (ho : off ≤ 2384) :
        (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off).toNat =
          (mainBase entry + 968).toNat - (3352 - off) := by
      rw [hSpEq, bv_sub_add_p _ 3352 off (by omega)]
      exact p.window.at_ (by omega)
    have hLayout := pO.readLoopLayout (site := site) stdioO hSp1
    have hSp1Eq : word o.values 4 = (mainBase entry + 968) - BitVec.ofNat 64 3352 :=
      hSp1.trans (chatCaller_sp_eq entry)
    have hSlotOEq : word o.values 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
      rw [hSp1Eq]; exact bv_sub_sub_p _ 3352 8
    have hUserOEq : word o.values 4 + 16 = (mainBase entry + 968) - BitVec.ofNat 64 3336 := by
      rw [hSp1Eq]; exact bv_sub_add_p _ 3352 16 (by decide)
    have hPhysical : ∀ c, Guide.ReadArgs site o.values o.store c →
        AllInjective c.mem ∧ StackWords.Room 10 c ∧
        (∀ i : Fgets.Slot, Apart c.mem (StackWords.slot c i) 8 stdin fileBytes) ∧
        (∀ i, (field c.mem stdin 8 64).toNat + i < (field c.mem stdin 16 64).toNat →
          ∀ w ∈ StackWords.ranges c (Fgets.spills c),
            Apart c.mem (field c.mem stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) := by
      intro c args
      have view : Memory.space c.mem = Memory.space o.store :=
        args.mem ▸ (Guide.readFrame site o.values o.store).space
      have winC := pO.window.of_space view
      have hLowC := winC.low; have hHiC := winC.high
      have cRspEq : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 :=
        args.rsp.trans hSlotOEq
      have slotCEq (i : Fin 11) : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
        unfold StackWords.slot; rw [cRspEq]; exact bv_sub_sub_p _ 3360 (8 * i.val)
      have slotCNat (i : Fin 11) : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
        rw [slotCEq i]; exact winC.at_ (by have := i.isLt; omega)
      have roomC : StackWords.Room 10 c := by
        refine ⟨fun i => by rw [slotCEq i]; exact winC.readAt (by have := i.isLt; omega) (by omega),
          fun i _ => by rw [slotCEq i]; exact winC.writeAt (by have := i.isLt; omega) (by omega), ?_⟩
        intro i j hij
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hi := i.isLt; have hj := j.isLt
        have sI := slotCNat i; have sJ := slotCNat j
        exact winC.injective.apart (by omega) (by omega) (by
          by_cases hlt : i.val < j.val
          · right; dsimp only; omega
          · left; dsimp only; omega)
      have hStLim : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
      have apartSt : ∀ i : Fgets.Slot, Apart c.mem (StackWords.slot c i) 8 stdin Musl.Stdio.fileBytes := by
        intro i; have hi := i.isLt; have sI := slotCNat i
        exact winC.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
      have inC : FileRep c.mem stdin .stdin :=
        (args.mem ▸ Prompt.stackWindow stdioO (Guide.readFrame site o.values o.store)
          hLayout.separate hLayout.buffer).staticIn
      refine ⟨winC.injective, roomC, apartSt, ?_⟩
      intro i hi w hw
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
      have hq := q.1.isLt; have sQ := slotCNat q.1
      have hB := ChatPersistent.stdinLiveByteBound inC hi
      exact winC.injective.apart (Nat.le_trans hB (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
    obtain ⟨c, u, gw, checked⟩ := enterChecked site { l.initial with external := o.store } o.values mainCaller
      stdioO inputO hLayout.slot hLayout.userSlot hLayout.separate hLayout.buffer files rfl hPhysical
    have hDfU : u[22] = v[22] :=
      (ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen ForwardSite.lookup
        (by cases site <;> rfl) gw.path).trans hDfO
    have kRead : KeptBytes o.store (Fgets.pushed c)
        (Guide.readWrites site o.values ++ StackWords.ranges c (Fgets.spills c)) :=
      (gw.args.mem ▸ Guide.readFrame site o.values o.store).trans (Fgets.pushed_frame c)
    have hLowO := pO.window.low; have hHiO := pO.window.high
    have cRspEq : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 :=
      gw.args.rsp.trans hSlotOEq
    have tokNat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 := by
      have eq : Alloc.sp (chatCaller entry) + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3344 := by
        rw [chatCaller_sp_eq]; exact bv_sub_add_p _ 3352 8 (by decide)
      rw [eq]; exact pO.window.at_ (by decide : 3344 ≤ 32712)
    have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
      rw [mainBase_usrSent_eqG]; exact pO.window.at_ (by decide : 2185 ≤ 32712)
    have slotONat : (word o.values 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
      rw [hSlotOEq]; exact pO.window.at_ (by decide : 3360 ≤ 32712)
    have userONat : (word o.values 4 + 16).toNat = (mainBase entry + 968).toNat - 3336 := by
      rw [hUserOEq]; exact pO.window.at_ (by decide : 3336 ≤ 32712)
    have rwFacts : ∀ w ∈ Guide.readWrites site o.values ++ StackWords.ranges c (Fgets.spills c),
        ChatLocalWrite entry w ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
        NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
        0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit := by
      have hStLim : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · unfold Guide.readWrites at h1
        have forSlot : ChatLocalWrite entry (word o.values 4 - 8, 8) ∧
            NumDisjoint (stdin, Musl.Stdio.fileBytes) (word o.values 4 - 8, 8) ∧
            NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) (word o.values 4 - 8, 8) ∧
            0x419000 ≤ (word o.values 4 - 8).toNat ∧ (word o.values 4 - 8).toNat + 8 ≤ Memory.userLimit :=
          ⟨.inl ⟨3360, 3352, by decide, by decide, by dsimp only; omega, by dsimp only; omega,
            .inl (by dsimp only; omega)⟩,
           .inl (by dsimp only; omega), .inr (by dsimp only; omega), by omega, by omega⟩
        cases site with
        | system | again =>
          simp only [show (Guide.Site.system = Guide.Site.first) = False by decide,
            show (Guide.Site.again = Guide.Site.first) = False by decide,
            ↓reduceIte, List.nil_append, List.mem_singleton] at h1
          subst h1; exact forSlot
        | first =>
          simp only [↓reduceIte, List.mem_append, List.mem_singleton] at h1
          rcases h1 with rfl | rfl
          · exact ⟨.inl ⟨3336, 3328, by decide, by decide, by dsimp only; omega, by dsimp only; omega,
              .inr (by dsimp only; omega)⟩,
             .inl (by dsimp only; omega), .inr (by dsimp only; omega), by dsimp only; omega, by dsimp only; omega⟩
          · exact forSlot
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h2
        have hq := q.1.isLt
        have sNat : (StackWords.slot c q.1).toNat = (mainBase entry + 968).toNat - (3360 + 8 * q.1.val) := by
          unfold StackWords.slot; rw [cRspEq, bv_sub_sub_p]; exact pO.window.at_ (by omega)
        exact ⟨.inl ⟨3360 + 8 * q.1.val, 3352 + 8 * q.1.val, by omega, by omega,
          by dsimp only; omega, by dsimp only; omega, .inl (by dsimp only; omega)⟩,
          .inl (by dsimp only; omega), .inr (by dsimp only; omega), by dsimp only; omega, by dsimp only; omega⟩
    have pPushed : ChatPersistent l entry (Fgets.pushed c) :=
      pO.afterLocalWrites kRead (fun w hw => (rwFacts w hw).1)
        (fun w hw => (rwFacts w hw).2.1) (fun w hw => (rwFacts w hw).2.2.1)
    have spillHi : ∀ w ∈ StackWords.ranges c (Fgets.spills c),
        0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit :=
      fun w hw => (rwFacts w (List.mem_append_right _ hw)).2.2.2
    have pC : ChatPersistent l entry c.mem :=
      pO.afterLocalWrites (gw.args.mem ▸ Guide.readFrame site o.values o.store)
        (fun w hw => (rwFacts w (List.mem_append_left _ hw)).1)
        (fun w hw => (rwFacts w (List.mem_append_left _ hw)).2.1)
        (fun w hw => (rwFacts w (List.mem_append_left _ hw)).2.2.1)
    have hKsC : { ({ l.initial with external := o.store }) with external := c.mem } = { l.initial with external := c.mem } := rfl
    have hKsP : { ({ l.initial with external := c.mem }) with external := Fgets.pushed c } = { l.initial with external := Fgets.pushed c } := rfl
    have stdioC : PipeStdioInv l (FileHeap.owns J) [] { l.initial with external := c.mem } := hKsC ▸ gw.stdio
    have stdioPushed : PipeStdioInv l (FileHeap.owns J) [] { l.initial with external := Fgets.pushed c } :=
      hKsP ▸ Prompt.stackWindow stdioC (Fgets.pushed_frame c) (pC.stackApart spillHi)
        (fun i hi w hw => pC.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioC.staticIn hi) (spillHi w hw))
    have taskPushed : CallsTaskEntry (Fgets.pushed c) l.tid := taskEntry_of_kept kRead taskO
    have spentPushed : Loop.pipeSpent l (Fgets.pushed c) ≤ Loop.pipeSpent l m + site.bytes.length := by
      have hEq := pipeSpent_eq_of_highWrites (l := l) pO.window.injective kRead
        (fun w hw => (rwFacts w hw).2.2.2)
      rw [hEq]; exact spentO

    have hSp1Nat : (word o.values 4).toNat = (mainBase entry + 968).toNat - 3352 := by rw [hSp1]; exact hSpNat
    have hPrevUser := origin.memory.previous
    have hSent := origin.sentinel
    have hFs := origin.fs
    have hCRspEq : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
      rw [gw.args.rsp, hSp1, hSpEq]; change _ - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_p]
    have hReadWritesBounds : ∀ w ∈ Guide.readWrites site o.values ++ StackWords.ranges c (Fgets.spills c),
        (0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) ∧
        ((w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3352) ∨
          (site = .first ∧ w = (Alloc.sp (chatCaller entry) + 16, 8))) := by
      intro w hw
      rcases List.mem_append.mp hw with hR | hS
      · unfold Guide.readWrites at hR
        rcases List.mem_append.mp hR with hF | hP
        · cases site with
          | system | again => simp at hF
          | first =>
            simp only [↓reduceIte, List.mem_singleton] at hF
            subst hF; rw [hSp1]
            refine ⟨⟨?_, ?_⟩, .inr ⟨rfl, rfl⟩⟩
            · dsimp only
              rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]
              exact Nat.le_trans hSb (Nat.sub_le_sub_left (by decide) _)
            · dsimp only
              rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]
              exact Nat.le_trans (Nat.add_le_add_right (Nat.sub_le _ _) 8) (Nat.le_trans (Nat.add_le_add_left (by decide) _) hHi)
        · obtain rfl := List.mem_singleton.mp hP
          have hEq8 : word o.values 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
            rw [hSp1, hSpEq]; change _ - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_p]
          have hNat8 : (word o.values 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
            rw [hEq8]; exact p.window.at_ (by decide : 3360 ≤ 32712)
          exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inl (by dsimp only; omega)⟩
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hS
        have hq := q.1.isLt
        have hEqQ : StackWords.slot c q.1 = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * q.1.val) := by
          unfold StackWords.slot; rw [hCRspEq, bv_sub_sub_p]
        have hNatQ : (StackWords.slot c q.1).toNat = (mainBase entry + 968).toNat - (3360 + 8 * q.1.val) := by
          rw [hEqQ]; exact p.window.at_ (by omega)
        exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inl (by dsimp only; omega)⟩
    -- Identify `Fgets.dest c = guideDestPtr entry site`
    have hDestPtr : Fgets.dest c = guideDestPtr entry site := by
      unfold Fgets.dest
      rw [gw.args.buffer]
      cases site with
      | system => simp [Guide.dest, guideDestPtr, hSp1]
      | first => simp [Guide.dest, guideDestPtr, hSp1]
      | again =>
        simp only [Guide.dest, guideDestPtr, reduceCtorEq, ↓reduceIte, hSp1]
        have hAbove1 := sbk1.above p (by omega)
        exact (load_from_above_p hAbove1
          (by change _ + 8 ≤ _; rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)
          (by rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)).trans (hPrevUser rfl)
    -- Build `FgetsGeom entry c (guideDestOff site)`
    have hCFs : word c.args 53 = 0x418078 := by
      have h1 := congrArg Prod.fst (gw.args.controls.trans hSaved1.2.2.2.2.2.2)
      simpa [word, savedControls] using h1.trans hFs
    have g : FgetsGeom entry c (guideDestOff site) := {
      hRsp := hCRspEq
      hDst := hDestPtr.trans (guideDestPtr_eq entry site)
      hDstLo := by cases site <;> decide
      hDstHi := by cases site <;> decide
      hFs := hCFs
    }
    -- `Prompt.Sentinel (Fgets.pushed c) (Fgets.dest c)`
    have hSentPushed : Prompt.Sentinel (Fgets.pushed c) (Fgets.dest c) := by
      rw [hDestPtr]
      cases site with
      | first | again =>
        simp only [guideDestPtr, reduceCtorEq, ↓reduceIte]
        unfold Prompt.Sentinel
        have hEq : Alloc.sp (chatCaller entry) + 656 + 511 = Alloc.sp (chatCaller entry) + 1167 := by bv_omega
        rw [hEq]; exact pPushed.userSentinel
      | system =>
        simp only [guideDestPtr, ↓reduceIte]
        unfold Prompt.Sentinel
        have h655Eq : Alloc.sp (chatCaller entry) + 144 + 511 =
            Alloc.sp (chatCaller entry) + BitVec.ofNat 64 655 := by bv_omega
        have h655Nat : (Alloc.sp (chatCaller entry) + 144 + 511).toNat =
            (mainBase entry + 968).toNat - 2697 := by
          rw [h655Eq]; exact hOffNat 655 (by decide)
        have hStep1 : memLoad o.store (Alloc.sp (chatCaller entry) + 144 + 511) 8 =
            memLoad m (Alloc.sp (chatCaller entry) + 144 + 511) 8 :=
          load_from_above_p (sbk1.above p (by omega)) (by change _ + 1 ≤ _; omega) (by omega)
        have hStep2 : memLoad (Fgets.pushed c) (Alloc.sp (chatCaller entry) + 144 + 511) 8 =
            memLoad o.store (Alloc.sp (chatCaller entry) + 144 + 511) 8 := by
          apply kRead.load (by change _ + 1 ≤ _; omega)
          intro w hw
          have hb := hReadWritesBounds w hw
          rcases hb.2 with hLoW | ⟨hImp, _⟩
          · exact (p.window.injective.of_space (by simp [Memory.space, sp1])).apart
              (by change _ + 1 ≤ _; omega) hb.1.2 (.inr (by dsimp only; omega))
          · cases hImp
        exact (hStep2.trans hStep1).trans hSent
    -- On `.first`, `Fgets.pushed c` already holds `sp + 656` at `sp + 16`
    have hFirstSlotPushed : site = .first →
        memLoad (Fgets.pushed c) (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656 := by
      intro hSite; subst hSite
      have hLoadC : memLoad c.mem (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656 := by
        rw [gw.args.mem]
        unfold Guide.readStore Guide.savedUser Guide.dest
        rw [hSp1]
        have hDisj8 : Apart (memStore o.store (Alloc.sp (chatCaller entry) + 16) (Alloc.sp (chatCaller entry) + 656))
            (Alloc.sp (chatCaller entry) + 16) 8 (Alloc.sp (chatCaller entry) - 8) 8 := by
          have hEq8 : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
            rw [hSpEq]; change _ - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_p]
          have hNat8 : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
            rw [hEq8]; exact p.window.at_ (by decide : 3360 ≤ 32712)
          have hSpStore : Memory.space (memStore o.store (Alloc.sp (chatCaller entry) + 16) (Alloc.sp (chatCaller entry) + 656)) =
              Memory.space m := by rw [space_memStore]; simp [Memory.space, sp1]
          exact (p.window.injective.of_space hSpStore).apart
            (by rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)
            (by rw [hNat8]; omega)
            (.inr (by dsimp only; rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide), hNat8]; omega))
        rw [memLoad_memStore_apart_kernel _ _
          (by rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega) hDisj8]
        have hWr16 : Writable Img.code o.store (Alloc.sp (chatCaller entry) + 16) 8 := by
          have hEq16 : Alloc.sp (chatCaller entry) + 16 = (mainBase entry + 968) - BitVec.ofNat 64 3336 := by
            rw [hSpEq]; exact bv_sub_add_p _ 3352 16 (by decide)
          rw [hEq16]
          exact (p.window.of_space (by simp [Memory.space, sp1])).writeAt (by decide) (by decide)
        exact memLoad_memStore_kernel Img.code o.store _ (by decide) (by decide) _ hWr16
      have hKeepSpills : memLoad (Fgets.pushed c) (Alloc.sp (chatCaller entry) + 16) 64 =
          memLoad c.mem (Alloc.sp (chatCaller entry) + 16) 64 := by
        apply (Fgets.pushed_frame c).load
          (by change _ + 8 ≤ _; rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)
        intro w hw
        have hSpC : Memory.space c.mem = Memory.space m := by
          rw [gw.args.mem]; exact (Guide.readFrame .first o.values o.store).space.trans (by simp [Memory.space, sp1])
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
        have hq := q.1.isLt
        have hEqQ : StackWords.slot c q.1 = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * q.1.val) := by
          unfold StackWords.slot; rw [hCRspEq, bv_sub_sub_p]
        have hNatQ : (StackWords.slot c q.1).toNat = (mainBase entry + 968).toNat - (3360 + 8 * q.1.val) := by
          rw [hEqQ]; exact p.window.at_ (by omega)
        exact (p.window.injective.of_space hSpC).apart
          (by rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)
          (by dsimp only; rw [hNatQ]; omega)
          (.inr (by dsimp only; rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide), hNatQ]; omega))
      exact hKeepSpills.trans hLoadC
    -- Frame preservation helper up to `Fgets.pushed c`
    have hKeepToPushed : ∀ off bits, off + bits / 8 ≤ 2384 →
        (site ≠ .first ∨ off + bits / 8 ≤ 16 ∨ 24 ≤ off) →
        memLoad (Fgets.pushed c) (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
          memLoad m (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
      intro off bits hFit hNot16
      have hONat := hOffNat off (by omega)
      have hStep1 : memLoad o.store (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
          memLoad m (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits :=
        load_from_above_p (sbk1.above p (by omega)) (by omega) (by omega)
      have hStep2 : memLoad (Fgets.pushed c) (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
          memLoad o.store (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
        apply kRead.load (by omega)
        intro w hw
        have hb := hReadWritesBounds w hw
        rcases hb.2 with hLoW | ⟨hSiteF, rfl⟩
        · exact (p.window.injective.of_space (by simp [Memory.space, sp1])).apart
            (by omega) hb.1.2 (.inr (by dsimp only; omega))
        · have hDisj : NumDisjoint (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off, bits / 8)
              (Alloc.sp (chatCaller entry) + 16, 8) := by
            rcases hNot16 with hNe | hLt | hGe
            · exact (hNe hSiteF).elim
            · exact .inl (by dsimp only; rw [hONat, show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)
            · exact .inr (by dsimp only; rw [hONat, show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)
          exact (p.window.injective.of_space (by simp [Memory.space, sp1])).apart
            (by omega) hb.1.2 hDisj
      exact hStep2.trans hStep1
    obtain ⟨v1, e1⟩ := origin.memory.visit.afterStdout p sp1 fs1 sbk1
    obtain ⟨v2, e2⟩ := v1.afterKept pO kRead (fun w hw => (rwFacts w hw).1)
    have spPushed : (Fgets.pushed c).currentSpace? = m.currentSpace? := by
      obtain ⟨_,eq⟩ := kRead.eq
      rw [eq]; exact sp1
    refine ⟨c, u, ⟨origin, gw, g, hDestPtr, hSaved1, hSp1, hDfU, hSentPushed,
      ⟨slotsOfFrame origin.memory.toSlots origin.sysFit spPushed (fun off bits hf _ => hKeepToPushed off bits hf),
        stdioPushed, gw.window, taskPushed, v2, origin.memory.reserve.transport (p.sameProcess pPushed) (e2.trans e1)⟩,
      hFirstSlotPushed, spentPushed⟩, pPushed, e2.trans e1, checked⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUserProofs LinuxUserProofs.VM Musl.Stdio
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt GuideGateway

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- Run the guide printf and its read-call setup to the selected fgets block 17. -/
theorem guideGateway {l ds}
    (advance : Advance l ds)
    (pure : PureTransport l ds)
    (printf : Printf l ds) :
    GuidePrint l ds := by
  intro t prefix_ x start
  obtain ⟨origin, running, mark⟩ := start
  let entry := atPrefix l ds
  let sp : Ptr := Alloc.sp (chatCaller entry)
  have source : t.m = x.machine.external := (ScratchDepth.Interior.running_relation mark.agrees running).store
  have p : ChatPersistent l entry t.m := by rw [source]; exact mark.persistent
  have apart : Basic.Space.FilesApart t.m := by rw [source]; exact mark.phys.kernel.filesApart
  change Prepared l entry t at origin
  have spEq : sp = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have slot : word t.v 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [origin.sp,chatCaller_sp_eq]; generalize mainBase entry = b; bv_omega
  have natSp : sp.toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [spEq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have natSlot : (word t.v 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [slot]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨c,⟨n,bound,steps⟩,args⟩ := Guide.toPrint t.site t.v t.m mainCaller
    (by rw [slot]; exact p.regionAt (off := 3360) (len := 8) (by decide) (by decide))
  have front := admitGuideCall origin p args
  have frame : KeptBytes t.m c.mem [(word t.v 4 - 8, 8)] := by rw [args.mem]; exact KeptBytes.store ..
  have preSpent : Loop.pipeSpent l c.mem = Loop.pipeSpent l t.m :=
    pipeSpent_eq_of_highWrites p.window.injective frame (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact (p.belowChatSp_facts (w := (word t.v 4 - 8,8)) (k := 3360) (by decide) (by decide)
        (by change 8 ≤ 3360 - 3352; decide) slot).2.2.2)
  have kept : StdoutBytesKept entry sp t.m c.mem := by
    have low := p.window.low
    have high := p.window.high
    apply StdoutBytesKept.of_bytes p frame.bytes _ (by omega)
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inl (by dsimp only; omega)
  have distinct : Guide.start t.site t.v t.m mainCaller ≠ Guide.printed t.site c mainCaller :=
    fun eq => (by decide : "chat" ≠ "printf") (congrArg Thread.fn eq)
  cases n with
  | zero => exact False.elim (distinct (ReturnBlock.unique (.zero _) steps))
  | succ n =>
    have path : PurePath l (Guide.start t.site t.v t.m mainCaller) (n+1) := by
      refine chatBlock rfl mainStack ?_ ?_ apart
      · have length : (Img.Fn.chat.counts t.site.label).length = 4 := by cases t.site <;> decide
        change 0 + (n + 1) ≤ (Img.Fn.chat.counts t.site.label).length
        omega
      · cases t.site <;> simp only [Guide.start, Guide.Site.body]
        · check_file_body Img.Fn.chat.b87
        · check_file_body Img.Fn.chat.b107
        · check_file_body Img.Fn.chat.b25
    apply Parts.Chat.NativePrompt.bind (Chunk.ofPure (pure mark.cursor running steps path))
    rintro q y ⟨cur, runC, times⟩
    change TimersExpired c.mem y.machine.external at times
    let c' : Call := {c with mem := y.machine.external}
    have admitted : PrintEntry l entry t.J c' _ t.phase := printTimers times front
    obtain ⟨back,space,fs,bytes⟩ := timerStore times
    have wordEq : c'.ret = c.ret := back c.rsp 64
    have guard : ReturnGuard c' (Guide.frames t.site mainCaller) :=
      ReturnGuard.call (wordEq.trans args.ret) (ReturnGuard.guide args mainCaller).2
    have call := printf admitted cur (innerStack _ _) guard (Guide.entry t.site c' mainCaller) runC
    apply Parts.Chat.NativePrompt.bind call.chunk
    rintro r z ⟨o,rs,u,_,post,ret,runO,afterCur⟩
    have abi : c.Returns o := ⟨post.abi.1.trans (congrArg (fun z : BitVec 64 => some (⟨64,z⟩ : Value)) wordEq),post.abi.2⟩
    have eq := Thread.Outcome.next.inj (ret.symm.trans (Guide.resume args abi mainCaller))
    subst u
    have actual : o.store = z.machine.external := (ScratchDepth.Interior.running_relation afterCur.agrees runO).store
    have hSp : word o.values 4 = sp := by rw [abi.2.1,args.rsp,origin.sp]; change sp-8+8 = sp; bv_omega
    obtain ⟨_,frameEq⟩ := frame.eq
    have spOld : o.store.currentSpace? = t.m.currentSpace? := post.space.trans (space.trans (by rw [frameEq]; rfl))
    have fsOld : o.store.fileSystem = t.m.fileSystem := post.fs.trans (fs.trans (by rw [frameEq]))
    have sbk : StdoutBytesKept entry sp t.m o.store := by
      have timed : StdoutBytesKept entry sp c.mem c'.mem := fun x _ _ _ _ _ => bytes x
      refine kept.trans (timed.trans ?_)
      apply post.kept.mono
      change (sp-8).toNat ≤ sp.toNat
      rw [show sp - 8 = word t.v 4 - 8 by rw [origin.sp],natSlot,natSp]; omega
    obtain ⟨rc,u,gate,pEnd,sorted,count,cap,checked⟩ := setup origin p (by rw [actual]; exact afterCur.phys.kernel.filesApart)
      post.persistent post.stdio post.input post.task (args.saved.trans abi.2.2) hSp (post.df.trans args.df)
      ((by rw [← preSpent, ← Guide.spentAfterTimers l times]; exact post.budget)) sbk spOld fsOld
    cases count with
    | zero =>
      have same := checked.localSteps.steps
      exact False.elim ((by decide : "chat" ≠ "fgets") (congrArg Thread.fn (ReturnBlock.unique (.zero _) same)))
    | succ count =>
      apply mapChunk (Chunk.ofPure (pure afterCur runO checked.localSteps.steps checked.purePath))
      rintro f v' ⟨last,active,elapsed⟩
      obtain ⟨g',newGate,hregs,mem⟩ := gateTimers (g := ⟨o,rc,u⟩) elapsed rfl gate pEnd cap checked.localSteps
      refine ⟨g',newGate,last.mark (pEnd.afterTimers elapsed) (mem ▸ newGate.memory.visit.mainHeap.inv) ?_,?_⟩
      · have sorted' := (timerStore elapsed).1 (mainBase entry + 384) 64
        rw [sorted',sorted,source]; exact mark.sorted
      · rw [hregs,mem]; exact active

end ProvableZdr.Llama2c.Parts.ChatLoop
