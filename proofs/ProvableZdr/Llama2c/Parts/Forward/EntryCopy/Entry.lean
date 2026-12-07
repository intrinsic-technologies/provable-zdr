import ProvableZdr.Llama2c.Parts.Forward
import ProvableZdr.Llama2c.Compute.Forward.Entry.Fields

namespace ProvableZdr.Llama2c.Parts.Forward.EntryCopy

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Musl.Stdio Llama2c.Calls
open Llama2c.ChatLoop Parts.Forward Compute.Forward
open Compute.Forward.Projection (Outside)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

private theorem trAddr_eq (x : BitVec 64) : x + 80 = (x + 968) - BitVec.ofNat 64 888 := by bv_omega

private theorem sub_add_eq (top : BitVec 64) (d off : Nat) (h : off ≤ d) :
    (top - BitVec.ofNat 64 d) + BitVec.ofNat 64 off = top - BitVec.ofNat 64 (d - off) := by
  have : BitVec.ofNat 64 d = BitVec.ofNat 64 (d - off) + BitVec.ofNat 64 off := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [this]; bv_omega

private theorem sub_sub_eq (top : BitVec 64) (d1 d2 : Nat) :
    (top - BitVec.ofNat 64 d1) - BitVec.ofNat 64 d2 = top - BitVec.ofNat 64 (d1 + d2) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem copyLayout {entry : KernelState} {s : Compute.Greedy.Site} {regs : Regs}
    {k : KernelData} {file wPtr sPtr}
    (g : ForwardZoneGeom k (mainBase entry + 968) file wPtr sPtr)
    (stack : word regs 4 = Alloc.sp (chatCaller entry))
    (model : Entry.model (ForwardSite.call s regs k) = mainBase entry + 80)
    (token : (ForwardSite.token s regs).toNat < 32000) (df : regs[22].get 1 = 0) :
    let c := ForwardSite.call s regs k
    let pos := (ForwardSite.position s regs).toNat
    Entry.CopyInput c pos (ForwardSite.token s regs).toNat ∧
    Outside (Entry.sp c, 368) (Entry.copyWrites c) ∧
    Outside (Entry.model c, 264) (Entry.writes c pos) := by
  let top := mainBase entry + 968
  let tr := mainBase entry + 80
  let c := ForwardSite.call s regs k
  have hWinLow : 32712 ≤ top.toNat := g.window.low
  have hWinHi : top.toNat + 56 ≤ Memory.userLimit := g.window.high
  have hTopAt : ∀ d, d ≤ 32712 → (top - BitVec.ofNat 64 d).toNat = top.toNat - d :=
    fun d hd => g.window.at_ hd
  have hRegSp : word regs 4 = top - BitVec.ofNat 64 3352 :=
    stack.trans (chatCaller_sp_eq entry)
  have hPushW : Writable Img.code k (word regs 4 - 8) 8 := by
    rw [hRegSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_sub_eq top 3352 8]
    exact g.window.writeAt (k := 3360) (n := 8) (by decide) (by decide)
  have hTrEq : Entry.model c = tr := model
  have hTrSub : tr = top - BitVec.ofNat 64 888 := trAddr_eq (mainBase entry)
  have hTrNat : tr.toNat = top.toNat - 888 := by
    rw [hTrSub]; exact g.window.at_ (k := 888) (by decide)
  have hCRsp : c.rsp = top - BitVec.ofNat 64 3360 := by
    rw [ForwardSite.stack, hRegSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      sub_sub_eq top 3352 8]
  have hCSp : Entry.sp c = top - BitVec.ofNat 64 3720 := by
    unfold Entry.sp; rw [hCRsp, show (360 : BitVec 64) = BitVec.ofNat 64 360 from rfl,
      sub_sub_eq top 3360 360]
  have hCSpNat : (Entry.sp c).toNat = top.toNat - 3720 := by
    rw [hCSp]; exact g.window.at_ (k := 3720) (by decide)
  have hSpSub8Nat : (Entry.sp c - 8).toNat = top.toNat - 3728 := by
    rw [hCSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_sub_eq top 3720 8]
    exact g.window.at_ (k := 3728) (by decide)
  have hPushFrame : KeptBytes k c.mem [(word regs 4 - 8, 8)] := KeptBytes.store ..
  have hPushAddr : word regs 4 - 8 = top - BitVec.ofNat 64 3360 := by
    rw [hRegSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_sub_eq top 3352 8]
  have hPushNat : (word regs 4 - 8).toNat = top.toNat - 3360 := by
    rw [hPushAddr]; exact g.window.at_ (k := 3360) (by decide)
  have hWinC : Window c.mem top 32712 56 :=
    ⟨hWinLow, hWinHi, hPushFrame.readable g.window.read, hPushFrame.writable g.window.write,
     g.window.injective.of_space hPushFrame.space⟩
  have hStackDisjPush : ∀ d len, d ≤ 32712 → len ≤ d → (d ≤ 3352 ∨ 3360 + len ≤ d) →
      Apart k (top - BitVec.ofNat 64 d) len (word regs 4 - 8) 8 := by
    intro d len hd hlen hsep
    apply g.window.injective.apart (g.window.readAt hd (by omega)).1 hPushW.1
    unfold NumDisjoint; dsimp only
    rw [hTopAt d hd, hPushNat]
    rcases hsep with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hLoadTrC : ∀ off bits, off + bits / 8 ≤ 264 →
      memLoad c.mem (tr + BitVec.ofNat 64 off) bits = memLoad k (tr + BitVec.ofNat 64 off) bits := by
    intro off bits hfit
    have hEq : tr + BitVec.ofNat 64 off = top - BitVec.ofNat 64 (888 - off) := by
      rw [hTrSub, sub_add_eq top 888 off (by omega)]
    rw [hEq]
    apply hPushFrame.load (g.window.readAt (k := 888 - off) (n := bits / 8) (by omega) (by omega)).1
    intro w hw
    rcases List.mem_singleton.mp hw with rfl
    exact hStackDisjPush (888 - off) (bits / 8) (by omega) (by omega) (Or.inl (by omega))

  have hXNe0 := g.sChecked .x rfl
  have hObjAddr : top - 888 = tr := hTrSub.symm
  have hEmbField : memLoad k (tr + BitVec.ofNat 64 40) 64 = wPtr .embedding := by
    have h := g.wObj.tokens
    rw [show mainBase entry + 968 - 888 = tr from hObjAddr] at h
    rwa [show tr + BitVec.ofNat 64 40 = tr + 32 + 8 by bv_omega]
  have hXField : memLoad k (tr + BitVec.ofNat 64 136) 64 = sPtr .x := by
    have h := g.sInst.slot .x
    rw [show mainBase entry + 968 - 888 = tr from hObjAddr] at h
    change memLoad k (tr + 136 + 0) 64 = _ at h
    rwa [show tr + 136 + 0 = tr + BitVec.ofNat 64 136 by bv_omega] at h
  have hXEqC : Entry.x c = sPtr .x := by
    unfold Entry.x; rw [hTrEq]
    have h1 : tr + 136 = tr + BitVec.ofNat 64 136 := by bv_omega
    rw [h1, hLoadTrC 136 64 (by decide)]
    exact hXField
  have hRowEqC : Entry.row c (ForwardSite.token s regs).toNat =
      wPtr .embedding + BitVec.ofNat 64 (16384 * (ForwardSite.token s regs).toNat) := by
    unfold Entry.row; rw [hTrEq]
    have h1 : tr + 40 = tr + BitVec.ofNat 64 40 := by bv_omega
    rw [h1, hLoadTrC 40 64 (by decide), hEmbField]

  have hEmbR : Readable k (wPtr .embedding) 524288000 := (g.wRW .embedding).1
  have hXR : Readable k (sPtr .x) 16384 := (g.sRW .x hXNe0).1
  have hXW : Writable Img.code k (sPtr .x) 16384 := (g.sRW .x hXNe0).2.1
  have hRowWithinEmb : Within (Entry.row c (ForwardSite.token s regs).toNat, 16384)
      (wPtr .embedding, 524288000) := by
    rw [hRowEqC]
    have hOff := toNat_add_ofNat hEmbR.1 (i := 16384 * (ForwardSite.token s regs).toNat) (by omega)
    unfold Within; dsimp only; rw [hOff]; exact ⟨by omega, by omega⟩
  have hRowReadC : Readable c.mem (Entry.row c (ForwardSite.token s regs).toNat) 16384 :=
    hPushFrame.readable (hEmbR.sub hRowWithinEmb.1 hRowWithinEmb.2)

  have hStackRangeDisjAlloc {a len} (apart : NumDisjoint (a, len) (windowRange top 32712 56))
      {w : Range} (lo : top.toNat - 32712 ≤ w.1.toNat)
      (hi : w.1.toNat + w.2 ≤ top.toNat + 56) : NumDisjoint (a, len) w := by
    refine NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_ apart
    change (top - BitVec.ofNat 64 32712).toNat ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ (top - BitVec.ofNat 64 32712).toNat + (32712 + 56)
    rw [hTopAt 32712 (by decide)]
    omega
  have hXDisj := g.sDisjWin .x hXNe0
  have hEmbDisj := g.wDisjWin .embedding
  have hConfig := g.config.2
  rw [show mainBase entry + 968 - 888 = tr from hObjAddr] at hConfig
  have hCfg : Entry.Config c := by
    have hCfgLoad (off val : Nat) (hmem : (off, val) ∈ ([(0, 4096), (4, 11008), (8, 32),
        (12, 32), (16, 32), (20, 32000), (24, 4096)] : List (Nat × Nat))) (hfit : off + 4 ≤ 264) :
        memLoad c.mem (tr + BitVec.ofNat 64 off) 32 = BitVec.ofNat 32 val :=
      (hLoadTrC off 32 (by omega)).trans (hConfig off val hmem)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hCSp]
      exact ⟨hWinC.readAt (k := 3720) (n := 368) (by decide) (by decide),
             hWinC.writeAt (k := 3720) (n := 368) (by decide) (by decide),
             fun x y _ _ => hWinC.injective x y trivial trivial⟩
    · rw [hTrEq, hTrSub]
      exact hWinC.readAt (k := 888) (n := 264) (by decide) (by decide)
    · apply hWinC.injective.apart
        (by rw [hTrEq, hTrSub]; exact (hWinC.readAt (k := 888) (n := 264) (by decide) (by decide)).1)
        (by rw [hCSp]; exact (hWinC.readAt (k := 3720) (n := 368) (by decide) (by decide)).1)
      rw [hTrEq]; unfold NumDisjoint; dsimp only; rw [hTrNat, hCSpNat]; exact Or.inr (by omega)
    · rw [hTrEq]
      have h0 : tr = tr + BitVec.ofNat 64 0 := by bv_omega
      rw [h0]; exact hCfgLoad 0 4096 (by decide) (by decide)
    · rw [hTrEq]; exact hCfgLoad 12 32 (by decide) (by decide)
    · rw [hTrEq]; exact hCfgLoad 16 32 (by decide) (by decide)
    · rw [hTrEq]; exact hCfgLoad 4 11008 (by decide) (by decide)
    · rw [hTrEq]; exact hCfgLoad 8 32 (by decide) (by decide)
  -- Helper: any stack range `Entry.sp c + off` (or `Entry.sp c - 8`) inside `[top - 3728, top - 3352]`
  have hInEntryStack : ∀ (w : Range),
      w ∈ ((Entry.entrySaves c ++ Entry.localSaves c (ForwardSite.position s regs).toNat) ++
          [(Entry.sp c - 8, 8)]) →
      top.toNat - 3728 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top.toNat - 3352 := by
    intro w hw
    simp only [Entry.entrySaves, Entry.entrySlots, Entry.pushes, Entry.localSaves,
      Entry.dimSlots, Entry.dimsBeforeHidden, Entry.embedSlots,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | (dsimp only [Slot.range]
         rw [hCSp, sub_add_eq top 3720 _ (by decide), hTopAt _ (by decide)]
         exact ⟨by omega, by omega⟩)
      | (dsimp only
         rw [hSpSub8Nat]
         exact ⟨by omega, by omega⟩)
  have hLocalStack : ∀ (w : Range),
      w ∈ Entry.localSaves c (ForwardSite.position s regs).toNat →
      top.toNat - 3720 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top.toNat - 3444 := by
    intro w hw
    simp only [Entry.localSaves, Entry.dimSlots, Entry.dimsBeforeHidden, Entry.embedSlots,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [Slot.range]
      rw [hCSp, sub_add_eq top 3720 _ (by decide), hTopAt _ (by decide)]
      exact ⟨by omega, by omega⟩
  have hInitStack : ∀ (w : Range),
      w ∈ (Entry.initSlots c (ForwardSite.position s regs).toNat).map (Slot.range (Entry.sp c)) →
      top.toNat - 3720 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top.toNat - 3440 := by
    intro w hw
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hw
    have fit := Entry.initRoom sl hsl
    have pos_ := fit.positive; have end_ := fit.ending
    have ha := toNat_add_ofNat (a := Entry.sp c) (n := 368) (i := sl.off)
      (by rw [hCSpNat]; omega) (by omega)
    rw [hCSpNat] at ha
    dsimp only [Slot.range]; rw [ha]; exact ⟨by omega, by omega⟩
  -- Entry.CopyInput c
  have hCopy : Entry.CopyInput c (ForwardSite.position s regs).toNat (ForwardSite.token s regs).toNat := by
    refine ⟨hCfg, ?_, ?_, ?_, token, hWinC.injective, ?_,
      hRowReadC, by rw [hXEqC]; exact hPushFrame.writable hXW, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [hCRsp]; exact hWinC.readAt (k := 3360) (n := 8) (by decide) (by decide)
      · rw [ForwardSite.returnWord hPushW]; cases s <;> decide +kernel
    · change ((ForwardSite.token s regs).setWidth 64).setWidth 32 = _
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.ofNat_toNat]
    · change ((ForwardSite.position s regs).setWidth 64).setWidth 32 = _
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.ofNat_toNat]
    · rw [ForwardSite.df]; exact df
    · rw [hXEqC]
      exact NumDisjoint.within hRowWithinEmb ⟨Nat.le_refl _, Nat.le_refl _⟩
        (g.sDisjW .x .embedding hXNe0).symm
    · rw [hCSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_sub_eq top 3720 8]
      exact hWinC.readAt (k := 3728) (n := 8) (by decide) (by decide)
    · rw [hCSp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sub_sub_eq top 3720 8]
      exact hWinC.writeAt (k := 3728) (n := 8) (by decide) (by decide)
    · rw [hXEqC]
      exact (hStackRangeDisjAlloc hXDisj
        (by dsimp only; rw [hSpSub8Nat]; omega) (by dsimp only; rw [hSpSub8Nat]; omega)).symm
    · intro w hw
      obtain ⟨wLo, wHi⟩ := hInEntryStack w hw
      exact ⟨by omega,
        NumDisjoint.within hRowWithinEmb ⟨Nat.le_refl _, Nat.le_refl _⟩
          (hStackRangeDisjAlloc hEmbDisj (by omega) (by omega))⟩
    · intro w hw
      have h312 : (Entry.sp c + 312).toNat = top.toNat - 3408 := by
        rw [hCSp, show (312 : BitVec 64) = BitVec.ofNat 64 312 from rfl,
          sub_add_eq top 3720 312 (by decide)]
        exact g.window.at_ (k := 3408) (by decide)
      simp only [List.mem_append, Entry.copyWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hLoc | rfl | rfl
      · obtain ⟨wLo, wHi⟩ := hLocalStack w hLoc
        exact ⟨by omega, Or.inr (by dsimp only; rw [h312]; omega)⟩
      · exact ⟨by dsimp only; rw [hSpSub8Nat]; omega, Or.inr (by dsimp only; rw [hSpSub8Nat, h312]; omega)⟩
      · rw [hXEqC]
        exact ⟨hXR.1, (hStackRangeDisjAlloc hXDisj
          (by dsimp only; rw [h312]; omega) (by dsimp only; rw [h312]; omega)).symm⟩
  have hStackApart : Outside (Entry.sp c, 368) (Entry.copyWrites c) := by
    intro w hw
    simp only [Entry.copyWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by dsimp only; rw [hSpSub8Nat]; omega, Or.inr (by dsimp only; rw [hSpSub8Nat, hCSpNat]; omega)⟩
    · rw [hXEqC]
      exact ⟨hXR.1, (hStackRangeDisjAlloc hXDisj
        (by dsimp only; rw [hCSpNat]; omega) (by dsimp only; rw [hCSpNat]; omega)).symm⟩
  have hModelApart : Outside (Entry.model c, 264) (Entry.writes c (ForwardSite.position s regs).toNat) := by
    intro w hw
    rw [hTrEq]
    simp only [Entry.writes, Entry.copyWrites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((hE | hL) | (rfl | rfl)) | hI
    · obtain ⟨wLo, wHi⟩ := hInEntryStack w (List.mem_append_left _ (List.mem_append_left _ hE))
      exact ⟨by omega, Or.inr (by dsimp only; rw [hTrNat]; omega)⟩
    · obtain ⟨wLo, wHi⟩ := hInEntryStack w (List.mem_append_left _ (List.mem_append_right _ hL))
      exact ⟨by omega, Or.inr (by dsimp only; rw [hTrNat]; omega)⟩
    · exact ⟨by dsimp only; rw [hSpSub8Nat]; omega, Or.inr (by dsimp only; rw [hSpSub8Nat, hTrNat]; omega)⟩
    · rw [hXEqC]
      exact ⟨hXR.1, (hStackRangeDisjAlloc hXDisj
        (by dsimp only; rw [hTrNat]; omega) (by dsimp only; rw [hTrNat]; omega)).symm⟩
    · obtain ⟨wLo, wHi⟩ := hInitStack w hI
      exact ⟨by omega, Or.inr (by dsimp only; rw [hTrNat]; omega)⟩

  exact ⟨hCopy, hStackApart, hModelApart⟩

/-- The transformer pointer for the selected call is the pointer saved by chat. -/
theorem entryCopyLayout {l : Launch} (v : PositionVisit l) (geo : v.geometryAt v.store) :
    Entry.CopyInput v.activation.call v.activation.pos v.activation.token ∧
    Outside (Entry.sp v.activation.call, 368) (Entry.copyWrites v.activation.call) ∧
    Outside (Entry.model v.activation.call, 264) (Entry.writes v.activation.call v.activation.pos) := by
  refine copyLayout geo v.selected.stack ?_ v.selected.token v.selected.df
  change memLoad v.store (word v.regs 4 + 24) 64 = mainBase v.entry + 80
  rw [v.selected.stack]
  exact v.memory.transformer.trans (chatTrObj_of_cut v.cut)

end ProvableZdr.Llama2c.Parts.Forward.EntryCopy
