import Hkdf.Proofs.ExpandFromPrk.Pads
import Hkdf.Proofs.ExpandFromPrk.PackedBytes
import Hkdf.Proofs.Common.Instructions.RepMovsq.Memory
import Crypto.Compat.Frame
set_option autoImplicit false

namespace Hkdf.Proofs.ExpandFromPrk
open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common Hkdf.Proofs.Common.SHA256
open Hkdf.Proofs.Common.StackSlots Hkdf.Proofs.Common.Machine Hkdf.Proofs.ExpandFromPrk.Pack
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
theorem assembleHmacObserved [bindings : Bindings] {initial s : RamState} {key : ByteArray}
    (stack : Stack.Valid initial 2648) (avoid : (Stack.region initial 2648).Avoids
      (fun a => InProgram a ∨ InPageTables a))
    (outside : ¬ InProgram (returnBoundary initial).rip) (stride : UnitStringStride bindings)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode layout_runRows)
    (running : Running initial s) (args : Arguments initial s) (rsp : stackPtr s = slot initial 376)
    (rip : s.RIP = 0x2000134e) (digests : PadDigests initial s key) :
    ∃ u t, Advances (returnBoundary initial) 24 s u ∧
      _root_.Crypto.StoreTrace decode (returnBoundary initial) s 24 (fun a => (slotRegion initial 272 224).Contains a.toNat) ∧
      ReadyToStep u ∧ ProgramLoaded u ∧ Instructions.RepMovsq.RepMovsqPre 0x200013e1 u ∧
      (rcx.read u).toNat = 10 ∧ rsi.read u = slot initial 272 ∧ rdi.read u = slot initial 128 ∧
      Advances (returnBoundary initial) 10 u t ∧ Running initial t ∧ Arguments initial t ∧ stackPtr t = slot initial 376 ∧
      t.RIP = 0x200013e4 ∧ HmacAt t (slot initial 192) key ByteArray.empty := by
  let base := slot initial 376
  let boundary := returnBoundary initial
  obtain ⟨low, high⟩ := CallFrame.stack_bounds stack
  have address (offset : Nat) (h : offset ≤ 376) :
      base + BitVec.ofNat 64 offset = stackPtr initial - BitVec.ofNat 64 (376-offset) := by
    apply BitVec.eq_sub_iff_add_eq.mpr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show offset + (376-offset) = 376 by omega]
    exact BitVec.sub_add_cancel _ _
  have addressNat (offset : Nat) (h : offset ≤ 376) :
      (base + BitVec.ofNat 64 offset).toNat = (stackPtr initial).toNat - (376-offset) := by
    rw [address offset h]
    exact CallFrame.stack_sub_toNat stack (by omega)
  have rspS : rspOf s = base := rsp
  have readable (offset len : Nat) (ho : offset ≤ 376) (hl : len ≤ 384-offset) :
      MemReadable s (base + BitVec.ofNat 64 offset) len := by
    rw [address offset ho]
    exact CallFrame.stack_readable stack running.allocated (by omega) (by omega)
  have writable (offset : Nat) (ho : offset ≤ 376) (ha : offset % 8 = 0) :
      MemWritable s (base + BitVec.ofNat 64 offset) 8 := by
    rw [address offset ho]
    exact CallFrame.stack_writable8 stack avoid running.allocated (by omega) (by omega)
  have avoidsStack : (Stack.region initial 2648).Avoids InProgram :=
    fun a ha h ↦ avoid a ha (.inl h)
  have codeApart (offset len codeOffset codeLen : Nat) (ho : offset ≤ 376)
      (hl : len ≤ 384-offset) (hb : codeOffset + codeLen ≤ 115149) :
      RangeApart (base + BitVec.ofNat 64 offset) len
        (Extracted.textAddress + BitVec.ofNat 64 codeOffset) codeLen := by
    rw [address offset ho]
    exact CallFrame.stack_codeApart stack avoidsStack (by omega) (by omega) hb
  have layoutPre : LayoutPre s := by
    refine ⟨rip, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [rspS]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact readable _ _ (by decide) (by decide)
    · intro i hi
      rw [rspS]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact writable _ (by decide) (by decide)
    · rw [rspS, show base + 247 = _ from address 247 (by decide)]
      exact CallFrame.stack_writable1 stack avoid running.allocated (by decide)
    · intro i hi
      rw [rspS]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact codeApart _ _ 0x134e _ (by decide) (by decide) (by decide)
    · rw [rspS]
      exact codeApart 247 1 0x134e 147 (by decide) (by decide) (by decide)
  obtain ⟨u, runU, readyU, _, effectU, trace⟩ := layout_run_checked boundary outside decode registered s
    (supportedMachine_readyToStep running.machine)
    (programText_slice (programLoaded_codeIn running.loaded) 0x134e layoutBytes
      (by decide) (by decide +kernel)) layoutPre
  let written : MemoryRegion := ⟨(base + BitVec.ofNat 64 104).toNat, 224⟩
  have contains {offset len : Nat} (low : 104 ≤ offset) (high : offset+len ≤ 328)
      {a : BitVec 64} (ha : (Component.mem
        (base + BitVec.ofNat 64 offset) len).Covers a) :
      written.Contains a.toNat := by
    obtain ⟨j, hj, rfl⟩ := ha
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, addressNat (offset+j) (by omega)]
    change (base + BitVec.ofNat 64 104).toNat ≤ _ ∧
      _ < (base + BitVec.ofNat 64 104).toNat + 224
    rw [addressNat 104 (by decide)]
    constructor <;> omega
  have footprintU : WritesWithin (layoutEffect s).components #v[written] := by
    intro c hc a ha
    simp only [layoutEffect, Effect.components, List.map_cons, List.map_nil,
      Write.component, Operand.component, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    all_goals rw [rspS] at ha
    all_goals exact ⟨written, by simp, contains (by decide) (by decide) ha⟩
  have inStack {a : Nat} (ha : written.Contains a) :
      (Stack.region initial 2648).Contains a := by
    change (base + BitVec.ofNat 64 104).toNat ≤ a ∧
      a < (base + BitVec.ofNat 64 104).toNat + 224 at ha
    rw [addressNat 104 (by decide)] at ha
    change (Stack.region initial 2648).Contains a
    unfold MemoryRegion.Contains
    rw [Hkdf.Proofs.Common.Machine.stack_region_end]
    change (stackPtr initial).toNat - 2648 ≤ a ∧ a < (stackPtr initial).toNat + 8
    constructor <;> omega
  have avoids : ∀ region ∈ #v[Stack.region initial 2648],
      region.Avoids InProgram := by
    intro region hr a ha hin
    have eq : region = Stack.region initial 2648 := by simpa using hr
    exact avoidsStack a (eq ▸ ha) hin
  have runningU := running.of_agrees runU readyU effectU.agrees
    (by intro c hc a ha
        obtain ⟨region, hr, hin⟩ := footprintU c hc a ha
        have eq : region = written := by simpa using hr
        subst region
        exact ⟨_, Vector.mem_singleton_self _, inStack hin⟩)
    avoids (by simp [layoutEffect, Effect.components, Write.component, Operand.component])
  have frameU := effectU.agrees.memoryWriteFrame footprintU
  have stores := effectU.writes
  simp only [layoutEffect, Write.AllHold, Operand.read, rspS] at stores
  have outputU : rdi.read u = base + BitVec.ofNat 64 248 := stores.2.2.1
  have inputU : rsi.read u = base + BitVec.ofNat 64 104 := stores.2.2.2.1
  have countU : (rcx.read u).toNat = 10 := by
    have count : rcx.read u = 10 := stores.2.1
    rw [count]; rfl
  have uReadable (offset len : Nat) (ho : offset ≤ 376) (hl : len ≤ 384-offset) :
      MemReadable u (base + BitVec.ofNat 64 offset) len := by
    rw [address offset ho]
    exact CallFrame.stack_readable stack runningU.allocated (by omega) (by omega)
  have targetWrite : Hkdf.Proofs.Common.Instructions.CrossPageStore.Writable u
      (base + BitVec.ofNat 64 248) 80 := by
    refine ⟨uReadable 248 80 (by decide) (by decide), ?_⟩
    apply tables_of_not_reserved (by decide)
      (uReadable 248 80 (by decide) (by decide)).low
    intro i hi reserved
    apply avoid _ ?_ (.inr reserved)
    apply inStack
    apply contains (offset := 248) (len := 80) (by decide) (by decide)
    exact ⟨i, hi, rfl⟩
  have repPre : Hkdf.Proofs.Common.Instructions.RepMovsq.RepMovsqPre 0x200013e1 u := by
    apply Hkdf.Proofs.Common.Instructions.RepMovsq.pre_of_memory effectU.rip
      runningU.directionFlag.df countU
    · rw [inputU]
      exact uReadable 104 80 (by decide) (by decide)
    · rw [outputU]
      exact targetWrite
    · rw [inputU, outputU, addressNat 104 (by decide), addressNat 248 (by decide)]
      left
      omega
    · rw [outputU]
      exact codeApart 248 80 0x13e1 3 (by decide) (by decide) (by decide)
  have rep := Hkdf.Proofs.Common.Instructions.RepMovsq.rep_movsq_execution
    stride readyU
    (programText_slice (programLoaded_codeIn runningU.loaded) 0x13e1
      [0xf3,0x48,0xa5] (by decide) (by decide +kernel)) repPre countU
    (boundary_ne_program outside (inProgram_of_textOffset 0x13e1 (by decide)))
    (boundary_ne_program outside (inProgram_of_textOffset 0x13e4 (by decide)))
  change Advances boundary 10 u (nextStates 10 u) ∧
    ReadyToStep (nextStates 10 u) ∧
    (repMovsqEffect 0x200013e1 u).Holds u (nextStates 10 u) ∧
      (∀ i < 80, (nextStates 10 u).external[rdi.read u + BitVec.ofNat 64 i]? =
        u.external[rsi.read u + BitVec.ofNat 64 i]?) at rep
  generalize endpoint : nextStates 10 u = t at rep
  obtain ⟨runT, readyT, effectT, copied⟩ := rep
  have footprintT : WritesWithin (repMovsqEffect 0x200013e1 u).components #v[written] := by
    intro c hc a ha
    simp only [repMovsqEffect_components, countU, outputU, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    exact ⟨written, by simp, contains (offset := 248) (len := 80)
      (by decide) (by decide) ha⟩
  have runningT := runningU.of_agrees runT readyT effectT.agrees
    (by intro c hc a ha
        obtain ⟨region, hr, hin⟩ := footprintT c hc a ha
        have eq : region = written := by simpa using hr
        subst region
        exact ⟨_, Vector.mem_singleton_self _, inStack hin⟩)
    avoids (by simp [repMovsqEffect_components])
  have finalFrame := memoryWriteFrame_trans frameU
    (effectT.agrees.memoryWriteFrame footprintT)
  have agrees := effectU.agrees.trans effectT.agrees
  have componentsU : (layoutEffect s).components =
      [.reg 0, .reg 1, .reg 7, .reg 6, .mem (rspOf s + 247) 1,
       .mem (rspOf s + 176) 8, .mem (rspOf s + 168) 8, .mem (rspOf s + 160) 8,
       .mem (rspOf s + 144) 8, .mem (rspOf s + 152) 8, .mem (rspOf s + 104) 8,
       .mem (rspOf s + 112) 8, .mem (rspOf s + 120) 8, .mem (rspOf s + 128) 8,
       .mem (rspOf s + 136) 8, .rip] := by
    simp [layoutEffect, Effect.components, Write.component, Operand.component]
  have protects : Protects initial #v[written] := by
    intro r hr
    obtain rfl := Vector.mem_singleton.mp hr
    have start : base + BitVec.ofNat 64 104 = slot initial 272 := address 104 (by decide)
    change (slotRegion initial 48 56).Disjoint ⟨(base + BitVec.ofNat 64 104).toNat,224⟩ ∧
      (slotRegion initial 288 16).Disjoint ⟨(base + BitVec.ofNat 64 104).toNat,224⟩
    rw [start]
    exact ⟨slotRegion_disjoint stack (by decide) (by decide) (.inl (by decide)),
      slotRegion_disjoint stack (by decide) (by decide) (.inr (by decide))⟩
  have argsT := args.of_frame stack finalFrame protects
    (agrees.read (n := 64) (r := 12) (by simp [componentsU,repMovsqEffect_components]))
    (agrees.read (n := 64) (r := 15) (by simp [componentsU,repMovsqEffect_components]))
  have spT : stackPtr t = base :=
    (agrees.read (n := 64) (r := 4) (by simp [componentsU,repMovsqEffect_components])).trans rsp
  have packed := packed_bytes effectU (by
    rw [rspS]; exact readable 8 80 (by decide) (by decide))
    (by rw [rspS]; exact uReadable 104 80 (by decide) (by decide))
  rw [rspS] at packed
  have moved (i : Nat) (hi : i < 80) : t.external[base + 248 + BitVec.ofNat 64 i]? =
      s.external[base + 8 + BitVec.ofNat 64 i]? := by
    have step := copied i hi
    rw [outputU, inputU] at step
    exact step.trans (packed i hi)
  have lengthU : u.external[base + BitVec.ofNat 64 247]? = some 0 := by
    have bytes := Bytes.of_memLoad (n := 8) (uReadable 247 1 (by decide) (by decide)).mem
    have word : memLoad u.external (base + BitVec.ofNat 64 247) 8 = 0 :=
      stores.2.2.2.2.1
    rw [word] at bytes
    simpa only [BitVec.add_zero, show storedByte (0 : BitVec 8) 0 = 0 from rfl]
      using bytes 0 (by decide)
  have lengthT : t.external[base + 247]? = some 0 := by
    have same := Crypto.Compat.ram_byte_unchanged effectT.agrees (base + BitVec.ofNat 64 247) (by
      intro c hc ha
      simp only [repMovsqEffect_components, countU, outputU, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      all_goals try exact ha.elim
      obtain ⟨j, hj, eq⟩ := ha
      exact OffsetsApart.ne (c₁ := 247) (len₁ := 1) (c₂ := 248) (len₂ := 80)
        (by unfold OffsetsApart; decide +kernel) (base)
        (i := 0) (by decide) hj (by decide) (by simpa using eq))
    simpa only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using same.trans lengthU
  have loc : base + BitVec.ofNat 64 104 = slot initial 272 := address 104 (by decide)
  refine ⟨u,t,runU,trace.mono ?_,readyU,runningU.loaded,repPre,countU,inputU.trans loc,
    outputU.trans (address 248 (by decide)),runT,runningT,argsT,spT,effectT.rip,?_⟩
  · rintro a ⟨w,member,hit⟩
    obtain ⟨r,hr,within⟩ := footprintU w.component
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w,member,rfl⟩))) a hit
    cases Vector.mem_singleton.mp hr
    simpa only [written,loc,slotRegion] using within
  rw [← show base + BitVec.ofNat 64 184 = slot initial 192 from address 184 (by decide)]
  apply hmac_of_chaining_bytes (p := base + 8)
  · rw [show base + 8 = slot initial 368 from address 8 (by decide)]
    exact digests.inner
  · rw [BitVec.add_assoc, show (8 : BitVec 64) + 32 = 40 from rfl, show base + 40 = slot initial 336 from address 40 (by decide)]
    exact digests.innerCount
  · rw [BitVec.add_assoc, show (8 : BitVec 64) + 40 = 48 from rfl, show base + 48 = slot initial 328 from address 48 (by decide)]
    exact digests.outer
  · rw [BitVec.add_assoc, show (8 : BitVec 64) + 72 = 80 from rfl, show base + 80 = slot initial 296 from address 80 (by decide)]
    exact digests.outerCount
  · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using moved
  · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using lengthT

theorem assembleHmac [bindings : Bindings] {initial s : RamState} {key : ByteArray}
    (stack : Stack.Valid initial 2648) (avoid : (Stack.region initial 2648).Avoids
      (fun a => InProgram a ∨ InPageTables a))
    (outside : ¬ InProgram (returnBoundary initial).rip) (stride : UnitStringStride bindings)
    (running : Running initial s) (args : Arguments initial s) (rsp : stackPtr s = slot initial 376)
    (rip : s.RIP = 0x2000134e) (digests : PadDigests initial s key) :
    ∃ t, Running initial t ∧ Arguments initial t ∧ stackPtr t = slot initial 376 ∧
      t.RIP = 0x200013e4 ∧ HmacAt t (slot initial 192) key ByteArray.empty := by
  obtain ⟨_,t,_,_,_,_,_,_,_,_,_,post⟩ := assembleHmacObserved stack avoid outside stride _
    (_root_.Crypto.BlockRow.ignore _).checked running args rsp rip digests
  exact ⟨t,post⟩

end Hkdf.Proofs.ExpandFromPrk
