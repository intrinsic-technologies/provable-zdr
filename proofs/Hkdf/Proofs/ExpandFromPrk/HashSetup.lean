import Hkdf.Proofs.ExpandFromPrk.InnerHash
import Hkdf.Proofs.ExpandFromPrk.OuterHash
import Hkdf.Proofs.ExpandFromPrk.Compress
import Hkdf.Proofs.Common.SHA256.InitialWords
import Hkdf.Proofs.Common.EffectCompose.Memory

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.StackSlots
open Hkdf.Proofs.Common.SHA256 Hkdf.Proofs.Common.SHA256.InitialWords
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

def padIV (s : RamState) : Prop :=
  s.regValue .r13 = 0x5be0cd191f83d9ab ∧ s.regValue .rbp = 0x9b05688c510e527f ∧
  s.regValue .rbx = 0xa54ff53a3c6ef372 ∧ s.regValue .r14 = 0xbb67ae856a09e667

private def hashStart (outer : Bool) : BitVec 64 := if outer then 0x2000131a else 0x2000129a
private def setupEnd (outer : Bool) : BitVec 64 := if outer then 0x20001349 else 0x200012e5
private def hashStackOffset (outer : Bool) : Nat := if outer then 48 else 8
private def stores (outer : Bool) : List Nat := if outer then [72,64,56,48,80] else [32,24,16,8,40]
private def prepareHash (outer : Bool) (s : RamState) : Effect := if outer then outerEffect s else innerEffect s

theorem hashSetupRunObserved [Bindings] {initial s : RamState} (outer : Bool)
    (stack : Stack.Valid initial 2648) (avoid : (Stack.region initial 2648).Avoids
      (fun a => InProgram a ∨ InPageTables a))
    (running : Running initial s) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rsp : stackPtr s = slot initial 376) (pc : s.RIP = hashStart outer)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode (if outer then outerRows else innerRows)) :
    ∃ t, Advances (returnBoundary initial) (if outer then 8 else 12) s t ∧ ReadyToStep t ∧ (prepareHash outer s).Holds s t ∧
      _root_.Crypto.StoreTrace decode (returnBoundary initial) s (if outer then 8 else 12)
        (_root_.Crypto.WritesByte (prepareHash outer s).writes) := by
  have address (i : Nat) (hi : i ≤ 376) : rspOf s + BitVec.ofNat 64 i = slot initial (376 - i) := by
    change stackPtr s + _ = _
    rw [rsp]
    exact slot_add initial hi
  have within {i : Nat} (hi : i ∈ stores outer) : i + 8 ≤ 376 := by
    cases outer <;> simp only [stores, Bool.false_eq_true, ite_false, ite_true,
      List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
  have writable (i : Nat) (hi : i ∈ stores outer) : MemWritable s (rspOf s + BitVec.ofNat 64 i) 8 := by
    have bound := within hi
    rw [address _ (by omega)]
    apply stack_writable8 stack avoid running.allocated (by omega)
    cases outer <;> simp [stores] at hi <;> omega
  have apart (i : Nat) (hi : i ∈ stores outer) : RangeApart (rspOf s + BitVec.ofNat 64 i) 8
      (hashStart outer) (if outer then 47 else 75) := by
    have bound := within hi
    rw [address _ (by omega)]
    cases outer
    · exact stack_codeApart stack (fun a ha hp => avoid a ha (.inl hp)) (offset := 376-i)
        (codeOffset := 0x129a) (by omega) (by omega) (by decide)
    · exact stack_codeApart stack (fun a ha hp => avoid a ha (.inl hp)) (offset := 376-i)
        (codeOffset := 0x131a) (by omega) (by omega) (by decide)
  cases outer
  · have pre : InnerPre s := by
      refine ⟨pc, fun j hj => (iv_loaded running.loaded j hj).1, writable, apart, ?_⟩
      intro m v i hi j hj
      have bound := within hi
      apply memLoad_memStore_of_rangeApart
      rw [address i (by omega)]
      intro k hk l hl eq
      apply avoid _ (stackRegion_contains_sub stack.2.2.1 (offset := 376-i) (len := 8)
        (by omega) (by omega) ⟨k,hk,rfl⟩) (.inl ?_)
      rw [eq]
      exact inner_rodata_program hj hl
    obtain ⟨t,run,ready,_,effect,trace⟩ := inner_stage_run_checked (returnBoundary initial) outside decode registered s
      (supportedMachine_readyToStep running.machine) (innerCode running.loaded) pre
    exact ⟨t,run,ready,effect,trace⟩
  · obtain ⟨t,run,ready,_,effect,trace⟩ := outer_stage_run_checked (returnBoundary initial) outside decode registered s
      (supportedMachine_readyToStep running.machine) (outerCode running.loaded) ⟨pc,writable,apart⟩
    exact ⟨t,run,ready,effect,trace⟩

private theorem setup_components (outer : Bool) (s : RamState) :
    (prepareHash outer s).components =
      (if outer then [] else [.reg 13,.reg 5,.reg 3,.reg 14]) ++
      ([24,16,8,0,32] : List Nat).map (fun i =>
        .mem (rspOf s + BitVec.ofNat 64 (hashStackOffset outer) + BitVec.ofNat 64 i) 8) ++
      [.reg 7,.reg 6,.reg 2,.rip] := by
  cases outer <;> simp [prepareHash,innerEffect,outerEffect,hashStackOffset,Effect.components,
    Write.component,Operand.component,BitVec.add_assoc,BitVec.reduceAdd]

private theorem setup_writes {initial s : RamState} (outer : Bool)
    (stack : Stack.Valid initial 2648) (rsp : stackPtr s = slot initial 376) :
    WritesWithin (prepareHash outer s).components #v[slotRegion initial (hashOffset outer) 40] := by
  intro c hc a cover
  rw [setup_components] at hc
  simp only [List.mem_append, List.mem_map] at hc
  rcases hc with (member | ⟨i,hi,rfl⟩) | member
  · cases outer <;> simp at member
    rcases member with rfl | rfl | rfl | rfl <;> exact cover.elim
  · obtain ⟨j,hj,rfl⟩ := cover
    have base : rspOf s + BitVec.ofNat 64 (hashStackOffset outer) = slot initial (hashOffset outer) := by
      change stackPtr s + _ = _
      rw [rsp]
      cases outer <;> exact slot_add initial (by decide)
    rw [base]
    refine ⟨_, Vector.mem_singleton_self _, ?_⟩
    have bound := slotBound stack (offset := hashOffset outer) (size := 40)
      (by cases outer <;> decide) (by cases outer <;> decide)
    change (slot initial (hashOffset outer)).toNat ≤ _ ∧ _ < (slot initial (hashOffset outer)).toNat + 40
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    constructor <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact cover.elim

theorem setupHashObserved [Bindings] {initial s : RamState} (outer : Bool)
    (stack : Stack.Valid initial 2648) (avoid : (Stack.region initial 2648).Avoids
      (fun a => InProgram a ∨ InPageTables a))
    (running : Running initial s) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rsp : stackPtr s = slot initial 376) (pc : s.RIP = hashStart outer) (iv : outer = true → padIV s)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode (if outer then outerRows else innerRows)) :
    ∃ t, Advances (returnBoundary initial) (if outer then 8 else 12) s t ∧
      _root_.Crypto.StoreTrace decode (returnBoundary initial) s (if outer then 8 else 12)
        (fun a => (slotRegion initial (hashOffset outer) 40).Contains a.toNat) ∧ Running initial t ∧ stackPtr t = slot initial 376 ∧ t.RIP = setupEnd outer ∧
      t.regValue .rdi = slot initial (hashOffset outer) ∧ t.regValue .rsi = slot initial 192 ∧
      t.regValue .rdx = 1 ∧ HashStateAt t (slot initial (hashOffset outer)) initialHash ∧
      loadBytes t.external (slot initial (hashOffset outer) + 32) 8 = .ok 1 ∧ padIV t ∧
      t.regValue .r12 = s.regValue .r12 ∧ t.regValue .r15 = s.regValue .r15 ∧
      MemoryWriteFrame s t #v[slotRegion initial (hashOffset outer) 40] := by
  obtain ⟨t,exec,ready,effect,trace⟩ := hashSetupRunObserved outer stack avoid running outside rsp pc decode registered
  have writes := setup_writes outer stack rsp
  have preserve (r : BitVec 5) (missing : .reg r ∉ (prepareHash outer s).components) :=
    effect.agrees.read (n := 64) (r := r) missing
  have base : rspOf s + BitVec.ofNat 64 (hashStackOffset outer) = slot initial (hashOffset outer) := by
    change stackPtr s + _ = _
    rw [rsp]
    cases outer <;> exact slot_add initial (by decide)
  have src : rspOf s + 184 = slot initial 192 := by
    change stackPtr s + _ = _
    rw [rsp]
    exact slot_add initial (offset := 376) (delta := 184) (by decide)
  have runT := running.of_agrees exec ready effect.agrees (by
    intro c hc a ha
    obtain ⟨r,hr,inside⟩ := writes c hc a ha
    have hr' := Vector.mem_singleton.mp hr
    subst r
    exact ⟨_, Vector.mem_singleton_self _, slotRegion_within stack
      (by cases outer <;> decide) (by cases outer <;> decide) inside⟩)
    (stack_avoids avoid) (by cases outer <;> simp [setup_components])
  have spT : stackPtr t = slot initial 376 := (preserve 4 (by cases outer <;> simp [setup_components])).trans rsp
  have read : MemReadable t (rspOf s + BitVec.ofNat 64 (hashStackOffset outer)) 40 := by
    rw [base]
    exact stack_readable stack runT.allocated (by cases outer <;> decide) (by cases outer <;> decide)
  refine ⟨t,exec,trace.mono ?_,runT,spT,?_,?_⟩
  · rintro a ⟨w,member,hit⟩
    obtain ⟨r,hr,bound⟩ := writes w.component (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w,member,rfl⟩))) a hit
    cases Vector.mem_singleton.mp hr
    exact bound
  · cases outer <;> exact effect.rip
  have frame := effect.agrees.memoryWriteFrame writes
  have r12 := preserve 12 (by cases outer <;> simp [setup_components])
  have r15 := preserve 15 (by cases outer <;> simp [setup_components])
  rw [← base, ← src]
  cases outer
  · change (innerEffect s).Holds s t at effect
    obtain ⟨r13,rbp,rbx,r14,w3,w2,w1,w0,count,dest,source,one⟩ := effect.writes
    have word (j : Nat) (hi : j < 4) := (iv_loaded running.loaded j hi).2
    have v0 := word 0 (by decide)
    have v1 := word 1 (by decide)
    have v2 := word 2 (by decide)
    have v3 := word 3 (by decide)
    simp only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceMul,
      BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.add_zero] at v0 v1 v2 v3
    change MemReadable t (rspOf s + 8) 40 at read
    obtain ⟨hash, blocks⟩ := hash_and_count_of_words read (w0.trans v0)
      (by rw [BitVec.add_assoc, show (8 : BitVec 64) + 8 = 16 by decide]; exact w1.trans v1)
      (by rw [BitVec.add_assoc, show (8 : BitVec 64) + 16 = 24 by decide]; exact w2.trans v2)
      (by rw [BitVec.add_assoc, show (8 : BitVec 64) + 24 = 32 by decide]; exact w3.trans v3)
      (by rw [BitVec.add_assoc, show (8 : BitVec 64) + 32 = 40 by decide]; exact count)
    exact ⟨dest, source, one, hash, blocks, ⟨r13.trans v3,rbp.trans v2,rbx.trans v1,r14.trans v0⟩,r12,r15,frame⟩
  · obtain ⟨v3,v2,v1,v0⟩ := iv rfl
    change (outerEffect s).Holds s t at effect
    obtain ⟨w3,w2,w1,w0,count,dest,source,one⟩ := effect.writes
    change MemReadable t (rspOf s + 48) 40 at read
    obtain ⟨hash, blocks⟩ := hash_and_count_of_words read (w0.trans v0)
      (by rw [BitVec.add_assoc, show (48 : BitVec 64) + 8 = 56 by decide]; exact w1.trans v1)
      (by rw [BitVec.add_assoc, show (48 : BitVec 64) + 16 = 64 by decide]; exact w2.trans v2)
      (by rw [BitVec.add_assoc, show (48 : BitVec 64) + 24 = 72 by decide]; exact w3.trans v3)
      (by rw [BitVec.add_assoc, show (48 : BitVec 64) + 32 = 80 by decide]; exact count)
    exact ⟨dest, source, one, hash, blocks,
      ⟨(preserve 13 (by simp [setup_components])).trans v3, (preserve 5 (by simp [setup_components])).trans v2,
        (preserve 3 (by simp [setup_components])).trans v1, (preserve 14 (by simp [setup_components])).trans v0⟩,
      r12,r15,frame⟩

end Hkdf.Proofs.ExpandFromPrk
