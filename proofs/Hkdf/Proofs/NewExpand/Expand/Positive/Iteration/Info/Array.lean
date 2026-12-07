import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info
import Hkdf.Proofs.Common.Inputs

set_option autoImplicit false

namespace Hkdf.Proofs.NewExpand.Expand.Info

open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- One iteration of the descriptor loop with an additional property transported to its selected successor. -/
def SliceRun [Bindings] (P : RamState → Prop) (entry : RamState) (boundary : ReturnBoundary)
    (key : ByteArray) (length : Nat) (ptr address : BitVec 64) (info : ByteArray) : Prop :=
  ∀ {s : RamState} {previous : ByteArray},
    SlicePre entry boundary key info ptr address length → 0 < length → length ≤ 8160 →
    SavedFrame entry s boundary length → s.RIP = 0x2000f721 →
    s.regValue .r13 = address → s.regValue .r12 = 0x2000dd60 →
    HmacAt s (stackPtr s + 272) key previous → P s →
    ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
      t.RIP = (if address + 16 = slot s 440 then 0x2000f8a0 else 0x2000f721) ∧
      HmacAt t (stackPtr t + 272) key (previous ++ info) ∧
      t.regValue .r12 = s.regValue .r12 ∧ t.regValue .r13 = address + 16 ∧
      slot t 432 = slot s 432 ∧ slot t 440 = slot s 440 ∧
      MemoryWriteFrame s t (longRegions s) ∧ P t

/-- Fold the machine loop over all descriptors in order, including an empty
table. Every iteration carries the buffered suffix of the preceding slices. -/
theorem absorbArrayWith [Bindings] (P : RamState → Prop) {entry s : RamState} {boundary : ReturnBoundary} {length : Nat}
    {key previous : ByteArray} {inputs : Array Input}
    (pre : ArrayPre entry boundary key inputs length) (pos : 0 < length) (limit : length ≤ 8160)
    (saved : SavedFrame entry s boundary length) (pc : s.RIP = 0x2000f6c3)
    (count : slot s 248 = entry.regValue .rdx) (table : slot s 232 = entry.regValue .rsi)
    (tableEnd : slot s 440 = entry.regValue .rsi + BitVec.ofNat 64 (16 * inputs.size))
    (memcpy : s.regValue .r12 = 0x2000dd60) (active : HmacAt s (stackPtr s + 272) key previous)
    (start : ∀ t, Advances boundary (if slot s 248 = 0 then 3 else 5) s t →
      (∃ u, Advances boundary 3 s u ∧ stackPtr u = stackPtr s ∧
        u.RIP = (if slot s 248 = 0 then 0x2000f8a0 else 0x2000f6da)) → P t)
    (slice : ∀ i : Fin inputs.size, SliceRun P entry boundary key length inputs[i].address
      (entry.regValue .rsi + BitVec.ofNat 64 (16*i.val)) inputs[i].bytes) :
    ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧ t.RIP = 0x2000f8a0 ∧
      HmacAt t (stackPtr t + 272) key (previous ++ concatenation inputs) ∧
      t.regValue .r12 = s.regValue .r12 ∧ slot t 432 = s.regValue .r15 ∧
      MemoryWriteFrame s t (regions (stackPtr s)) ∧ P t := by
  obtain ⟨h,runH,savedH,pcH,cursorH,outH,activeH,head,middle⟩ :=
    startDescriptorsObserved pre.toBodyPre pos limit saved pc table active
  have countNat : (slot s 248).toNat = inputs.size := (congrArg BitVec.toNat count).trans pre.count
  have zero : slot s 248 = 0 ↔ inputs.size = 0 := by
    rw [← countNat]
    exact ⟨fun h => h ▸ rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have spH : stackPtr h = stackPtr s := savedH.sp.trans saved.sp.symm
  have endH : slot h 440 = slot s 440 := by
    change memLoad h.external (stackPtr h + 440) 64 = memLoad s.external (stackPtr s + 440) 64
    rw [spH]
    exact agrees_memLoad ((headWrites s).agrees head (off := 440) (len := 8)
      (by decide) (by decide) (by decide))
  have copyH : h.regValue .r12 = s.regValue .r12 := head.read (n := 64) (r := 12) (by simp [headComponents])
  have frameH := headFrame (workBounds pre.call.stack saved).2 head
  let cursor (i : Nat) := entry.regValue .rsi + BitVec.ofNat 64 (16 * i)
  have walk (i : Nat) (within : i ≤ inputs.size) :
      ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
        t.RIP = (if i = inputs.size then 0x2000f8a0 else 0x2000f721) ∧
        (i < inputs.size → t.regValue .r13 = cursor i) ∧
        HmacAt t (stackPtr t + 272) key (previous ++ prefixConcatenation inputs i) ∧
        t.regValue .r12 = s.regValue .r12 ∧ slot t 432 = s.regValue .r15 ∧ slot t 440 = cursor inputs.size ∧
        MemoryWriteFrame s t (regions (stackPtr s)) ∧ P t := by
    induction i with
    | zero =>
      refine ⟨_,h,runH,savedH,?_,?_,?_,copyH,outH,endH.trans tableEnd,frameH,start h runH middle⟩
      · simpa only [zero, eq_comm (a := 0) (b := inputs.size)] using pcH
      · intro nonempty
        simpa [cursor] using cursorH (fun z => (Nat.ne_of_gt nonempty) (zero.mp z))
      · simpa only [prefixConcatenation_zero, ByteArray.append_empty] using activeH
    | succ i ih =>
      have hi : i < inputs.size := within
      obtain ⟨j,u,runU,savedU,pcU,cursorU,activeU,copyU,destU,endU,frameU,atU⟩ := ih (Nat.le_of_lt hi)
      have desc := pre.slice pos limit ⟨i, hi⟩
      obtain ⟨k,t,runT,savedT,pcT,activeT,copyT,cursorT,destT,endT,frameT,atT⟩ :=
        slice ⟨i,hi⟩ desc pos limit savedU (by simpa only [ite_eq_right (Nat.ne_of_lt hi)] using pcU)
          (cursorU hi) (copyU.trans memcpy) activeU atU
      have next : cursor i + 16 = cursor (i + 1) := by
        simp only [cursor, Nat.mul_succ, BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc]
      have tableBound : (entry.regValue .rsi).toNat + 16 * inputs.size < 2^32 :=
        pre.tableBound pos limit (by omega)
      have atEnd : cursor (i+1) = cursor inputs.size ↔ i+1 = inputs.size := by
        refine ⟨fun h => ?_, fun h => congrArg cursor h⟩
        change _ + BitVec.ofNat 64 (16 * (i+1)) = _ + BitVec.ofNat 64 (16 * inputs.size) at h
        have words := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp h)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * (i+1) < 2^64 by omega),
          Nat.mod_eq_of_lt (show 16 * inputs.size < 2^64 by omega)] at words
        omega
      have spU : stackPtr u = stackPtr s := savedU.sp.trans saved.sp.symm
      refine ⟨_, t, runU.trans runT, savedT, ?_, fun _ => cursorT.trans next, ?_,
        copyT.trans copyU, destT.trans destU, endT.trans endU,
        memoryWriteFrame_trans frameU (by simpa only [spU] using coreFrame frameT),atT⟩
      · change t.RIP = (if cursor i + 16 = slot u 440 then _ else _) at pcT
        simpa only [next, endU, atEnd] using pcT
      · change HmacAt t (stackPtr t + 272) key ((previous ++ prefixConcatenation inputs i) ++ inputs[i].bytes) at activeT
        simpa only [prefixConcatenation_succ inputs i hi, ByteArray.append_assoc] using activeT
  obtain ⟨k,t,runT,savedT,pcT,_,activeT,copyT,destT,_,frameT,atT⟩ := walk inputs.size (Nat.le_refl _)
  exact ⟨k,t,runT,savedT,by simpa using pcT,by simpa only [prefixConcatenation_size] using activeT,copyT,destT,frameT,atT⟩

theorem absorbArray [Bindings] {entry s : RamState} {boundary : ReturnBoundary} {length : Nat}
    {key previous : ByteArray} {inputs : Array Input}
    (pre : ArrayPre entry boundary key inputs length) (pos : 0 < length) (limit : length ≤ 8160)
    (saved : SavedFrame entry s boundary length) (pc : s.RIP = 0x2000f6c3)
    (count : slot s 248 = entry.regValue .rdx) (table : slot s 232 = entry.regValue .rsi)
    (tableEnd : slot s 440 = entry.regValue .rsi + BitVec.ofNat 64 (16 * inputs.size))
    (memcpy : s.regValue .r12 = 0x2000dd60) (active : HmacAt s (stackPtr s + 272) key previous) :
    ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧ t.RIP = 0x2000f8a0 ∧
      HmacAt t (stackPtr t + 272) key (previous ++ concatenation inputs) ∧
      t.regValue .r12 = s.regValue .r12 ∧ slot t 432 = s.regValue .r15 ∧
      MemoryWriteFrame s t (regions (stackPtr s)) := by
  have slice (i : Fin inputs.size) : SliceRun (fun _ => True) entry boundary key length inputs[i].address
      (entry.regValue .rsi + BitVec.ofNat 64 (16*i.val)) inputs[i].bytes := by
    intro u prev desc pos bound sv ip cursor copy hash _
    obtain ⟨n,t,steps,sv,ip,hash,copy,cursor,out,stop,frame⟩ := absorbSlice desc pos bound sv ip cursor copy hash
    exact ⟨n,t,steps,sv,ip,hash,copy,cursor,out,stop,frame,trivial⟩
  obtain ⟨n,t,run,sv,ip,hash,copy,out,frame,_⟩ := absorbArrayWith (fun _ => True) pre pos limit saved pc count
    table tableEnd memcpy active (fun _ _ _ => trivial) slice
  exact ⟨n,t,run,sv,ip,hash,copy,out,frame⟩

end Hkdf.Proofs.NewExpand.Expand.Info
