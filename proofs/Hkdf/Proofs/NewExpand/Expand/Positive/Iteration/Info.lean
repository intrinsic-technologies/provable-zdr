import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Compression
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Dispatch
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Exit
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Footprint
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Short

set_option autoImplicit false

namespace Hkdf.Proofs.NewExpand.Expand.Info

open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- Execute one iteration of the descriptor loop, preserving the saved output
and table-end words across either the buffered or compressed SHA-256 path. -/
theorem absorbSliceWith [Bindings] (P : RamState → Prop) {entry s : RamState} {boundary : ReturnBoundary} {length : Nat}
    {key previous info : ByteArray} {ptr address : BitVec 64}
    (pre : SlicePre entry boundary key info ptr address length)
    (saved : SavedFrame entry s boundary length) (cursor : s.regValue .r13 = address)
    (memcpy : s.regValue .r12 = 0x2000dd60) (active : HmacAt s (stackPtr s + 272) key previous)
    (decode : ∃ n u, Advances boundary n s u ∧ SavedFrame entry u boundary length ∧
      u.RIP = updatePc (previous.size % 64) info.size ∧ u.regValue .rbx = ptr ∧
      u.regValue .rbp = BitVec.ofNat 64 info.size ∧ u.regValue .r14 = BitVec.ofNat 64 (previous.size % 64) ∧
      u.regValue .rdx = BitVec.ofNat 64 (64 - previous.size % 64) ∧
      u.regValue .r15 = BitVec.ofNat 64 info.size - BitVec.ofNat 64 (64 - previous.size % 64) ∧
      AgreesExcept decodeComponents s u ∧ P u)
    (update : ∀ {u : RamState}, P u → SavedFrame entry u boundary length → HmacAt u (stackPtr u + 272) key previous →
      u.RIP = updatePc (previous.size % 64) info.size → u.regValue .rbx = ptr →
      u.regValue .rbp = BitVec.ofNat 64 info.size → u.regValue .r14 = BitVec.ofNat 64 (previous.size % 64) →
      u.regValue .rdx = BitVec.ofNat 64 (64 - previous.size % 64) →
      u.regValue .r15 = BitVec.ofNat 64 info.size - BitVec.ofNat 64 (64 - previous.size % 64) →
      u.regValue .r12 = 0x2000dd60 →
      ∃ m v, Advances boundary m u v ∧ SavedFrame entry v boundary length ∧
      v.RIP = (if (previous.size % 64) + info.size < 64 then 0x2000f70f else 0x2000f7de) ∧
      HmacAt v (stackPtr v + 272) key (previous ++ info) ∧
      v.regValue .r12 = u.regValue .r12 ∧ v.regValue .r13 = u.regValue .r13 ∧
      MemoryWriteFrame u v (longRegions u) ∧ P v)
    (advance : ∀ {v : RamState}, P v → SavedFrame entry v boundary length →
      v.RIP = (if previous.size % 64 + info.size < 64 then 0x2000f70f else 0x2000f7de) →
      ∃ k t, Advances boundary k v t ∧ SavedFrame entry t boundary length ∧
        t.RIP = (if v.regValue .r13 + 16 = slot v 440 then 0x2000f8a0 else 0x2000f721) ∧
        t.regValue .r13 = v.regValue .r13 + 16 ∧ AgreesExcept [.reg 13,.flags,.rip] v t ∧
        t.external = v.external ∧ P t) :
    ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
      t.RIP = (if address + 16 = slot s 440 then 0x2000f8a0 else 0x2000f721) ∧
      HmacAt t (stackPtr t + 272) key (previous ++ info) ∧
      t.regValue .r12 = s.regValue .r12 ∧ t.regValue .r13 = address + 16 ∧
      slot t 432 = slot s 432 ∧ slot t 440 = slot s 440 ∧
      MemoryWriteFrame s t (longRegions s) ∧ P t := by
  obtain ⟨n, u, decodeRun, savedU, pcU, src, len, idx, room, rest, decoded, atU⟩ := decode
  have spU : stackPtr u = stackPtr s := savedU.sp.trans saved.sp.symm
  have memU : u.external = s.external := decoded.external (by simp [decodeComponents, Component.Covers])
  have activeU : HmacAt u (stackPtr u + 272) key previous :=
    active.of_copy (fun i _ ↦ by rw [spU, memU])
  have copyPtr : u.regValue .r12 = s.regValue .r12 := decoded.read (n := 64) (r := 12) (by decide)
  have cursorU : u.regValue .r13 = address := (decoded.read (n := 64) (r := 13) (by decide)).trans cursor
  have boundU := workBounds pre.call.stack savedU
  obtain ⟨m, v, bodyRun, savedV, pcV, activeV, copyV, cursorV, bodyFrame, atV⟩ :=
    update atU savedU activeU pcU src len idx room rest (copyPtr.trans memcpy)
  have spV : stackPtr v = stackPtr u := savedV.sp.trans savedU.sp.symm
  have keepBody (off : Nat) (lo : 376 ≤ off) (hi : off + 8 ≤ 544) :
      slot v (BitVec.ofNat 64 off) = slot u (BitVec.ofNat 64 off) := by
    change memLoad v.external (stackPtr v + _) 64 = memLoad u.external (stackPtr u + _) 64
    rw [spV]
    exact agrees_memLoad (localAgrees boundU bodyFrame (keep := off) (size := 8)
      (by decide) (by decide) hi (.inr lo))
  have slotsU (off : BitVec 64) : slot u off = slot s off := by
    change memLoad u.external (stackPtr u + off) 64 = memLoad s.external (stackPtr s + off) 64
    rw [spU, memU]
  obtain ⟨k, t, exitRun, savedT, pcT, nextCursor, exitAg, exitMem, atT⟩ := advance atV savedV pcV
  have spT : stackPtr t = stackPtr v := savedT.sp.trans savedV.sp.symm
  have slotT (off : Nat) (lo : 376 ≤ off) (hi : off + 8 ≤ 544) :
      slot t (BitVec.ofNat 64 off) = slot s (BitVec.ofNat 64 off) := by
    change memLoad t.external (stackPtr t + _) 64 = _
    rw [spT, exitMem]
    exact (keepBody off lo hi).trans (slotsU _)
  refine ⟨_, t, (decodeRun.trans bodyRun).trans exitRun, savedT, ?_,
    activeV.of_copy (fun i _ ↦ by rw [spT, exitMem]),
    (exitAg.read (n := 64) (r := 12) (by decide)).trans (copyV.trans copyPtr),
    by rw [nextCursor, cursorV, cursorU], slotT 432 (by decide) (by decide),
    slotT 440 (by decide) (by decide), ?_, atT⟩
  · have position : v.regValue .r13 = address := cursorV.trans cursorU
    have sentinel : slot v 440 = slot s 440 := (keepBody 440 (by decide) (by decide)).trans (slotsU 440)
    rw [position, sentinel] at pcT
    exact pcT
  · intro a outside
    rw [exitMem, bodyFrame a (by simpa only [longRegions, spU] using outside), memU]

theorem absorbSlice [Bindings] {entry s : RamState} {boundary : ReturnBoundary} {length : Nat}
    {key previous info : ByteArray} {ptr address : BitVec 64}
    (pre : SlicePre entry boundary key info ptr address length) (pos : 0 < length) (limit : length ≤ 8160)
    (saved : SavedFrame entry s boundary length) (pc : s.RIP = 0x2000f721)
    (cursor : s.regValue .r13 = address) (memcpy : s.regValue .r12 = 0x2000dd60)
    (active : HmacAt s (stackPtr s + 272) key previous) :
    ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
      t.RIP = (if address + 16 = slot s 440 then 0x2000f8a0 else 0x2000f721) ∧
      HmacAt t (stackPtr t + 272) key (previous ++ info) ∧
      t.regValue .r12 = s.regValue .r12 ∧ t.regValue .r13 = address + 16 ∧
      slot t 432 = slot s 432 ∧ slot t 440 = slot s 440 ∧
      MemoryWriteFrame s t (longRegions s) := by
  obtain ⟨n,t,steps,sv,ip,hash,copy,cursorT,out,stop,frame,_⟩ := absorbSliceWith (fun _ => True)
    pre saved cursor memcpy active (by
      obtain ⟨n,u,steps,sv,ip,ptr,len,idx,room,rest,frame⟩ := selectUpdate pre pos limit saved pc cursor active
      exact ⟨n,u,steps,sv,ip,ptr,len,idx,room,rest,frame,trivial⟩) (by
    intro u _ savedU activeU pcU src len idx room rest target
    have boundU := workBounds pre.call.stack savedU
    by_cases short : (previous.size % 64) + info.size < 64
    · have select : info.size < 64 - (previous.size % 64) := by omega
      obtain ⟨m, v, run, sv, pcV, hmac, copy, cursor, _, frame⟩ := Short.absorb pre savedU pos limit
        (by simpa only [updatePc, ite_eq_left select] using pcU) activeU src len idx
        target short
      exact ⟨m, v, run, sv, by simpa only [ite_eq_left short] using pcV, hmac, copy, cursor,
        shortFootprint boundU short frame,trivial⟩
    · have fits : 64 - (previous.size % 64) ≤ info.size := by omega
      have remEq : u.regValue .r15 = BitVec.ofNat 64 (info.size - (64 - (previous.size % 64))) := by
        rw [rest, ← BitVec.ofNat_sub_ofNat_of_le info.size (64 - (previous.size % 64)) (by omega) fits]
      have start : u.RIP = if (previous.size % 64) = 0 then 0x2000f7f5 else 0x2000f74b := by
        simpa only [updatePc, ite_eq_right (Nat.not_lt.mpr fits)] using pcU
      obtain ⟨v, sv, ⟨m, run⟩, pcV, copy, cursor, frame, hmac⟩ := longInput pre pos limit savedU activeU
        start src len idx room
        remEq fits target
      exact ⟨m, v, run, sv, by simpa only [ite_eq_right short] using pcV, hmac, copy, cursor, frame,trivial⟩) (by
    intro v _ savedV pcV
    obtain ⟨k,t,steps,sv,ip,pos,kept,mem⟩ := advanceDescriptor pre.toBodyPre pos limit savedV
      (decide (previous.size % 64 + info.size < 64)) (by simpa only [decide_eq_true_eq] using pcV)
    exact ⟨k,t,steps,sv,ip,pos,kept,mem,trivial⟩)
  exact ⟨n,t,steps,sv,ip,hash,copy,cursorT,out,stop,frame⟩

end Hkdf.Proofs.NewExpand.Expand.Info
