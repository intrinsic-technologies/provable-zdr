import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Array
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandCursor
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandDescriptorRead
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandLongSlice
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandShortSlice

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common Common.Machine NewExpand NewExpand.Expand NewExpand.Expand.Info Spec Spec.Gate
attribute [local instance] bodyBindings

/-- One descriptor loop iteration, including decode, buffered or bulk update, and the cursor branch. -/
theorem sliceRun {e : Edge} {h ret state initial args c key ptr address length} {info : ByteArray}
    (view : EntryView e.after initial) (facts : CallFacts .expand args view h ret state)
    (caller : stackPtr c = stackPtr initial - 384)
    (recordWatch : ∀ j < 16, view.watch (address+BitVec.ofNat 64 j))
    (dataWatch : ∀ j < info.size, view.watch (ptr+BitVec.ofNat 64 j)) :
    SliceRun (fun t => ∃ j, Covered view j t) c (returnBoundary initial) key length ptr address info := by
  rintro s previous pre pos limit saved pc cursor memcpy active ⟨tick,start⟩
  have depthOf {u : RamState} (sv : SavedFrame c u (returnBoundary initial) length) :
      stackPtr u = stackPtr initial-920 := by
    rw [show stackPtr u = stackPtr c-536 from sv.sp,caller,BitVec.sub_sub]; rfl
  apply absorbSliceWith (fun t => ∃ j, Covered view j t) pre saved cursor memcpy active
  · obtain ⟨n,u,steps,atU,sv,ip,ptr,len,idx,room,rest,frame⟩ :=
      selectDescriptor view facts start pre pos limit saved pc cursor active (depthOf saved) recordWatch
    exact ⟨n,u,steps,sv,ip,ptr,len,idx,room,rest,frame,atU⟩
  · rintro u ⟨j,step⟩ savedU activeU pcU src len idx room rest target
    have depth := depthOf savedU
    have boundU := workBounds pre.call.stack savedU
    by_cases short : (previous.size % 64) + info.size < 64
    · have select : info.size < 64 - (previous.size % 64) := by omega
      obtain ⟨m, v, run, atV, sv, pcV, hmac, copy, cursor, _, frame⟩ := bufferedSlice view facts step
        (by simpa only [updatePc, ite_eq_left select] using pcU) depth pre savedU pos limit activeU src len idx target short dataWatch
      exact ⟨m, v, run, sv, by simpa only [ite_eq_left short] using pcV, hmac, copy, cursor,
        shortFootprint boundU short frame,atV⟩
    · have fits : 64 - (previous.size % 64) ≤ info.size := by omega
      have remEq : u.regValue .r15 = BitVec.ofNat 64 (info.size - (64 - (previous.size % 64))) := by
        rw [rest, ← BitVec.ofNat_sub_ofNat_of_le info.size (64 - (previous.size % 64)) (by omega) fits]
      have start : u.RIP = if (previous.size % 64) = 0 then 0x2000f7f5 else 0x2000f74b := by
        simpa only [updatePc, ite_eq_right (Nat.not_lt.mpr fits)] using pcU
      obtain ⟨v, sv, ⟨m, run⟩, pcV, copy, cursor, frame, hmac, atV⟩ := longSlice view facts step depth pre pos limit savedU activeU
        start src len idx room
        remEq fits target dataWatch
      exact ⟨m, v, run, sv, by simpa only [ite_eq_right short] using pcV, hmac, copy, cursor, frame,atV⟩
  · rintro v ⟨j,base⟩ sv ip
    obtain ⟨k,t,steps,atT,savedT,ipT,cursorT,kept,mem⟩ :=
      nextDescriptor view facts base (depthOf sv) pre.toBodyPre pos limit sv
        (decide (previous.size % 64 + info.size < 64)) (by simpa only [decide_eq_true_eq] using ip)
    exact ⟨k,t,steps,savedT,ipT,cursorT,kept,mem,_,atT⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
