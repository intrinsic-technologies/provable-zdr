import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.PhysicalBlock
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.PhysicalRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.PhysicalControl
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Guarded
import Hkdf.Proofs.Common.SHA256.Correctness

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.SHA256
open Hkdf.Proofs.Common.SHA256.Compression Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem wrapperPhysicalRows {w} (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf) :
    ∀ ins ∈ Decoded.instructions, PhysicalClass (keyBodyTable w key) ins.address := by
  cases w <;> first | exact physicalRows | contradiction

private theorem guarded {w b s h block} (key : (operation w).2.image ≠ .aesGcm)
    (image : (operation w).2.image = .hkdf) (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (outside : ¬ InProgram b.rip) (pre : BlockPre s h block) :
    _root_.Crypto.StoreTrace (keyBodyTable w key).guardedRamWrites? b s Decoded.instructions.length
      ((Component.mem (stackPtr s) 288).Covers) := by
  cases w <;> first | exact guardedTrace ready loaded outside pre | contradiction

/-- Run every remaining SHA block against the same selected raw execution.
Each iteration pairs its 3,329 body instructions, increments the pointer,
compares the end word and executes the conditional branch. -/
theorem physicalLoop {w h e ret state initial f g n m callee iv bytes count} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CompressionPre callee (returnBoundary initial) iv bytes count)
    (inside : ∀ a, (Stack.region callee 336).Contains a → frame w e a)
    (input : ∀ j < 64 * count, v.watch (callee.regValue .rsi + BitVec.ofNat 64 j))
    {remaining index s hash tick} (len : index+remaining = count) (entry : s.RIP = 0x20009610)
    (st : LoopState callee s hash index count) (pos : 0 < remaining)
    (path : Advances (returnBoundary initial) tick initial s)
    (base : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick deadFlags) :
    ∃ t, Advances (returnBoundary initial) ((Decoded.instructions.length+3)*remaining) s t ∧ t.RIP = 0x2000bda4 ∧
      LoopState callee t (compressBlocksFrom hash bytes index remaining) count count ∧
      PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
        e.after (tick + (Decoded.instructions.length+3)*remaining) GuardOp.live := by
  induction remaining generalizing index s hash tick with
  | zero => omega
  | succ k ih =>
    have within : index < count := by omega
    have stack (j : Nat) (hj : j < 288) : v.watch (stackPtr callee - 336 + BitVec.ofNat 64 j) := by
      rw [← st.rsp]
      have cell := st.toFrameState.stackOffset_contains pre hj
      exact ScalarStore.watchFootprint fp src (keyResidentAtEntry w v dep ep call fp) _
        (Nat.lt_trans cell.2 pre.stack.1) (inside _ cell)
    have ready := supportedMachine_readyToStep st.machine
    have block := st.block_pre pre entry within
    obtain ⟨last,body,result⟩ := block_correct_exact ready st.loaded pre.outerBoundary block
    have marked := (guarded key image ready st.loaded pre.outerBoundary block).mono (allowed' := fun a => frame w e a.toNat)
      (fun a (hit : (Component.mem (stackPtr s) 288).Covers a) => by
        obtain ⟨j,hj,rfl⟩ := hit
        exact inside _ (st.toFrameState.stackOffset_contains pre hj))
    have bodyPrefix := physicalBlockOf key v dep ep call machine valid fp src (wrapperPhysicalRows key image)
      path ready st.loaded pre.outerBoundary block marked (fun j hj => st.rsp ▸ stack j (by omega))
      (fun j hj => by
        rw [st.inputPointer,BitVec.add_assoc,← BitVec.ofNat_add]
        exact input _ (by omega)) base
    obtain ⟨next,ctrl,nextSt,dest,paired⟩ := physicalControl key image v dep ep call machine valid fp src pre
      (st.after_block pre result) result.rip within (path.trans body) stack bodyPrefix
    have first := body.trans ctrl
    cases k with
    | zero =>
      have eq : index+1 = count := by omega
      exact ⟨next,by simpa using first,by simpa [eq] using dest,eq ▸ nextSt,by simpa [Nat.add_assoc] using paired⟩
    | succ k =>
      have lt : index+1 < count := by omega
      have dead : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
          (runnerRAM v) e.after (tick + (Decoded.instructions.length+3)) deadFlags := by
        rw [← Nat.add_assoc]
        refine ⟨paired.1,?_⟩
        intro r p u here
        have rd := paired.2 here
        exact ⟨rd.ram,rd.shadow,rd.kernel,fun _ h => h.elim,fun _ h => h.elim⟩
      obtain ⟨t,tail,ip,finalSt,allRows⟩ := ih (by omega) (by simpa [Nat.ne_of_lt lt] using dest)
        nextSt (by omega) (path.trans first) dead
      have combine (size n : Nat) : size*(n+1) = size + size*n := by rw [Nat.mul_succ,Nat.add_comm]
      exact ⟨t,combine _ _ ▸ first.trans tail,ip,finalSt,by
        rw [combine (Decoded.instructions.length+3) (k+1),← Nat.add_assoc]
        exact allRows⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
