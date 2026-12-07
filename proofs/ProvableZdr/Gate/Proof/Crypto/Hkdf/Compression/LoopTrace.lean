import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Guarded
import Hkdf.Proofs.Common.SHA256.Correctness

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge Hkdf.Spec Hkdf.Spec.Program
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.SHA256 Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] bodyBindings

private theorem noStore {s : RamState} {pc : BitVec 64} {row : LinkedRule hkdfText}
    (ip : s.RIP = pc) (ready : ReadyToStep s) (found : HkdfBody.table.lookup pc.toNat = some row)
    (guard : row.ramGuard s) (none : ∀ w ∈ (row.ramEffect s).writes, ∀ a, ¬ w.component.Covers a)
    {b allowed} : _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b s 1 allowed := by
  apply _root_.Crypto.StoreTrace.one (ws := (row.ramEffect s).writes)
  · simp [BodyTable.guardedRamWrites?, ip, found, ready, guard]
  · rintro a ⟨w, hw, hit⟩
    exact (none w hw a hit).elim

/-- The add, comparison and conditional jump following the compression body
have checked guards and no memory destinations, on both loop exits. -/
private theorem controlTrace {s current : RamState} {b initialHash hash input index count}
    (pre : CompressionPre s b initialHash input count) (state : LoopState s current hash index count)
    (ip : current.RIP = 0x2000bd92) (inRange : index < count) :
    ∃ next, Advances b 3 current next ∧ LoopState s next hash (index+1) count ∧
      next.RIP = (if index+1 = count then 0x2000bda4 else 0x20009610) ∧
      _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b current 3
        (fun a => (Stack.region s 336).Contains a.toNat) := by
  obtain ⟨next, run, live, pos, cmp, jump, one, two, rc, ic, readable, rj, ij⟩ :=
    loop_control_steps pre state ip inRange
  refine ⟨next, run, live, pos, ?_⟩
  apply _root_.Crypto.StoreTrace.append (m := 1) (n := 2) _ (one.trans two)
  · apply noStore ij rj rfl
    · exact ⟨ij, fun _ => by crypto_decide_ram⟩
    · intro w mem
      exact (List.not_mem_nil mem).elim
  · apply _root_.Crypto.StoreTrace.append (m := 1) (n := 1) _ one
    · apply noStore ic rc rfl
      · exact ⟨ic, readable.low, readable.mem⟩
      · intro w mem
        exact (List.not_mem_nil mem).elim
    · apply noStore ip (supportedMachine_readyToStep state.machine) rfl
      · exact ip
      · intro w mem a
        change w ∈ [_] at mem
        cases List.mem_singleton.mp mem
        exact fun h => h.elim

/-- Trace every compression operation from the first iteration to the last,
including the three loop-control instructions at each iteration. -/
theorem loopTrace {initial : RamState} {b initialHash input count}
    (pre : CompressionPre initial b initialHash input count) {remaining index s hash}
    (length : index+remaining = count) (entry : s.RIP = 0x20009610)
    (state : LoopState initial s hash index count) (positive : 0 < remaining) :
    ∃ t, Advances b ((Decoded.instructions.length+3)*remaining) s t ∧ t.RIP = 0x2000bda4 ∧
      LoopState initial t (compressBlocksFrom hash input index remaining) count count ∧
      _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b s ((Decoded.instructions.length+3)*remaining)
        (fun a => (Stack.region initial 336).Contains a.toNat) := by
  induction remaining generalizing index s hash with
  | zero => omega
  | succ k ih =>
    have within : index < count := by omega
    have ready := supportedMachine_readyToStep state.machine
    have block := state.block_pre pre entry within
    obtain ⟨last, body, result⟩ := block_correct_exact ready state.loaded pre.outerBoundary block
    have trace : _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b s Decoded.instructions.length
        (fun a => (Stack.region initial 336).Contains a.toNat) := (guardedTrace ready state.loaded pre.outerBoundary block).mono
      (fun a (h : (Component.mem (stackPtr s) 288).Covers a) => by
        obtain ⟨j, hj, rfl⟩ := h
        exact state.toFrameState.stackOffset_contains pre hj)
    obtain ⟨next, ctrl, nextState, pos, rest⟩ := controlTrace pre (state.after_block pre result) result.rip within
    have first := body.trans ctrl
    have one := trace.append body rest
    cases k with
    | zero =>
      have eq : index+1 = count := by omega
      exact ⟨next, by simpa using first, by simpa [eq] using pos, eq ▸ nextState, by simpa using one⟩
    | succ k =>
      have lo : index+1 < count := by omega
      obtain ⟨t, run, ip, finalState, tail⟩ := ih (by omega) (by simpa [Nat.ne_of_lt lo] using pos) nextState (by omega)
      have combine (size n : Nat) : size*(n+1) = size + size*n := by
        rw [Nat.mul_succ, Nat.add_comm]
      exact ⟨t, combine _ _ ▸ first.trans run, ip, finalState, combine _ _ ▸ one.append first tail⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
