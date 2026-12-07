import Hkdf.Proofs.Common.Memory.Fill
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.Memory Common.Memory.Fill Common.Memory.Fill.Stos
open Spec Spec.Gate
attribute [local instance] bodyBindings

inductive FillPhase where | head | words | tail

def FillPhase.op : FillPhase → AesGcm.RepeatOp
  | .head | .tail => .stosb | .words => .stosq

def FillPhase.pc : FillPhase → BitVec 64
  | .head => 0x2000dd44 | .words => 0x2000dd49 | .tail => 0x2000dd4f

def FillPhase.count (site : FillPhase) (s : RamState) (n : Nat) :=
  let head := memcpyHead s n
  match site with | .head => head | .words => (n-head)/8 | .tail => (n-head)%8

def FillPhase.consumed (site : FillPhase) (s : RamState) (n : Nat) :=
  let head := memcpyHead s n
  match site with | .head => 0 | .words => head | .tail => head+8*((n-head)/8)

def FillPhase.tick (site : FillPhase) (s : RamState) (n : Nat) :=
  let head := memcpyHead s n
  match site with | .head => 14 | .words => 14+max head 1+1 | .tail => 14+max head 1+1+max ((n-head)/8) 1+1

private theorem FillPhase.instruction (site : FillPhase) : StosInstruction site.op.storeWidth site.op.bytes := by
  cases site <;> first | exact rep_stosb_instruction (unitStringStride 0) | exact rep_stosq_instruction (unitStringStride 0)

private theorem FillPhase.registered (site : FillPhase) : CopyRepeat.StringRow HkdfBody.table site.op site.pc := by
  cases site <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

private theorem fillRawPrefix {b : ReturnBoundary} {s : RamState} {width code j remaining}
    (instruction : StosInstruction width code) (inv : ReadyRepStosLoop width code s (j+remaining+1))
    (away : s.RIP ≠ b.rip) :
    _root_.Crypto.RawPrefix b s j fun t => ReadyRepStosLoop width code t (remaining+1) ∧ t.RIP = s.RIP ∧
      rdi.read t = rdi.read s + BitVec.ofNat 64 (width*j) := by
  induction j generalizing s with
  | zero => exact ⟨s,(advances_zero _ _ _).mpr rfl,by simpa using inv,rfl,by simp⟩
  | succ j ih =>
    have loop : ReadyRepStosLoop width code s ((j+remaining)+2) := by
      rwa [show (j+remaining)+2 = j.succ+remaining+1 by omega]
    have ip := loop.rip_after instruction.positive
    have step := Advances.of_step (loop.step instruction (by omega)) (.inl (ip ▸ away))
    obtain ⟨t,run,valid,rip,dest⟩ := ih (loop.next instruction.positive) (ip ▸ away)
    exact ⟨t,(Nat.add_comm 1 j) ▸ step.trans run,valid,rip.trans ip,by
      rw [dest,Stos.repStosAfter_rdi,BitVec.add_assoc,← BitVec.ofNat_add,Nat.mul_succ,Nat.add_comm width]⟩

private theorem FillPhase.iterationGuard (site : FillPhase) {r n}
    (loop : ReadyRepStosLoop site.op.storeWidth site.op.bytes r (n+1)) (ip : r.RIP = site.pc) :
    site.op.pre site.pc r := by
  cases site
  all_goals
    have low := loop.dstLow
    have tables := loop.dstTables
    simp only [FillPhase.op,AesGcm.RepeatOp.storeWidth] at low tables
    refine ⟨⟨ip,loop.df,MemWritable.writable ⟨by omega,fun i hi => loop.dstMem _ ?_,?_⟩⟩,loop.rcx_ne (by decide) (by omega)⟩
    all_goals try simp only [FillPhase.op,AesGcm.RepeatOp.storeWidth]
    all_goals first | omega | apply PageTableEntriesApart.of_frames; omega

private theorem FillPhase.code (site : FillPhase) {s : RamState} (loaded : ProgramLoaded s) :
    CodeIn (codeRange site.pc site.op.bytes) s := by
  cases site with
  | head => exact programText_slice (programLoaded_codeIn loaded) 0xdd44 _ (by decide) (by decide +kernel)
  | words => exact programText_slice (programLoaded_codeIn loaded) 0xdd49 _ (by decide) (by decide +kernel)
  | tail => exact programText_slice (programLoaded_codeIn loaded) 0xdd4f _ (by decide) (by decide +kernel)

private theorem FillPhase.text (site : FillPhase) {i} (small : i < site.op.bytes.length) :
    InProgram (site.pc+BitVec.ofNat 64 i) := by
  cases site with
  | head =>
    have h := memset_inProgram (52+i) (by change i < 2 at small; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
    exact h
  | words =>
    have h := memset_inProgram (57+i) (by change i < 3 at small; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
    exact h
  | tail =>
    have h := memset_inProgram (63+i) (by change i < 2 at small; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
    exact h

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Each nonempty memset iteration writes at the consumed-byte offset.
A phase entered with RCX zero takes one step and writes no memory. -/
theorem fillPhasePrefix {w h e ret state initial f g n m tick s size reserve live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial) (valid : (operation w).2.valid initial args)
    (fp : Footprint v (operation w).2.image) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (site : FillPhase) (hp : CalleePre s (returnBoundary initial) 0x2000dd10 0 size reserve)
    (zero : (s.regValue .rsi).setWidth 32 = 0) (length : s.regValue .rdx = BitVec.ofNat 64 size) (low : size < 2^32)
    (path : Advances (returnBoundary initial) tick initial s)
    (dest : ∀ a, (Component.mem (rdi.read s) size).Covers a → frame w e a.toNat)
    (atSite : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+site.tick s size) site.pc live) :
    RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+site.tick s size+max (site.count s size) 1) (site.pc+BitVec.ofNat 64 site.op.bytes.length) live := by
  have phases := (memset_zero_with_ticks hp zero length low).2
  have selected : FillPhaseAt s (returnBoundary initial) size site.op.storeWidth site.pc (site.consumed s size)
      (site.count s size) (site.tick s size) := by
    cases site with | head => exact phases.1 | words => exact phases.2.1 | tail => exact phases.2.2.1
  obtain ⟨u,run,state,ip,counter,bound,rax,align⟩ := selected
  obtain ⟨away,after⟩ : site.pc ≠ (returnBoundary initial).rip ∧
      site.pc+BitVec.ofNat 64 site.op.bytes.length ≠ (returnBoundary initial).rip := by
    cases site with
    | head => exact ⟨boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0xdd44 (by decide)),
        boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0xdd46 (by decide))⟩
    | words => exact ⟨boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0xdd49 (by decide)),
        boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0xdd4c (by decide))⟩
    | tail => exact ⟨boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0xdd4f (by decide)),
        boundary_ne_program hp.outerBoundary (inProgram_of_textOffset 0xdd51 (by decide))⟩
  have registered : CopyRepeat.StringRow (keyBodyTable w key) site.op site.pc := by
    cases w <;> first | exact site.registered | contradiction
  apply CopyRepeat.stringPhasePrefix key v dep ep call machine valid fp src site.op registered atSite (path.trans run)
    ip counter away after
  intro j rem atCount
  have pos : 0 < site.count s size := by omega
  have read := state.destinationReadable hp bound
  have code := site.code (state.loaded hp (by omega))
  have loop : ReadyRepStosLoop site.op.storeWidth site.op.bytes u (site.count s size) := by
    have instruction := site.instruction
    refine ⟨state.ready.midRep,(state.agrees.directionFlagClear (by simp [fillComponents,registerComponents]) hp.directionFlag).df,
      ip ▸ code.bytesAt,ip ▸ code.low (by cases site <;> decide) (by cases site <;> decide),counter,?_,
      read.low,align pos,read.mem,state.destinationTables hp bound (Nat.mul_pos instruction.positive pos),
      ip ▸ state.destinationCodeApart (bytes := site.op.bytes) hp bound (fun _ h => site.text h)⟩
    cases site <;> first | exact rax | change (u.regValue .rax).setWidth 8 = 0; rw [rax]; rfl
  apply (fillRawPrefix site.instruction (atCount ▸ loop) (ip ▸ away)).map
  rintro t ⟨inv,rip,di⟩
  refine ⟨rip.trans ip,inv.counter,site.iterationGuard inv (rip.trans ip),?_,?_⟩
  · intro a ha
    cases site <;> exact (Nat.not_lt_zero _ ha).elim
  · intro a ha
    have lim := Nat.mul_le_mul_left site.op.storeWidth (show j+1 ≤ site.count s size by omega)
    rw [Nat.mul_succ] at lim
    have baseDest : rdi.read u = rdi.read s + BitVec.ofNat 64 (site.consumed s size) := state.rdi
    rw [di,baseDest,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
    exact dest _ ⟨_,by omega,rfl⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
