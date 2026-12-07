import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Memory
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Access

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Common.Instructions
open Sec1.Coordinate (Area)
open InverseWalk (Window)
attribute [local instance] bodyBindings

/-- Operand sizes at the scalar decoder, selector and field-conversion entries. -/
structure Layout where
  reserve : Nat
  input : Nat
  right : Nat
  output : Nat

def Layout.first (l : Layout) : Area → Nat | .stack => 160 - l.reserve | _ => 0
def Layout.bytes (l : Layout) : Area → Nat
  | .stack => l.reserve+8 | .input => l.input | .right => l.right | .output => l.output | .modulus => 0

def Layout.Fits (l : Layout) (a : Area) (off n : Nat) : Prop :=
  0 < n ∧ l.first a ≤ off ∧ off+n ≤ l.first a+l.bytes a

structure Buffer {w : Wrapper} {e : Edge} {initial} (v : EntryView e.after initial) (s : RamState)
    (addr : BitVec 64) (len : Nat) (write : Bool) : Prop where
  read : MemReadable s addr len
  watch : ∀ i < len, v.watch (addr+BitVec.ofNat 64 i)
  writable : write = true → CrossPageStore.Writable s addr len
  owned : write = true → ∀ i < len, p256Owned w e (addr+BitVec.ofNat 64 i).toNat

def Memory {w : Wrapper} {e : Edge} {initial} (v : EntryView e.after initial) (s : RamState) (l : Layout) : Prop :=
  ∀ a : Area, 0 < l.bytes a → Buffer (w := w) v s (a.base s+BitVec.ofNat 64 (l.first a)) (l.bytes a) a.writes

theorem Buffer.readOnly {w : Wrapper} {e : Edge} {initial s a size} (v : EntryView e.after initial)
    (read : MemReadable s a size) (cover : v.Covers ⟨a.toNat,size⟩) : Buffer (w := w) v s a size false := by
  refine ⟨read,?_,by simp,by simp⟩
  intro i hi
  have atI := cover ⟨i,hi⟩
  change v.watch (BitVec.ofNat 64 (a.toNat+i)) at atI
  simpa only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using atI

theorem Buffer.readWrite {w : Wrapper} {h e ret state initial f g n m s a size}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (write : CrossPageStore.Writable s a size) (own : ∀ i < size, p256Owned w e (a+BitVec.ofNat 64 i).toNat) :
    Buffer (w := w) v s a size true := by
  refine ⟨write.toMemReadable,?_,fun _ => write,fun _ => own⟩
  intro i hi
  apply ScalarStore.watchFootprint fp src (keyResidentAtEntry w v rc ep call fp) _ _ (own i hi)
  have low := write.low
  have off : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add_of_lt (by rw [off]; omega),off]
  omega

theorem calleeMemory {w : Wrapper} {h e ret state initial f g n m s pc} {l : Layout}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CalleePre s (returnBoundary initial) pc l.input l.output l.reserve) (fits : l.reserve ≤ 160)
    (input : v.Covers (registerRegion s .rsi l.input))
    (right : 0 < l.right → MemReadable s (s.regValue .rdx) l.right ∧ v.Covers (registerRegion s .rdx l.right))
    (inside : ∀ a, (registerRegion s .rdi l.output).Contains a ∨ (Stack.region s l.reserve).Contains a → p256Owned w e a) :
    Memory (w := w) v s l := by
  intro a pos
  cases a with
  | stack =>
    have off : (160 : BitVec 64) = BitVec.ofNat 64 l.reserve + BitVec.ofNat 64 (160-l.reserve) := by
      rw [← BitVec.ofNat_add,show l.reserve+(160-l.reserve)=160 by omega]; rfl
    change Buffer v s (stackPtr s-160+BitVec.ofNat 64 (160-l.reserve)) (l.reserve+8) true
    rw [off,← BitVec.sub_sub,BitVec.sub_add_cancel]
    apply Buffer.readWrite v rc ep call fp src (stack_buffer_writable pre.stack (pre.avoids _ (by simp))
      (fun _ h => h) (Nat.le_refl _) (Nat.le_refl _) (by omega))
    intro i hi
    exact inside _ (.inr (ScalarFrame.stack_contains pre (Nat.le_refl _) (Nat.le_refl _) ⟨i,hi,rfl⟩))
  | input =>
    change Buffer v s (s.regValue .rsi+0#64) l.input false
    rw [BitVec.add_zero]
    exact Buffer.readOnly v (memoryRegion_memReadable pre.inputBounded pre.inputAllocated (Nat.le_refl _) (Nat.le_refl _)) input
  | right =>
    change Buffer v s (s.regValue .rdx+0#64) l.right false
    rw [BitVec.add_zero]
    exact Buffer.readOnly v (right pos).1 (right pos).2
  | modulus => exact (Nat.not_lt_zero _ pos).elim
  | output =>
    change Buffer v s (s.regValue .rdi+0#64) l.output true
    rw [BitVec.add_zero]
    apply Buffer.readWrite v rc ep call fp src (ScalarFrame.output_writable pre pos (fun _ h => h))
    exact fun i hi => inside _ (.inl (memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) hi))

theorem prepare {w : Wrapper} {e : Edge} {initial first s j r p k b text} {table : BodyTable text} {inside l}
    (v : EntryView e.after initial) (here : KeyReach table inside b v.watch initial (runnerRAM v) e.after j r p k)
    (entry : Advances b first initial s) (past : first ≤ j) (mem : Memory (w := w) v s l)
    (win : Window) (a : Area) (off : Nat) (fits : l.Fits a off win.bytes)
    (addr : win.addr.eval r = a.base s+BitVec.ofNat 64 off)
    (write : win.kind = .write → a.writes = true) (target : win.kind = .ret → (win.word r).toNat < 2^32) : win.Prepared (w := w) v r := by
  obtain ⟨positive,lo,hi⟩ := fits
  have buf := mem a (by omega)
  let shift := off-l.first a
  have total : l.first a+shift=off := by dsimp [shift]; omega
  have span : shift+win.bytes ≤ l.bytes a := by omega
  let base := a.base s+BitVec.ofNat 64 (l.first a)
  have atAddr : win.addr.eval r = base+BitVec.ofNat 64 shift := by
    rw [addr]; dsimp [base]; rw [BitVec.add_assoc,← BitVec.ofNat_add,total]
  have rd : MemReadable s base (l.bytes a) := buf.read
  have low := rd.low
  have small : (BitVec.ofNat 64 shift).toNat = shift := Nat.mod_eq_of_lt (by omega)
  have read : MemReadable r (base+BitVec.ofNat 64 shift) win.bytes := by
    apply readable_of_grow _ (here.backedSince entry past)
    refine ⟨by rw [BitVec.toNat_add_of_lt (by rw [small]; omega),small]; omega,?_⟩
    intro i h
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using rd.mem (shift+i) (by omega)
  refine ⟨?_,?_,?_⟩
  · cases how : win.kind with
    | plain => simp [Window.Raw,how]
    | read => simpa only [Window.Raw,how,atAddr] using read
    | write =>
      have wr := (buf.writable (write how)).add shift span
      simpa only [Window.Raw,how,atAddr] using (show DataWritable r _ win.bytes from ⟨read.low,read.mem,wr.tables⟩)
    | ret => simpa only [Window.Raw,how,atAddr] using And.intro read (target how)
  · intro i h
    rw [atAddr,BitVec.add_assoc,← BitVec.ofNat_add]
    exact buf.watch (shift+i) (by omega)
  · intro how y hit
    obtain ⟨i,h,rfl⟩ := hit
    rw [atAddr,BitVec.add_assoc,← BitVec.ofNat_add]
    exact buf.owned (write how) (shift+i) (by omega)

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters
