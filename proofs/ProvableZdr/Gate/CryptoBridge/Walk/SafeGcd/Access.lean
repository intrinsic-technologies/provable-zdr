import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Facts

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Common.Instructions
attribute [local instance] bodyBindings

inductive Address where
  | operand (mode : AddrMode) (next : BitVec 64)
  | stack
  | push

def Address.eval {σ} [PhysicalMemory σ] : Address → X86.State σ → BitVec 64
  | .operand mode next, s => mode.addr s next
  | .stack, s => stackPtr s
  | .push, s => pushAddr s

theorem Address.same {α β} [PhysicalMemory α] [PhysicalMemory β] {r : X86.State α} {s : X86.State β}
    (a : Address) (regs : r.GPR = s.GPR) : a.eval r = a.eval s := by
  cases a with
  | stack => exact congrArg (fun g => g[gprIndex 4]) regs
  | push => exact congrArg (fun x : BitVec 64 => x-8) (congrArg (fun g => g[gprIndex 4]) regs)
  | operand mode next =>
    simpa only [Address.eval,ScalarStore.addr,BitVec.add_zero] using ScalarStore.addr_eq ⟨next,0,mode,64,.move (.imm 0)⟩ regs

inductive Access where | plain | read | write | ret
  deriving DecidableEq

structure Window where
  kind : Access
  addr : Address
  bytes : Nat

def Window.word {σ} [PhysicalMemory σ] (x : Window) (s : X86.State σ) : BitVec (x.bytes*8) :=
  memLoad s.external (x.addr.eval s) (x.bytes*8)

def Window.Raw (x : Window) (s : RamState) : Prop :=
  match x.kind with
  | .plain => True
  | .read => MemReadable s (x.addr.eval s) x.bytes
  | .write => DataWritable s (x.addr.eval s) x.bytes
  | .ret => MemReadable s (x.addr.eval s) x.bytes ∧ (x.word s).toNat < 2^32

def Window.Kernel (x : Window) (s : KernelState) : Prop :=
  match x.kind with
  | .plain => True
  | .read => (x.addr.eval s).toNat+x.bytes ≤ 2^47 ∧ Accessible .Memory_Read s.external (x.addr.eval s) x.bytes
  | .write => (x.addr.eval s).toNat+x.bytes ≤ 2^47 ∧ Accessible .Memory_Write s.external (x.addr.eval s) x.bytes
  | .ret => ((x.addr.eval s).toNat+x.bytes ≤ 2^47 ∧ Accessible .Memory_Read s.external (x.addr.eval s) x.bytes) ∧
      (x.word s).toNat < 2^32

def Window.Prepared {w : Wrapper} {e : Edge} {initial} (x : Window) (v : EntryView e.after initial) (r : RamState) : Prop :=
  x.Raw r ∧ (∀ j < x.bytes, v.watch (x.addr.eval r + BitVec.ofNat 64 j)) ∧
    (x.kind = .write → ∀ a, (Component.mem (x.addr.eval r) x.bytes).Covers a → p256Owned w e a.toNat)

theorem Window.preparePlain {w : Wrapper} {e : Edge} {initial r addr} (v : EntryView e.after initial) :
    (Window.mk .plain addr 0).Prepared (w := w) v r := ⟨trivial,by simp,by simp⟩

theorem Window.prepare {w : Wrapper} {e : Edge} {initial first s j r p k} {b tableText}
    {table : BodyTable tableText} {inside} (v : EntryView e.after initial)
    (here : KeyReach table inside b v.watch initial (runnerRAM v) e.after j r p k)
    (entered : Advances b first initial s) (past : first ≤ j) (mem : Memory (w := w) v s)
    (x : Window) (a : Area) (offset : Nat) (span : offset+x.bytes ≤ a.size)
    (addr : x.addr.eval r = a.base s + BitVec.ofNat 64 offset)
    (write : x.kind = .write → a.writes = true)
    (ret : x.kind = .ret → (x.word r).toNat < 2^32) : x.Prepared (w := w) v r := by
  obtain ⟨read,watch⟩ := here.regionOperand entered past (mem.bounded a) (mem.allocated a) (mem.covers a) span
  refine ⟨?_,addr ▸ watch,?_⟩
  · cases how : x.kind
    · exact (show x.Raw r by simp [Window.Raw,how])
    · simpa only [Window.Raw,how,addr] using read
    · have wr := (mem.writable a (write how)).add offset span
      have rd := readable_of_grow wr.toMemReadable (here.backedSince entered past)
      simp only [Window.Raw,how,addr]
      exact ⟨rd.low,rd.mem,wr.tables⟩
    · simpa only [Window.Raw,how,addr] using And.intro read (ret how)
  · intro how y hit
    obtain ⟨j,hj,rfl⟩ := hit
    rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
    exact mem.owned a (write how) _ (by omega)

theorem Window.backends {w : Wrapper} {h e ret state initial f g n m j r p k} {b} {text} {table : BodyTable text}
    {inside} (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor b v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach table inside b v.watch initial (runnerRAM v) e.after j r p k)
    (x : Window) (prep : x.Prepared (w := w) v r) (i : StepInputs) :
    x.Raw p ∧ x.Kernel (attemptState k i.bits) ∧ x.word r = x.word (attemptState k i.bits) ∧
      x.word p = x.word (attemptState k i.bits) := by
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨raw,watch,owned⟩ := prep
  have sp := x.addr.same (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have kp : x.addr.eval (attemptState k i.bits) = x.addr.eval r := x.addr.same cur.fullCPU.regs.symm
  have bits : x.bytes*8/8 = x.bytes := Nat.mul_div_cancel _ (by decide)
  have bigWord : x.word r = x.word (attemptState k i.bits) := by
    simp only [Window.word,kp]
    exact cur.fullCPU.bytes.load _ _ (by simpa only [bits] using watch)
  have smallWord : x.word p = x.word (attemptState k i.bits) := by
    simp only [Window.word,kp,sp]
    exact cur.smallCPU.bytes.load _ _ (by simpa only [bits] using watch)
  refine ⟨?_,?_,bigWord,smallWord⟩
  · cases how : x.kind <;> simp only [Window.Raw,how] at raw ⊢
    · exact sp ▸ (here.rawPermissions fp _ _).1.mp raw
    · exact sp ▸ (here.rawPermissions fp _ _).2.mp raw
    · exact ⟨sp ▸ (here.rawPermissions fp _ _).1.mp raw.1,(smallWord.trans bigWord.symm) ▸ raw.2⟩
  · have readable (rd : MemReadable r (x.addr.eval r) x.bytes) :
        (x.addr.eval r).toNat+x.bytes ≤ 2^47 ∧ Accessible .Memory_Read k.external (x.addr.eval r) x.bytes :=
      ⟨Nat.le_trans rd.low (by decide),AesGcm.read_of_watch cur.fullCPU.bytes _ _ (Nat.le_trans rd.low (by decide)) watch⟩
    cases how : x.kind <;> simp only [Window.Kernel,Window.Raw,how,kp] at raw ⊢
    · exact readable raw
    · have resident := (here.space src) ▸ keyResidentAtEntry w v rc ep call fp
      have low : (x.addr.eval r).toNat + x.bytes ≤ 2^32 := raw.low
      refine ⟨Nat.le_trans low (by decide),?_⟩
      intro j hj
      obtain ⟨m,_,found,_,_,perm⟩ := resident _ (owned how _ ⟨j,hj,rfl⟩)
      have short : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add_of_lt (by rw [short]; omega),short] at found
      exact ⟨m,found,by rw [perm]; rfl⟩
    · exact ⟨readable raw.1,bigWord ▸ raw.2⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
