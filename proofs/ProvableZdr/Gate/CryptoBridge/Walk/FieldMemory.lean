import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.CarryRegister
import ProvableZdr.Gate.CryptoBridge.Walk.NestedOperand
import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.ArithmeticLoad
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination
import P256.Proofs.Common.Instructions.CrossPageStore.Range

namespace ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Common.Instructions
attribute [local instance] bodyBindings

inductive Area where | left | right | scratch | output
  deriving DecidableEq

def Area.bytes (scratchBytes outputBytes : Nat) : Area → Nat
  | .left | .right => 32
  | .scratch => scratchBytes
  | .output => outputBytes

def Area.editable : Area → Bool
  | .scratch | .output => true
  | _ => false

abbrev Pointers := List (BitVec 5 × Area)
abbrev carry (f : StatusFlag) : Prop := f = .CF

/-- At entry to the arithmetic body both field inputs, the scratch words and
the result have concrete bases. Peer steps preserve their allocation. -/
structure Memory {w : Wrapper} {e : Edge} {initial} (v : EntryView e.after initial)
    (s : RamState) (scratchBytes outputBytes : Nat) (addr : Area → BitVec 64) : Prop where
  bounded : ∀ a, (MemoryRegion.mk (addr a).toNat (a.bytes scratchBytes outputBytes)).Bounded
  allocated : ∀ a, (MemoryRegion.mk (addr a).toNat (a.bytes scratchBytes outputBytes)).Allocated s.external
  covered : ∀ a, v.Covers (MemoryRegion.mk (addr a).toNat (a.bytes scratchBytes outputBytes))
  write : ∀ a, a.editable = true → CrossPageStore.Writable s (addr a) (a.bytes scratchBytes outputBytes)
  owned : ∀ a, a.editable = true → ∀ i < a.bytes scratchBytes outputBytes, p256Owned w e (addr a + BitVec.ofNat 64 i).toNat

inductive Row {text} (tbl : BodyTable text) (scratchBytes outputBytes : Nat) (ptrs : Pointers) :
    BitVec 64 → BitVec 64 → Prop where
  | reg {ip next action} (row : RegisterEffect.Registered tbl ip next action)
      (supplies : action.supplies carry carry) : Row tbl scratchBytes outputBytes ptrs ip next
  | cf {ip next action} (eff : Bool → RamState → Effect)
      (row : StackRow.Matched tbl ip (fun r => r.RIP = ip) (fun k => k.RIP = ip)
        (fun r => eff (StatusFlags.ofRFLAGS r.RFLAGS).CF (RegisterEffect.registers r))
        (fun k => eff (StatusFlags.ofRFLAGS k.RFLAGS).CF (RegisterEffect.registers k)))
      (supplies : RegisterEffect.FlagResult.supplies action carry carry)
      (rip : ∀ b s, (eff b s).rip = next) (flags : ∀ b s, action.checked (eff b s))
      (writes : ∀ b s, (eff b s).writes.all RegisterEffect.fullRegister = true) : Row tbl scratchBytes outputBytes ptrs ip next
  | load (x : ScalarLoad) {base a} (off : Nat) (ptr : (base,a) ∈ ptrs) (row : x.Registered tbl)
      (word : x.bits = 64) (fit : off+8 ≤ a.bytes scratchBytes outputBytes)
      (address : ∀ r : RamState, x.addr r = BitVec.setWidth 64 r.GPR[gprIndex base] + BitVec.ofNat 64 off) :
      Row tbl scratchBytes outputBytes ptrs x.pc (x.pc+BitVec.ofNat 64 x.length)
  | arith (op : ArithmeticLoad) (x : ScalarLoad) {base a} (off : Nat) (ptr : (base,a) ∈ ptrs)
      (row : ArithmeticLoad.Registered tbl x op) (fit : off+8 ≤ a.bytes scratchBytes outputBytes)
      (address : ∀ r : RamState, x.addr r = BitVec.setWidth 64 r.GPR[gprIndex base] + BitVec.ofNat 64 off) :
      Row tbl scratchBytes outputBytes ptrs x.pc (x.pc+BitVec.ofNat 64 x.length)
  | store (x : ScalarStore) {base a value} (off : Nat) (ptr : (base,a) ∈ ptrs)
      (row : x.Registered tbl) (move : x.op = .move value) (word : x.bits = 64)
      (editable : a.editable = true) (fit : off+8 ≤ a.bytes scratchBytes outputBytes)
      (address : ∀ r : RamState, x.addr r = BitVec.setWidth 64 r.GPR[gprIndex base] + BitVec.ofNat 64 off) :
      Row tbl scratchBytes outputBytes ptrs x.pc (x.pc+BitVec.ofNat 64 x.length)

def Preserves {text} (tbl : BodyTable text) (ip : BitVec 64) (before after : Pointers) : Prop :=
  ∃ row, tbl.lookup ip.toNat = some row ∧ ∀ p ∈ after, p ∈ before ∧ ∀ k, Component.reg p.1 ∉ (row.effect k).components

inductive Block {text} (tbl : BodyTable text) (scratchBytes outputBytes : Nat) :
    Pointers → Pointers → Nat → BitVec 64 → BitVec 64 → Prop where
  | done {ptrs ip} : Block tbl scratchBytes outputBytes ptrs ptrs 0 ip ip
  | release {ptrs midPtrs last n ip stop} (included : ∀ p ∈ midPtrs, p ∈ ptrs)
      (tail : Block tbl scratchBytes outputBytes midPtrs last n ip stop) :
      Block tbl scratchBytes outputBytes ptrs last n ip stop
  | cons {ptrs midPtrs last n ip next stop}
      (step : Row tbl scratchBytes outputBytes ptrs ip next) (keeps : Preserves tbl ip ptrs midPtrs)
      (tail : Block tbl scratchBytes outputBytes midPtrs last n next stop) :
      Block tbl scratchBytes outputBytes ptrs last (n+1) ip stop

abbrev Located {w : Wrapper} (image : (operation w).2.image = .p256) {e : Edge} {initial}
    (v : EntryView e.after initial) (addr : Area → BitVec 64) (ptrs : Pointers) (tick : Nat) : Prop :=
  ∀ p ∈ ptrs, ∀ {r q k}, KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial)
    v.watch initial (runnerRAM v) e.after tick r q k → r.GPR[gprIndex p.1] = addr p.2

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first s scratchBytes outputBytes addr}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s)
    (memory : Memory (w := w) v s scratchBytes outputBytes addr)

include rc ep call machine valid fp src entered memory in
theorem Row.run {tick ip next ptrs} (step : Row (keyBodyTable w (p256Key image)) scratchBytes outputBytes ptrs ip next)
    (past : first ≤ tick) (base : P256At image v tick ip carry) (pointers : Located image v addr ptrs tick) :
    P256At image v (tick+1) next carry := by
  let key := p256Key image
  cases step with
  | reg row supplies => exact base.step key v rc ep call machine valid fp src row supplies
  | cf eff row supplies rip flags writes =>
    exact base.carryStep key v rc ep call machine valid fp src eff _ row rfl supplies rip flags writes
  | load x off ptr row word fit address =>
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x row base
    intro r p k here
    rw [address, pointers _ ptr here, word]
    exact here.regionOperand entered past (memory.bounded _) (memory.allocated _) (memory.covered _) fit
  | arith op x off ptr row fit address =>
    apply ArithmeticLoad.step (live := carry) key v rc ep call machine valid fp src row (fun _ => rfl) base
    intro r p k here
    rw [address, pointers _ ptr here]
    exact here.regionOperand entered past (memory.bounded _) (memory.allocated _) (memory.covered _) fit
  | @store x reg a value off ptr row move word editable fit address =>
    apply base.advance src
    intro r p k here i
    have loc : x.addr r = addr a + BitVec.ofNat 64 off := by rw [address, pointers _ ptr here]; rfl
    have wr := (memory.write a editable).add off fit
    have read := readable_of_grow wr.toMemReadable (here.backedSince entered past)
    have writable : DataWritable r (x.addr r) (x.bits/8) := by rw [word,loc]; exact ⟨read.low,read.mem,wr.tables⟩
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have rd := base.paired.2 here
    have ready : KeyReady (ScalarStore.Incoming x.op carry) r p k :=
      ⟨rd.ram,rd.shadow,rd.kernel,fun f h => rd.flags f h.1,fun f h => rd.shadowFlags f h.1⟩
    obtain ⟨t,q,u,owned,after,held,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here row
      (cur.fullCPU.rip.symm.trans (base.rip here)) ready
      (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput])
      (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput]) (by simp [move,ScalarStore.Live]) writable (by
        intro z hit
        obtain ⟨j,hj,rfl⟩ := hit
        rw [loc,BitVec.add_assoc,← BitVec.ofNat_add]
        rw [word] at hj
        exact memory.owned a editable _ (by omega)) i
    exact ⟨t,q,u,owned,after,held.rip⟩

include src in
theorem Located.next {tick ip next ptrs ptrs' addr} (locations : Located image v addr ptrs tick)
    (start : P256At image v tick ip carry) (last : P256At image v (tick+1) next carry)
    (pres : Preserves (keyBodyTable w (p256Key image)) ip ptrs ptrs') : Located image v addr ptrs' (tick+1) := by
  obtain ⟨row,found,kept⟩ := pres
  intro pair member
  exact RegisterEffect.AtPC.keepRegister (reg := pair.1) src start last (locations pair (kept pair member).1)
    ⟨row,found,(kept pair member).2⟩

include rc ep call machine valid fp src entered memory in
theorem Block.run {tick count ip stop ptrs last} (block : Block (keyBodyTable w (p256Key image)) scratchBytes outputBytes ptrs last count ip stop)
    (past : first ≤ tick) (base : P256At image v tick ip carry) (loc : Located image v addr ptrs tick) :
    P256At image v (tick+count) stop carry ∧ Located image v addr last (tick+count) := by
  induction block generalizing tick with
  | done => exact ⟨base,loc⟩
  | release subset _ ih => exact ih past base (fun p hp => loc p (subset p hp))
  | cons step pres _ ih =>
    have mid := step.run image v rc ep call machine valid fp src entered memory past base loc
    simpa only [Nat.add_succ,Nat.succ_add] using ih (Nat.le_succ_of_le past) mid (Located.next image v src loc base mid pres)

end
end ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
