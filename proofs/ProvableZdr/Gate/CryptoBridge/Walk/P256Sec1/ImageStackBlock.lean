import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackBlock
import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.RawBacking

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Spec.Program.Routines
attribute [local instance] bodyBindings

/-- Stack code can also load words directly from the measured P-256 image. -/
inductive ImageStackBlock {text} (tbl : BodyTable text) (depth reserve : Nat) : Nat → BitVec 64 → BitVec 64 → Prop where
  | done {pc} : ImageStackBlock tbl depth reserve 0 pc pc
  | stack {n m pc next stop} (rows : StackBlock tbl depth reserve n pc next)
      (tail : ImageStackBlock tbl depth reserve m next stop) : ImageStackBlock tbl depth reserve (m+n) pc stop
  | load {m stop} (x : ScalarLoad) (addr : BitVec 64) (row : x.Registered tbl) (word : x.bits = 64)
      (fixed : ∀ r : RamState, x.addr r = addr) (bounds : 0x3000 ≤ addr.toNat ∧ addr.toNat+8 ≤ 2^32)
      (imageBytes : ∀ i : Fin 8, (P256.Spec.Program.Extracted.programSections.fetchByte (addr+BitVec.ofNat 64 i.val)).isSome)
      (keeps : RegisterEffect.PreservesStack tbl x.pc)
      (tail : ImageStackBlock tbl depth reserve m (x.pc+BitVec.ofNat 64 x.length) stop) :
      ImageStackBlock tbl depth reserve (m+1) x.pc stop

theorem ImageStackBlock.run {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first tick s depth reserve count pc stop}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (stack : Stack.Valid s reserve)
    (inside : ∀ a, (Stack.region s reserve).Contains a → outerFrame w e a)
    (avoids : (Stack.region s reserve).Avoids (fun a => InProgram a ∨ InPageTables a))
    (fits : depth ≤ reserve) (small : depth < 2^64)
    (block : ImageStackBlock (keyBodyTable w (p256Key image)) depth reserve count pc stop)
    (past : first ≤ tick) (start : StackAt (w := w) (key := p256Key image) v s tick pc (fun _ => False) depth) :
    StackAt (w := w) (key := p256Key image) v s (tick+count) stop (fun _ => False) depth := by
  let key := p256Key image
  induction block generalizing tick with
  | done => exact start
  | stack rows _ ih =>
    have mid := StackBlock.runWithin key v rc ep call machine valid fp src entered stack inside avoids fits small rows past start
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (by omega) mid
  | load x addr row word fixed bounds imageBytes keeps _ ih =>
    have file := keyLoadedAtEntry valid
    have loaded : ProgramLoaded initial := by cases w <;> first | exact file | contradiction
    have byte (i : Nat) (hi : i < 8) : (initial.external[addr+BitVec.ofNat 64 i]?).isSome := by
      obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp (imageBytes ⟨i,hi⟩)
      exact Option.isSome_iff_exists.mpr ⟨b,loaded _ _ found⟩
    have ready := RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x row start.atPC (by
      intro r q k here
      rw [fixed,word]
      constructor
      · exact readable_of_grow (⟨bounds.2,byte⟩ : MemReadable initial addr 8) (fun a ha => (here.backed a).1 ha)
      · intro i hi
        have pos : (addr+BitVec.ofNat 64 i).toNat = addr.toNat+i := by
          rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega)]
        exact fp.ram _ (by rw [pos]; omega) (.inr (by rw [pos]; omega)) (byte i hi))
    have mid := StackAt.mk ready (RegisterEffect.AtPC.keepRegister (reg := 4) src start.atPC ready start.position keeps)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (by omega) mid

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
