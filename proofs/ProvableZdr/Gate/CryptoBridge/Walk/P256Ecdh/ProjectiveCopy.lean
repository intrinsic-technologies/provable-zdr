import ProvableZdr.Gate.CryptoBridge.Walk.StackBounds
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.CopySites
import P256.Proofs.Ecdh.Initial.Prefix.Copy
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs.Common.Instructions
attribute [local instance] bodyBindings

private theorem copySite {off} (member : off ∈ ecdhProjectiveCopies) :
    CopyRepeat.CopyRepeatRow table .words (Extracted.textAddress + BitVec.ofNat 64 off) ∧
    off+3 < 118431 ∧ Extracted.textBytes.toListFrom off 3 = [0xf3,0x48,0xa5] := by
  refine ⟨?_,ecdhProjectiveCopyEncoding member⟩
  simp only [ecdhProjectiveCopies,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,rfl,rfl,rfl⟩

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp cursor in
theorem ecdh_copy_words {tick s t live off destination words}
    (row : CopyRepeat.CopyRepeatRow table .words (Extracted.textAddress+BitVec.ofNat 64 off))
    (codeBound : off+3 < 118431) (codeBytes : Extracted.textBytes.toListFrom off 3 = [0xf3,0x48,0xa5])
    (positive : 0 < words)
    (base : EcdhAt v tick (Extracted.textAddress+BitVec.ofNat 64 off) live)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : P256.Proofs.Ecdh.Pre s (returnBoundary initial))
    (start : stackPtr s = stackPtr initial-512)
    (frame : P256.Proofs.Ecdh.Frame s t) (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 off)
    (dst : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 destination)
    (destBound : destination ≤ 3464) (destSaved : 48+8*words ≤ destination)
    (count : t.regValue .rcx = BitVec.ofNat 64 words) (source : MemReadable t (t.regValue .rsi) (8*words))
    (disjoint : (t.regValue .rsi).toNat+(8*words) ≤ (t.regValue .rdi).toNat ∨
      (t.regValue .rdi).toNat+(8*words) ≤ (t.regValue .rsi).toNat)
    (reads : ∀ j < (8*words), v.watch (t.regValue .rsi + BitVec.ofNat 64 j)) :
    EcdhAt v (tick+words) (Extracted.textAddress+BitVec.ofNat 64 off+3) live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have hn : (rcx.read t).toNat = words := by
    change (t.regValue .rcx).toNat = words
    rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have dest : P256.Proofs.Common.Instructions.CrossPageStore.Writable t (t.regValue .rdi) (8*words) := by
    rw [dst]
    have readable := P256.Proofs.Program.readable_of_grow
      (P256.Proofs.Program.stack_sub_readable pre.stack (offset := destination) (len := (8*words))
        (by omega) (by omega)) frame.allocated
    refine ⟨readable, ?_⟩
    apply tables_of_not_reserved (by omega) readable.low
    intro i hi hreserved
    apply pre.avoids (Stack.region s 3464) (by simp) _ ?_ (.inr hreserved)
    exact ScalarFrame.stack_contains pre.toCalleePre (by omega) (by omega) ⟨i, hi, rfl⟩
  have apart : RangeApart (rdi.read t) (8*words)
      (Extracted.textAddress + BitVec.ofNat 64 off) 3 := by
    change RangeApart (t.regValue .rdi) (8*words) _ 3
    rw [dst]
    intro i hi j hj eq
    apply pre.avoids (Stack.region s 3464) (by simp) _
      (ScalarFrame.stack_contains pre.toCalleePre (by omega) (by omega) ⟨i,hi,rfl⟩) (.inl ?_)
    rw [eq,BitVec.add_assoc,←BitVec.ofNat_add]
    exact inProgram_of_textOffset _ (by omega)
  have pc := P256.Proofs.Common.Instructions.RepMovsqAny.pre_of_memory rip frame.directionFlag.df hn source dest disjoint apart
  have next : Extracted.textAddress + BitVec.ofNat 64 off + (3 : BitVec 64) =
      Extracted.textAddress + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have ready := readyToStep frame.machine frame.bindingsSupported
  have code := programText_slice (programLoaded_codeIn frame.loaded) off [0xf3,0x48,0xa5]
    (by change off + 3 ≤ 118431; omega) codeBytes
  have loop : RepMovsqAny.ReadyRepLoop 0x48 t words :=
    ⟨ready.midRep,pc.df,rip ▸ code.bytesAt,rip ▸ code.low (by decide) (by decide),count,
      hn ▸ pc.srcLow,hn ▸ pc.dstLow,hn ▸ pc.srcMem,hn ▸ pc.dstMem,
      hn ▸ pc.disjoint,hn ▸ pc.dstTables,rip ▸ hn ▸ pc.dstCode⟩
  rw [← (Nat.max_eq_left positive : max words 1 = words)]
  apply CopyRepeat.copyPhasePrefix key v rc ep call machine valid fp cursor .words row base path rip
    (count := words) count (fun _ => loop)
    (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset off (by omega)))
    (boundary_ne_program pre.outerBoundary (by
      change InProgram (Extracted.textAddress + BitVec.ofNat 64 off + 3)
      rw [next]; exact inProgram_of_textOffset _ codeBound)) reads
  intro j hj
  change EcdhFrame e (t.regValue .rdi + BitVec.ofNat 64 j).toNat
  rw [dst,start,BitVec.sub_sub]
  apply stackBytesInsideEntry (im := .p256) .ecdh v (stackOfValid .ecdh valid) (offset := 512+destination) (bytes := (8*words))
    (by change 512+destination ≤ 4104; omega) (by omega)
  exact ⟨j,hj,by simp only [BitVec.ofNat_add,BitVec.ofNat_eq_ofNat]⟩

include v rc ep call machine valid fp cursor in
/-- Pair the twelve hardware copy iterations at any of the ECDH table sites.
The destination is a checked slot in the original wrapper's stack frame. -/
theorem ecdh_projective_copy {tick s t live off destination}
    (site : off ∈ ecdhProjectiveCopies)
    (base : EcdhAt v tick (Extracted.textAddress+BitVec.ofNat 64 off) live)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : P256.Proofs.Ecdh.Pre s (returnBoundary initial))
    (start : stackPtr s = stackPtr initial-512)
    (frame : P256.Proofs.Ecdh.Frame s t) (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 off)
    (dst : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 destination)
    (destBound : destination ≤ 3464) (destSaved : 144 ≤ destination)
    (count : t.regValue .rcx=12) (source : MemReadable t (t.regValue .rsi) 96)
    (disjoint : (t.regValue .rsi).toNat+96 ≤ (t.regValue .rdi).toNat ∨
      (t.regValue .rdi).toNat+96 ≤ (t.regValue .rsi).toNat)
    (reads : ∀ j < 96, v.watch (t.regValue .rsi + BitVec.ofNat 64 j)) :
    EcdhAt v (tick+12) (Extracted.textAddress+BitVec.ofNat 64 off+3) live := by
  obtain ⟨row,bound,encoding⟩ := copySite site
  exact ecdh_copy_words v rc ep call machine valid fp cursor (words := 12) row bound encoding (by decide)
    base path pre start frame rip dst destBound destSaved count source disjoint reads

include v rc ep call machine valid fp cursor in
/-- Copy the binary's 96-byte identity point into the first table slot. -/
theorem ecdh_identity_copy {tick s t live point}
    (base : EcdhAt v tick 0x1000db live) (path : Advances (returnBoundary initial) tick initial t)
    (pre : P256.Proofs.Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (st : P256.Proofs.Ecdh.Initial.Prefix.Prepared s t point) :
    ∃ u, Advances (returnBoundary initial) 12 t u ∧ P256.Proofs.Ecdh.Initial.Prefix.IdentityCopied s u point ∧
      EcdhAt v (tick+12) 0x1000de live := by
  obtain ⟨u,run,copied⟩ := P256.Proofs.Ecdh.Initial.Prefix.copy_identity pre st
  refine ⟨u,run,copied,?_⟩
  have dst := st.destination.trans (P256.Proofs.Ecdh.Initial.frame_address s 1016 (by decide))
  apply ecdh_projective_copy v rc ep call machine valid fp cursor (off := 0xdb) (destination := 1040)
    (by decide) base path pre start st.toFrameState st.rip dst (by decide) (by decide) st.count
  · rw [st.constant]
    exact P256.Proofs.Projective.Constants.identity_readable st.loaded
  · rw [st.constant,dst]
    exact P256.Proofs.Projective.Constants.identity_stack_disjoint pre.toCalleePre (by decide) (by decide)
  · intro j hj
    rw [st.constant]
    have rd := P256.Proofs.Projective.Constants.identity_readable valid.choose_spec.programLoaded
    have low : j < 2^64 := by omega
    have addr : ((0x202490 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x202490+j := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt (by change 0x202490+j<2^64; omega)]
      rfl
    exact fp.ram _ (by rw [addr]; omega) (.inr (by rw [addr]; omega)) (rd.mem j hj)

end
end ProvableZdr.Gate.CryptoBridge.P256Body
