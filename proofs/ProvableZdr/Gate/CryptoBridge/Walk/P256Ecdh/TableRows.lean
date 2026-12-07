import P256.Proofs.Ecdh.Table
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.ProjectiveCopy
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.TableAdd
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.TableRegisters

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program
open Projective.Multiply.Machine.Basepoint.TableSteps
attribute [local instance] bodyBindings

private theorem registeredAdd (off : Nat) (known : off ∈ Ecdh.Table.addSites) :
    StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 off) 0x1051f0
      (.imm (Extracted.textAddress+BitVec.ofNat 64 off+5)) := by
  simp only [Ecdh.Table.addSites,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact StackPush.register rfl rfl rfl

/-- Construct all eight projective table entries in the DH frame, retaining the raw table for the multiply call. -/
theorem ecdh_prepare_table {h e ret outer initial args f g n m before tick s t point live}
    (provider : EcdhPointAddRows) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before outer) (call : CryptoCall .p256 e ret) (machine : MachineReady initial)
    (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x10014d live) (path : Advances (returnBoundary initial) tick initial t)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (point0 : Ecdh.Initial s t point) :
    ∃ k u, Advances (returnBoundary initial) k t u ∧ Ecdh.Prepared s u point ∧
      EcdhAt v (tick+k) 0x1002f2 (fun _ => False) := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  let atStep := fun (j : Nat) (a : RamState) => Advances (returnBoundary initial) (tick+j) initial a ∧
    EcdhAt v (tick+j) a.RIP (fun _ => False)
  have hooks : Ecdh.Table.Steps s (returnBoundary initial) atStep := by
    constructor
    · intro j a u first last count old known rip run finish
      obtain ⟨toA,atA⟩ := old
      rw [rip] at atA
      have next := (ecdh_table_registers _ known).run key v rc ep call machine valid fp cursor atA
      change EcdhAt v (tick+j+count) (Extracted.textAddress+BitVec.ofNat 64 last) (fun _ => False) at next
      exact ⟨by simpa only [Nat.add_assoc] using toA.trans run,by simpa only [finish,Nat.add_assoc] using next⟩
    · intro j a u off dstOff srcOff old known frame rip hd hs hr hl apart dst count src run finish
      obtain ⟨toA,atA⟩ := old
      rw [rip] at atA
      have member : off ∈ ecdhProjectiveCopies := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ known)
      have address : a.regValue .rsi = stackPtr initial-BitVec.ofNat 64 (512+srcOff) := by
        rw [src,start,BitVec.sub_sub,BitVec.ofNat_add]
        rfl
      have cover := ecdh_nested_reads v rc ep call valid fp cursor (bytes := 96) address (by omega) (by omega)
      have next := ecdh_projective_copy v rc ep call machine valid fp cursor member atA toA pre start frame rip dst
        (by omega) hs count (stack_source (frameOffset := 2056) pre.toCalleePre frame (by omega) hl src)
        (stack_disjoint pre.toCalleePre (by omega) (by omega) apart src dst) (by
          intro i hi
          have h := cover ⟨i,hi⟩
          simpa only [registerRegion,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using h)
      exact ⟨by simpa only [Nat.add_assoc] using toA.trans run,by simpa only [finish,Nat.add_assoc] using next⟩
    · intro j a left right dstOff srcOff old frame site known rip hd hs hr hl apart dst src lhs rhs
      obtain ⟨toA,atA⟩ := old
      rw [rip] at atA
      obtain ⟨n,u,run,result,after⟩ := ecdh_table_add provider v rc ep call machine valid fp cursor site
        (registeredAdd site.offset known) atA toA enter (by omega) pre frame start rip hd hs hr hl apart dst src lhs rhs
      exact ⟨1+n,u,run,result,by simpa only [Nat.add_assoc] using toA.trans run,
        by simpa only [result.rip,Nat.add_assoc] using after⟩
  have origin : atStep 0 t := ⟨path,by simpa only [point0.rip,Nat.add_zero] using nestedEntry base⟩
  obtain ⟨k,u,run,⟨_,atU⟩,prepared⟩ := Ecdh.table_tracked pre point0 hooks origin
  exact ⟨k,u,run,prepared,prepared.rip ▸ atU⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
