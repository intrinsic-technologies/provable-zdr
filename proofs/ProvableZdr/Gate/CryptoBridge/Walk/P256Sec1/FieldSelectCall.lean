import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.LimbRows
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import P256.Proofs.Projective.Multiply.Machine.Lookup.Select.Return

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Projective.Multiply.Machine.Lookup.Select
attribute [local instance] bodyBindings

theorem fieldSelectCall {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s t take}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s)
    (pre : BinaryFieldPre s (returnBoundary initial) 0x114380 128)
    (source : v.Covers (registerRegion s .rdx 32))
    (stack : ∀ a, (Stack.region s 128).Contains a → p256Owned w e a)
    (fifteen : Advances (returnBoundary initial) 15 s t) (st : CallState s t take)
    (base : P256At image v (tick+15) 0x1143ba (fun _ => False)) :
    ∃ count u, Advances (returnBoundary initial) count s u ∧ ReturnedState s u take ∧
      P256At image v (tick+count) 0x1143bf (fun _ => False) := by
  let key := p256Key image
  obtain ⟨c,one,ready,held⟩ := call_step pre st
  have cp := call_pre pre st ready held
  have toCall := entered.trans fifteen
  have pushed := StackPush.pushWithin key v rc ep call machine valid fp src entered pre.stack
    (fun a ha page => pre.avoids _ (by simp) a ha (.inr page)) stack base (depth := 40)
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toCall); exact st.rsp)
    (forWrapper image (fun tbl => StackPush.Registered tbl 0x1143ba 0x1191c0 (.imm 0x1143bf))
      (StackPush.register rfl rfl rfl)) (by omega) (by decide) (by decide)
  have sp : stackPtr c = stackPtr s - 48 := held.writes.1.trans (call_address st)
  have di : c.regValue .rdi = scratch s := (held.agrees.read (r := 7) (n := 64) (by simp)).trans st.rdi
  have dx : c.regValue .rdx = s.regValue .rdx := (held.agrees.read (r := 2) (n := 64) (by simp)).trans st.rdx
  have r8 : c.regValue .r8 = t.regValue .r8 := held.agrees.read (r := 8) (n := 64) (by simp)
  have out : ∀ a, (registerRegion c .rdi 32).Contains a → p256Owned w e a :=
    fun a hit => stack a (nestedRegisterRegion pre.stack (offset := 40) di (by decide) (by decide) hit)
  obtain ⟨count,u,ran,res,bytes,pair⟩ := limbRowsLow8 take w image args v rc ep call machine valid fp src
    (toCall.trans one) pushed.1 ⟨cp,by rw [r8]; exact st.r8⟩ (by
      intro region member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · simpa only [registerRegion, dx] using source
      · exact ownedRegisterCovers w v rc ep call fp src cp.outputBounded out) (by
      intro a hit
      exact hit.elim (out a) (fun sub => stack a (nestedSubframe pre.stack (depth := 48) sp (by decide) sub)))
  have after := returned_state pre st held res bytes
  rw [res.rip.symm.trans after.rip] at pair
  exact ⟨(15+1)+count,u,(fifteen.trans one).trans ran,after,by simpa only [Nat.add_assoc] using pair⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
