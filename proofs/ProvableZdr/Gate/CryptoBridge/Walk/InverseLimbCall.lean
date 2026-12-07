import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.LimbRows
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import P256.Proofs.Field.Inverse.Tail.Select

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field.Inverse
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At)
open P256.Spec.Program P256.Spec.Program.Routines
attribute [local instance] bodyBindings

theorem limbCall {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first j s t beta source select}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (path : Advances (returnBoundary initial) j initial t) (pre : Pre s (returnBoundary initial))
    (stack : ∀ a, (Stack.region s 880).Contains a → p256Owned w e a)
    (st : SelectCallState s t source select) (bounds : 48 ≤ source ∧ source ≤ 136)
    (second : Bool) (ip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 (selectCallOffset second))
    (candidate : Nat256At t (stackPtr s - BitVec.ofNat 64 (if select then source else 168)) beta)
    (base : P256At image v j (Extracted.textAddress + BitVec.ofNat 64 (selectCallOffset second)) (fun _ => False)) :
    let dest := Extracted.textAddress + BitVec.ofNat 64 (selectCallOffset second) + 5#64
    ∃ n u, Advances (returnBoundary initial) n t u ∧ FrameState s u ∧ u.RIP = dest ∧
      u.regValue .rbp = (if select then 1 else 0) ∧ Nat256At u (stackPtr s - 168) beta ∧
      P256At image v (j+n) dest (fun _ => False) := by
  intro dest
  let pc := Extracted.textAddress + BitVec.ofNat 64 (selectCallOffset second)
  have inProg : InProgram dest := by
    cases second
    · exact inProgram_of_textOffset 0x1419b (by decide)
    · exact inProgram_of_textOffset 0x14204 (by decide)
  obtain ⟨c,one,ready,held⟩ := select_call pre st second ip
  have cp := select_call_pre pre st bounds inProg ready held
  have sp : stackPtr c = stackPtr s - 176 := held.writes.1.trans (select_call_address st)
  have di : c.regValue .rdi = stackPtr s - 168 := (held.agrees.read (r := 7) (n := 64) (by simp)).trans st.rdi
  have dx : c.regValue .rdx = stackPtr s - BitVec.ofNat 64 source := (held.agrees.read (r := 2) (n := 64) (by simp)).trans st.rdx
  have flag : c.regValue .r8 = if select then 1 else 0 := (held.agrees.read (r := 8) (n := 64) (by simp)).trans st.r8
  have site : StackPush.Registered table pc 0x1191c0 (.imm dest) := by
    cases second <;> exact StackPush.register rfl rfl rfl
  have pushed := StackPush.pushWithin (p256Key image) v rc ep call machine valid fp src entered pre.stack
    (fun a ha page => pre.avoids _ (by simp) a ha (.inr page)) stack base (depth := 168)
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans path); exact st.rsp)
    (forWrapper image (fun tbl => StackPush.Registered tbl pc 0x1191c0 (.imm dest)) site)
    past (by decide) (by decide)
  have out : ∀ a, (registerRegion c .rdi 32).Contains a → p256Owned w e a := fun a hit =>
    stack a (nestedRegisterRegion pre.stack (offset := 168) di (by decide) (by decide) hit)
  have operand : ∀ a, (registerRegion c .rdx 32).Contains a → p256Owned w e a := fun a hit =>
    stack a (nestedRegisterRegion pre.stack dx (by omega) (by omega) hit)
  obtain ⟨count,u,ran,result,bytes,pair⟩ := Sec1.limbRows select w image args v rc ep call machine valid fp src
    (path.trans one) pushed.1 ⟨cp,flag⟩ (by
      intro region member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact ownedRegisterCovers w v rc ep call fp src cp.sourceBounded operand
      · exact ownedRegisterCovers w v rc ep call fp src cp.outputBounded out) (by
      intro a hit
      exact hit.elim (out a) (fun sub => stack a (nestedSubframe pre.stack (depth := 176) sp (by decide) sub)))
  obtain ⟨frame,rip,bp,value⟩ := select_result_of_callee pre st bounds ready held candidate result bytes
  rw [result.rip.symm.trans rip] at pair
  exact ⟨1+count,u,one.trans ran,frame,rip,bp,value,by rw [← Nat.add_assoc]; exact pair⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
