import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointSetup
import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import ProvableZdr.Gate.CryptoBridge.Walk.StackArguments
import P256.Proofs.PublicKeyWrapper.Compute.Call

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.PublicKeyWrapper P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

/-- The public-point routine's scalar, affine output and stack reserve are
the ones used by its raw P-256 contract at 0x10e6f0. -/
abbrev PublicPointRows : Prop :=
  ∀ d : Nat, NestedRows 0x10e6f0 65 3352 (fun s => [registerRegion s .rsi 32])
    (fun s b => CalleePre s b 0x10e6f0 32 65 3352 ∧ Nat256At s (s.regValue .rsi) d)
    (fun s t => P256.Proofs.Sec1.AffineAt t (s.regValue .rdi) (Points.mul d Operations.domain.G))

theorem publicAfterPoint (point : PublicPointRows) {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ j t, Advances (returnBoundary initial) j initial t ∧ State initial t 344 ∧ t.RIP = 0x101fb1 ∧
      t.regValue .r15 = stackPtr initial-120 ∧
      P256.Proofs.Sec1.AffineAt t (stackPtr initial-120) (Points.mul (Arith.uint input) Operations.domain.G) ∧
      P256At (w := .publicKey) rfl v j 0x101fb1 (fun _ => False) := by
  obtain ⟨a,path,st,ip,source,dest,saved,natural,base⟩ := publicPointSetup v rc ep call entry machine valid obs fp src
  have raw := valid.choose_spec
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  have stack := stackOfValid .publicKey valid
  obtain ⟨c,one,stC,cs,cd,cr,word,pre,scalar⟩ :=
    Compute.point_entry raw st (outer_boundary raw machine.2 machine.1) ip source dest saved natural
  have location : StackPush.Located table _ _ _ _ _ _ 398 GuardOp.live 0x101fac 344 :=
    ⟨base.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact ⟨ip,st.rsp⟩⟩
  have pushed := location.push key v rc ep call machine valid fp src (target := 0x10e6f0) (value := .imm 0x101fb1)
    (StackPush.register rfl rfl rfl) (fun a hit tab => call_stack_avoids raw a hit (.inr tab)) (by decide) (by decide)
  have atPoint : PublicAt v 399 0x10e6f0 := ⟨pushed.paired,fun here => (pushed.position here).1⟩
  have reads := stackArgumentCovers (bytes := 32) (off := 344) .publicKey v rc ep call stack fp src cs
    (by decide) (by decide)
  obtain ⟨length,t,run,result,affine,after⟩ := point (Arith.uint input) .publicKey rfl input v rc ep call machine
    valid fp src (path.trans one) (nestedEntry atPoint) ⟨pre,scalar⟩
    (by intro r hr; rw [List.mem_singleton.mp hr]; exact reads)
    (by intro a hit; rcases hit with out | temp
        · exact stackArgumentInside (off := 120) .publicKey v call stack cd (by decide) (by decide) out
        · exact nestedStackInsideEntry .publicKey v stack stC.rsp (by decide) (by decide) temp)
  rw [word] at after
  exact ⟨399+length,t,(path.trans one).trans run,
    stC.after_callee raw result cd (by decide) (by decide) (by decide) (by decide),
    result.rip.trans word,(result.calleeSaved .r15 (by simp)).trans cr,cd ▸ affine,after⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
