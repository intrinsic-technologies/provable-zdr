import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerCompare
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerStackRows
import P256.Proofs.Sec1Serialize.Tail.Prepare

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Proofs.Program P256.Proofs.Sec1Serialize
attribute [local instance] bodyBindings

/-- Byte-swap both coordinates and follow the uncompressed branch to the
65-byte scratch encoding. -/
theorem serializerEncoding {h e ret state initial f g n m first j s t x y infinity live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : CalleePre s (returnBoundary initial) 0x110d70 72 65 328)
    (inside : ∀ a, (Stack.region s 328).Contains a → outerFrame w e a)
    (frame : ScalarFrame.FrameState s t 65 328 312) (rip : t.RIP = 0x110fdc) (converted : Converted t x y)
    (hx : x < Operations.domain.p) (hy : y < Operations.domain.p) (rdi : t.regValue .rdi = s.regValue .rdi)
    (mode : compressionFlag s t) (saved : (Operand.mem (stackPtr s-192) : Operand 64).read t = s.regValue .rsi)
    (flag : t.external[s.regValue .rsi+64]? = some (if infinity then 1 else 0))
    (history : ∃ n, Advances (returnBoundary initial) n s t) (base : BodyAt w key v j 0x110fdc live) :
    ∃ u, Advances (returnBoundary initial) 37 t u ∧ EncodedEntry s u (returnBoundary initial) (Points.encode (.affine x y)) infinity ∧
      BodyAt w key v (j+37) 0x1110cc (fun _ => False) := by
  have start : StackAt (w := w) (key := key) v s j 0x110fdc live 312 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact frame.rsp⟩
  have swap := StackBlock.runWithin key v rc ep call machine valid fp src entered pre.stack inside (pre.avoids _ (by simp))
    (by decide) (by decide) (forWrapper image (fun tbl => StackBlock tbl 312 328 13 0x110fdc 0x11100b) swapRows) past start
  have cmp := serializerCompare image key v rc ep call machine valid fp src entered (by omega) pre inside swap
  obtain ⟨a,fa,thirteen,effect⟩ := Prepare.prepare_swap_stage_exact pre frame rip
  obtain ⟨b,fb,two,ipB,_⟩ := Prepare.prepare_uncompressed_branch_exact pre fa effect.rip
    (Prepare.prepare_swap_compression frame mode effect)
  have toB := (toT.trans thirteen).trans two
  have branch := cmp.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 4) 2 0x35)
    (forWrapper image (fun tbl => GuardOp.Registered tbl 0x111010 _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl))
    ⟨b,toB,ipB⟩
  have loc : StackAt (w := w) (key := key) v s (j+15) 0x111047 GuardOp.live 312 :=
    ⟨branch,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toB); exact fb.rsp⟩
  have last := StackBlock.runWithin key v rc ep call machine valid fp src entered pre.stack inside (pre.avoids _ (by simp))
    (by decide) (by decide) (forWrapper image (fun tbl => StackBlock tbl 312 328 22 0x111047 0x1110cc) encodeRows) (by omega) loc
  obtain ⟨u,ran,encoded⟩ := prepare_encoding_exact pre frame rip converted hx hy rdi mode saved flag history
  exact ⟨u,ran,encoded,last.atPC⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
