import ProvableZdr.Gate.Proof.Crypto.Hkdf.MemcpyPrefix
import ProvableZdr.Gate.Proof.Crypto.Hkdf.CopyPhaseStep
import ProvableZdr.Gate.Proof.Crypto.Hkdf.CopyRegisters
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortOperands
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortReturn

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Spec Spec.Gate
open CryptoBridge.P256Body (CopySite)
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem ShortCopy.returnedSP {initial b key entry dest} (c : ShortCopy initial b key entry dest) :
    stackPtr c.returned = dest := by
  have code := programText_slice (programLoaded_codeIn c.finished.loaded) 0x16389 [0xe9,0xab,0x02,0x00,0x00]
    (by decide) (by decide +kernel)
  obtain ⟨t,step,_,held⟩ := (jmp_rel32_effect_step 0x20016389 0x2ab (by decide)).advances
    (supportedMachine_readyToStep c.finished.machine) code c.continuation
    (boundary_ne_program c.ctx.outerBoundary (inProgram_of_textOffset 0x16639 (by decide)))
  cases Option.some.inj (c.finalJump.symm.trans step)
  have same : stackPtr c.output = stackPtr c.returned := held.agrees.read (n := 64) (r := 4) (by simp)
  exact same.symm.trans (c.ready.rsp.trans (c.localBlock.symm.trans c.dest))

/-- The memcpy invocation paired from its indirect CALL, through each REP and
its own RET, to the first instruction of the key helper's output copy. -/
theorem shortCopyPrefix {w h e ret state initial f g n m entry depth bytes} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (c : ShortCopy initial (returnBoundary initial) bytes entry (stackPtr initial - BitVec.ofNat 64 depth))
    (fits : bytes.size ≤ 64) (stackFit : depth+8 ≤ w.stackBudget)
    (source : ∀ j < bytes.size, v.watch (rsi.read c.copy + BitVec.ofNat 64 j))
    (dest : ∀ a, (Component.mem (rdi.read c.copy) bytes.size).Covers a → frame w e a.toNat)
    (called : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after entry GuardOp.live 0x2000dd60 (depth+8)) :
    RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (entry+shortMemcpySteps bytes.size+1) 0x20016639 GuardOp.live := by
  have outSP := c.returnedSP
  have oldSP : stackPtr c.copy = stackPtr initial - BitVec.ofNat 64 (depth+8) := by
    have sp : stackPtr c.returned = stackPtr c.copy + 8 := c.finished.rsp
    rw [BitVec.ofNat_add,← BitVec.sub_sub]
    exact (BitVec.add_sub_cancel _ (8 : BitVec 64)).symm.trans (congrArg (· - 8) (sp.symm.trans outSP))
  have past := memcpyPrefix key image v dep ep call machine valid fp src c.pre c.length (by omega) c.entered
    oldSP stackFit source dest called
  have cont : (returnBoundary c.copy).rip = 0x20016389 := c.finished.rip.symm.trans c.continuation
  rw [cont,c.alignedSteps] at past
  have jump : (GuardOp.branch .jump 5 0x2ab).Registered (keyBodyTable w key) 0x20016389 := by
    cases w <;> first | exact GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl | contradiction
  constructor
  · apply PairedPrefix.extend src past.paired (by omega)
    intro j r p k here lo hi rd i
    obtain rfl : j = entry+shortMemcpySteps bytes.size := by omega
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    exact GuardOp.reached key v dep ep call machine valid fp src here jump
      (cur.fullCPU.rip.symm.trans (past.position here).1) rd i
  · intro r p k here
    rw [← c.alignedSteps] at here
    cases Option.some.inj (here.rawAdvances.1.symm.trans ((c.entered.trans c.elapsed).trans c.finalJump))
    exact c.ready.rip

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
