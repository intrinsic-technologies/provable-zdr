import ProvableZdr.Gate.CryptoBridge.Walk.FieldBuffers
import ProvableZdr.Gate.CryptoBridge.Walk.SchoolbookEntry
import P256.Proofs.Program.ScalarFrame.Output

namespace ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Field.Schoolbook
attribute [local instance] bodyBindings

abbrev schoolbookAddress (s : RamState) := calleeAddress s .rcx 136

theorem schoolbookMemory {w : Wrapper} {h e ret state initial f g n m s t}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (ctx : ExecutionContext s (returnBoundary initial) t)
    (left : v.Covers (registerRegion s .rsi 32)) (right : v.Covers (registerRegion s .rcx 32))
    (stack : ∀ a, (Stack.region s 136).Contains a → p256Owned w e a)
    (output : ∀ a, (registerRegion s .rdi 64).Contains a → p256Owned w e a) :
    Memory (w := w) v s 88 64 (schoolbookAddress s) := by
  exact calleeMemory v rc ep call fp src ctx.pre.toCalleePre ctx.rsp ctx.pre.rightBounded ctx.pre.rightAllocated
    (by decide) (by decide) (by decide) left right stack output

theorem schoolbookLocations {w : Wrapper} (image : (operation w).2.image = .p256) {e : Edge} {initial tick s t}
    (v : EntryView e.after initial) (entered : Advances (returnBoundary initial) tick initial s)
    (ctx : ExecutionContext s (returnBoundary initial) t) :
    Located image v (schoolbookAddress s) [(4,.scratch),(7,.output),(6,.left),(1,.right)] (tick+11) := by
  intro pair mem r q k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans ctx.execution))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ctx.rsp
  all_goals apply ctx.agrees.read (n := 64)
  all_goals simp [P256.Proofs.Common.Field.SquareRoot.Multiply.prologueComponents]

end ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
