import ProvableZdr.Gate.Proof.Crypto.Operation
import AesGcm.Proofs.Main

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.CFG.Refine
open _root_.AesGcm.Proofs.Machine _root_.AesGcm.Proofs.Machine.LIR _root_.AesGcm.Spec.Program
open Proof

def entryLabel : Wrapper → Label
  | .openGcm => .l101240
  | _ => .l101380

/-- The lifted return carries the very address and stack pointer selected by the caller. -/
def OutputBoundary (b : ReturnBoundary) (out : Output Value Ram Reg.count) : Prop :=
  out.tag = some ⟨64, b.rip⟩ ∧ out.values[4] = ⟨64, b.rsp⟩

private theorem output_of_frame {r : RamState} {m : FrameInfo} {code : CodeMap} {fr : Activation}
    {out : Output Value Ram Reg.count} (frame : m.Pre code fr r) (tag : out.tag = some ⟨64, fr.ret⟩)
    (atoms : Atom.All code out.values out.store (m.doneAtoms fr)) : OutputBoundary (returnBoundary r) out := by
  obtain ⟨rip, rsp⟩ := frame.returnBoundary
  exact ⟨rip.symm ▸ tag, rsp.symm ▸ atoms.1⟩

private theorem open_exec {r : RamState} {x : Crypto.GcmInput} (valid : Crypto.openOp.valid r x) :
    ∃ out, program.Exec (dialect Extracted.programImage) ⟨lifted.locationOf .l101240 r, []⟩ out ∧
      OutputBoundary (returnBoundary r) out := by
  obtain ⟨ret, frame⟩ := Entry.InPlaceDecrypt.entryFrame valid
  obtain ⟨args, mem, reach, init⟩ := Entry.InPlaceDecrypt.reaches_length_check valid frame
  by_cases enough : 16 ≤ x.data.size
  · obtain ⟨out, run, tag, atoms, _⟩ := Entry.InPlaceDecrypt.exec_with_tag valid frame args mem init enough
    exact ⟨out, Program.Exec.of_sem (reach.exec run.sem), output_of_frame frame tag atoms⟩
  · obtain ⟨working, _, _, _, typed⟩ := init
    have short : (r.regValue .r9).toNat < 16 := by
      rw [valid.lengthArgumentMatchesBuffer]
      omega
    obtain ⟨out, run, tag, atoms, _⟩ := Entry.InPlaceDecrypt.reject_exec false Extracted.programImage
      (Activation.ofEntry r aes128gcmDecryptInPlace.minStackBytes ret) args mem typed working short
    exact ⟨out, Program.Exec.of_sem (reach.exec run.sem), output_of_frame frame tag atoms⟩

private theorem seal_exec {r : RamState} {x : Crypto.GcmInput} (valid : Crypto.sealOp.valid r x) :
    ∃ out, program.Exec (dialect Extracted.programImage) ⟨lifted.locationOf .l101380 r, []⟩ out ∧
      OutputBoundary (returnBoundary r) out := by
  have call : Entry.InPlaceEncrypt.ValidCall r x.key x.nonce x.aad x.data (x.data.size+16) := .inl valid
  obtain ⟨ret, frame, args, mem, start, init⟩ := Entry.InPlaceEncrypt.reaches_core call
  obtain ⟨args', mem', _, _, body, _, post⟩ := Entry.InPlaceEncrypt.core_reaches call args mem init
  obtain ⟨out, finish, tag, atoms, _⟩ := Entry.InPlaceEncrypt.exec_of_corePost call args' mem' post
  exact ⟨out, Program.Exec.of_sem ((start.trans body).exec finish.sem), output_of_frame frame tag atoms⟩

/-- Both real gate valid-entry predicates supply a complete lifted execution
on the selected RAM, including decryption rejection. -/
theorem lifted_boundary_run (w : Wrapper) {r : RamState} (x : (Crypto.operation w).1)
    (image : (Crypto.operation w).2.image = .aesGcm) (valid : (Crypto.operation w).2.valid r x) :
    let label : Label := entryLabel w
    ∃ out, program.Exec (dialect Extracted.programImage) ⟨lifted.locationOf label r, []⟩ out ∧
      OutputBoundary (returnBoundary r) out := by
  cases w <;> first | contradiction | exact open_exec valid | exact seal_exec valid

theorem lifted_run (w : Wrapper) {r : RamState} (x : (Crypto.operation w).1)
    (image : (Crypto.operation w).2.image = .aesGcm) (valid : (Crypto.operation w).2.valid r x) :
    let label : Label := entryLabel w
    ∃ out, program.Exec (dialect Extracted.programImage) ⟨lifted.locationOf label r, []⟩ out := by
  obtain ⟨out, run, _⟩ := lifted_boundary_run w x image valid
  exact ⟨out, run⟩

theorem exec_suffix {code : CodeMap} {start s : _root_.AesGcm.CFG.CFG.State Value Ram Label signature Reg.count} {out}
    (reach : (program.sem (dialect code)).Reaches start s) (run : program.Exec (dialect code) start out) :
    program.Exec (dialect code) s out := by
  induction reach with
  | refl => exact run
  | @step x y _ edge _ ih =>
    apply ih
    change program.step (dialect code) x = .next y at edge
    cases run with
    | done finished => cases finished.symm.trans edge
    | next advance rest => obtain rfl := Outcome.next.inj (edge.symm.trans advance); exact rest

end ProvableZdr.Gate.CryptoBridge.AesGcm
