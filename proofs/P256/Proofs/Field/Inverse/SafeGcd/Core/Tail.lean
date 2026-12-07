import P256.Proofs.Field.Inverse.SafeGcd.Core.Tail.Return
import P256.Proofs.Field.Inverse.SafeGcd.Core.Tail.Prefix
import P256.Proofs.Field.Inverse.SafeGcd.Core.Tail.Call

namespace P256.Proofs.Field.Inverse.SafeGcd.Core

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.Refine X86Proofs.PreVMRefine Prelude

theorem outcome [Bindings] {code : CodeMap}
    (hcode : ∀ x ∈ Machine.fnCode, x ∈ code)
    {initial : RamState} {fr : Activation} {controls : RamState} {p : Inputs} {boundary : ReturnBoundary}
    (hready : EntryReady code initial) (hrip : initial.RIP = 0x111b70)
    (hframe : RamWriteFrame fr.original initial.external [fr.region, outputRegion fr])
    (hout : ReturnOutside boundary code)
    (hcore : Atom.All code (Machine.lifted.locationOf .l117650 initial).arguments
      initial.external (Prefix.atoms .entry fr controls p)) :
    ∃ fuel final, ((Advances boundary fuel initial final ∧ ¬ AtBoundary boundary final) ∨
      Returns boundary fuel initial final) ∧ EntryReady code final ∧
      Machine.Core.Post fr [outputRegion fr] final ∧
      WordsAt final.external fr.rdi 64 (resultWords p) ∧
      memLoad final.external (fr.rdi + 32) 8 = resultChoice p ∧
      Readable final.external fr.rdi 33 ∧ final.MXCSR = controls.MXCSR ∧ final.FP87_Control = controls.FP87_Control := by
  obtain ⟨n1, s1, e1, ready1, rip1, frame1, atoms1⟩ :=
    Loop.initialized hcode hready hrip hframe hout hcore
  obtain ⟨n2, s2, e2, ready2, rip2, frame2, atoms2⟩ :=
    Tail.Prefix.advances hcode ready1 rip1 frame1 hout atoms1
  obtain ⟨n3, s3, e3, ready3, rip3, frame3, atoms3⟩ :=
    Tail.correction_call hcode ready2 rip2 frame2 hout atoms2
  obtain ⟨n4, s4, e4, ready4, post, hw, hc, hr, mx, fc⟩ :=
    Tail.finish_outcome hcode ready3 rip3 frame3 hout atoms3
  refine ⟨n1+n2+n3+n4, s4, ?_,
    ready4, post, hw, hc, hr, mx, fc⟩
  rcases e4 with ⟨adv,away⟩ | returned
  · exact .inl ⟨((e1.trans e2).trans e3).trans adv,away⟩
  · exact .inr (((e1.trans e2).trans e3).returns returned)

theorem advances [Bindings] {code : CodeMap}
    (hcode : ∀ x ∈ Machine.fnCode, x ∈ code)
    {initial : RamState} {fr : Activation} {controls : RamState} {p : Inputs} {boundary : ReturnBoundary}
    (hready : EntryReady code initial) (hrip : initial.RIP = 0x111b70)
    (hframe : RamWriteFrame fr.original initial.external [fr.region, outputRegion fr])
    (hout : ReturnOutside boundary code) (hoff : fr.ret ≠ boundary.rip ∨ fr.rsp + 8 ≠ boundary.rsp)
    (hcore : Atom.All code (Machine.lifted.locationOf .l117650 initial).arguments
      initial.external (Prefix.atoms .entry fr controls p)) :
    ∃ fuel final, Advances boundary fuel initial final ∧ EntryReady code final ∧
      Machine.Core.Post fr [outputRegion fr] final ∧
      WordsAt final.external fr.rdi 64 (resultWords p) ∧
      memLoad final.external (fr.rdi + 32) 8 = resultChoice p ∧
      Readable final.external fr.rdi 33 ∧ final.MXCSR = controls.MXCSR ∧ final.FP87_Control = controls.FP87_Control := by
  obtain ⟨fuel,final,run,ready,post,rest⟩ := outcome hcode hready hrip hframe hout hcore
  refine ⟨fuel,final,?_,ready,post,rest⟩
  apply (run.resolve_right ?_).1
  intro returned
  have atRet := Returns.atBoundary returned
  rcases hoff with ip | sp
  · exact ip (post.rip.symm.trans atRet.1)
  · exact sp ((Value.eq_bits post.rsp).symm.trans atRet.2)

end P256.Proofs.Field.Inverse.SafeGcd.Core
