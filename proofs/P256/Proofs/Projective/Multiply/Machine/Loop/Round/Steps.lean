import P256.Proofs.Projective.Multiply.Machine.Loop.Call.Double
import P256.Proofs.Projective.Multiply.Machine.Loop.Call.Add
import P256.Proofs.Projective.Multiply.Machine.Loop.Round.LookupCall
import P256.Proofs.Projective.Multiply.Machine.Loop.Round.Stage
import P256.Proofs.Projective.Multiply.Machine.Basepoint.TableSteps.Copy

set_option autoImplicit false
namespace P256.Proofs.Projective.Multiply.Machine.Loop.Round
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Program Program.ScalarFrame

def regularSpans : List (Nat × Nat × Nat) :=
  [(0x103340,3,0x10334b),(0x103350,1,0x103353),(0x103358,1,0x10335b),(0x103360,1,0x103363),
   (0x103368,6,0x103380),(0x103380,3,0x10338b),(0x1033a2,2,0x1033a8),(0x1033ad,4,0x1033bb)]

structure RoundSteps [Bindings] (s origin : RamState) (b : ReturnBoundary) (atRow : Nat → BitVec 64 → Prop) : Prop where
  frame : ∀ {tick off count stop t}, (off,count,stop) ∈ regularSpans → Advances b tick origin t →
    FrameState s t 96 1400 376 → atRow tick (BitVec.ofNat 64 off) → atRow (tick+count) (BitVec.ofNat 64 stop)
  double : ∀ {tick t point} (site : CallSite 0x105d80), (site = firstDouble ∨ ∃ i, site = nextDouble i) →
    Advances b tick origin t → FrameState s t 96 1400 376 → atRow tick (Extracted.textAddress+BitVec.ofNat 64 site.offset) →
    t.RIP = Extracted.textAddress+BitVec.ofNat 64 site.offset → t.regValue .rdi = stackPtr s-336 →
    ProjectiveAt t (stackPtr s-336) point → ∃ n u, Advances b n t u ∧ atRow (tick+n) site.returnRip ∧
      PointCallResult s t u b site.returnRip 336 point.double
  add : ∀ {tick t left right}, Advances b tick origin t → FrameState s t 96 1400 376 →
    atRow tick 0x1033a8 → t.RIP = 0x1033a8 → t.regValue .rdi = stackPtr s-144 →
    t.regValue .rsi = stackPtr s-240 → ProjectiveAt t (stackPtr s-144) left → ProjectiveAt t (stackPtr s-240) right →
    ∃ n u, Advances b n t u ∧ atRow (tick+n) 0x1033ad ∧ PointCallResult s t u b roundAdd.returnRip 144 (left.add right)
  copy : ∀ {tick off src dst : Nat} {t}, (off,src,dst) ∈ [(0x338b,336,144),(0x33bb,144,336)] →
    Advances b tick origin t → t.RIP = Extracted.textAddress+BitVec.ofNat 64 off →
    P256.Proofs.Common.Instructions.RepMovsqAny.ReadyRepLoop 0x48 t 12 →
    t.regValue .rsi = stackPtr s-BitVec.ofNat 64 src → t.regValue .rdi = stackPtr s-BitVec.ofNat 64 dst →
    atRow tick (Extracted.textAddress+BitVec.ofNat 64 off) → atRow (tick+12) (Extracted.textAddress+BitVec.ofNat 64 off+3)
  digit : ∀ {tick t n point}, Advances b tick origin t → RoundState s t n 0x10338e 144 point →
    atRow tick 0x10338e → atRow (tick+4) 0x10339d
  lookup : ∀ {tick t table digit}, Advances b tick origin t → FrameState s t 96 1400 376 →
    atRow tick 0x10339d → t.RIP = 0x10339d → t.regValue .rdi = stackPtr s-240 → t.regValue .rsi = s.regValue .rsi →
    Lookup.TableAt s (s.regValue .rsi) table → (t.regValue .rdx).setWidth 8 = digit →
    ∃ n u, Advances b n t u ∧ atRow (tick+n) 0x1033a2 ∧ PointCallResult s t u b 0x1033a2 240
      (ProjectiveLookup.signedLookup table digit)
  skip : ∀ {tick t u}, Advances b tick origin t → FrameState s t 96 1400 376 → atRow tick 0x1033be →
    Advances b 4 t u → u.RIP = 0x1033ce → atRow (tick+4) 0x1033ce
  branch : ∀ {tick remaining : Nat} {t u}, Advances b tick origin t → FrameState s t 96 1400 376 → atRow tick 0x1033ce →
    Advances b 6 t u → u.RIP = (if remaining = 0 then 0x1033e9 else 0x103340) →
    atRow (tick+(if remaining = 0 then 7 else 6)) (if remaining = 0 then 0x103425 else 0x103340)

theorem RoundSteps.untracked [Bindings] {s origin : RamState} {b : ReturnBoundary}
    (pre : Pre s b) : RoundSteps s origin b (fun _ _ => True) where
  frame := by intros; trivial
  digit := by intros; trivial
  copy := by intros; trivial
  skip := by intros; trivial
  branch := by intros; trivial
  double := by
    intro tick t point site _ _ frame _ ip di input
    obtain ⟨u,result⟩ := double_call pre frame site ip di input
    obtain ⟨n,run⟩ := result.execution
    exact ⟨n,u,run,trivial,result⟩
  add := by
    intro tick t left right _ frame _ ip di si lhs rhs
    obtain ⟨u,result⟩ := add_call pre frame roundAdd ip di si lhs rhs
    obtain ⟨n,run⟩ := result.execution
    exact ⟨n,u,run,trivial,result⟩
  lookup := by
    intro tick t table digit _ frame _ ip di si input choice
    obtain ⟨u,result⟩ := lookup_call pre frame ip di si input choice
    obtain ⟨n,run⟩ := result.execution
    exact ⟨n,u,run,trivial,result⟩

end P256.Proofs.Projective.Multiply.Machine.Loop.Round
