import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Cursor
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Counter.Frame
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.StackWrites

set_option autoImplicit false

namespace Hkdf.Proofs.NewExpand.Expand.Info

open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem advanceDescriptorObserved [Bindings] {entry s : RamState} {boundary : ReturnBoundary}
    {length : Nat} {key : ByteArray}
    (pre : BodyPre entry boundary key length) (pos : 0 < length) (limit : length ≤ 8160)
    (saved : SavedFrame entry s boundary length) (short : Bool)
    (pc : s.RIP = if short then 0x2000f70f else 0x2000f7de) :
    ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
      t.RIP = (if s.regValue .r13 + 16 = slot s 440 then 0x2000f8a0 else 0x2000f721) ∧
      t.regValue .r13 = s.regValue .r13 + 16 ∧
      AgreesExcept [.reg 13,.flags,.rip] s t ∧ t.external = s.external ∧
      (fuel = 3 ∨ (short = false ∧ fuel = 4 ∧ ∃ v, Advances boundary 3 s v ∧ v.RIP = 0x2000f7f0)) := by
  have ctx := Counter.StackContext.of_pre pre pos limit
  have read : MemReadable s (rspOf s + 440) 8 := by
    rw [show rspOf s = Counter.base entry from saved.sp]
    exact Counter.read_stack ctx saved.toRunning (off := 440) (by decide) (by decide)
  have stages : ∃ fuel t, Advances boundary fuel s t ∧ ReadyToStep t ∧
      t.RIP = (if s.regValue .r13 + 16 = slot s 440 then 0x2000f8a0 else 0x2000f721) ∧
      t.regValue .r13 = s.regValue .r13 + 16 ∧
      AgreesExcept [.reg 13,.flags,.rip] s t ∧ t.external = s.external ∧
      (fuel = 3 ∨ (short = false ∧ fuel = 4 ∧ ∃ v, Advances boundary 3 s v ∧ v.RIP = 0x2000f7f0)) := by
    cases short
    · obtain ⟨n,t,run,ready,count,next,cursor,ag,m,mid⟩ := finishCompressedObserved boundary
        (supportedMachine_readyToStep saved.machine) saved.loaded pc read ctx.outside
      refine ⟨n,t,run,ready,next,cursor,ag,m,?_⟩
      split at count
      · exact .inr ⟨rfl,count,mid count⟩
      · exact .inl count
    · obtain ⟨t,run,ready,next,cursor,ag,m⟩ := finishShort boundary
        (supportedMachine_readyToStep saved.machine) saved.loaded pc read ctx.outside
      exact ⟨3,t,run,ready,next,cursor,ag,m,.inl rfl⟩
  obtain ⟨fuel,t,run,ready,next,cursor,ag,mem,middle⟩ := stages
  have writes : StackWrites [.reg 13, .flags, .rip] (stackPtr s) [] := by
    intro c member a cover
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact cover.elim
  exact ⟨fuel,t,run,(StackWrites.saved pre pos limit saved run ready ag writes
    (by decide) (by decide)).1,next,cursor,ag,mem,middle⟩

theorem advanceDescriptor [Bindings] {entry s : RamState} {boundary : ReturnBoundary}
    {length : Nat} {key : ByteArray}
    (pre : BodyPre entry boundary key length) (pos : 0 < length) (limit : length ≤ 8160)
    (saved : SavedFrame entry s boundary length) (short : Bool)
    (pc : s.RIP = if short then 0x2000f70f else 0x2000f7de) :
    ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
      t.RIP = (if s.regValue .r13 + 16 = slot s 440 then 0x2000f8a0 else 0x2000f721) ∧
      t.regValue .r13 = s.regValue .r13 + 16 ∧
      AgreesExcept [.reg 13,.flags,.rip] s t ∧ t.external = s.external := by
  obtain ⟨n,t,run,sv,next,cursor,ag,mem,_⟩ := advanceDescriptorObserved pre pos limit saved short pc
  exact ⟨n,t,run,sv,next,cursor,ag,mem⟩

end Hkdf.Proofs.NewExpand.Expand.Info
