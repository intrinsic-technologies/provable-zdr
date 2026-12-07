import ProvableZdr.Llama2c.Musl.Stdio.WriteFileFields

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- On first use, the outer stdout call also writes the callback pointer,
ioctl buffer, line mode, and nested writer's return address. -/
structure StdoutWrite.PreciseAway (a : StdoutWrite.Activation) (p : Ptr) (n : Nat) : Prop where
  outer : ∀ r∈StdoutWrite.writes a.caller, Apart a.caller.mem p n r.1 r.2
  inner : ∀ tid before raw k m, StdoutWrite.AfterIoctl a.caller a.space tid before raw k m → ∀ child,
    StdoutWrite.Child a.caller raw m child → ∀ r∈WriteRequest.preciseWrites child, Apart child.mem p n r.1 r.2

set_option maxHeartbeats 800000 in
theorem StdoutWrite.Post.preciseLoad {a o rs} (post : StdoutWrite.Post a o rs) (ready : StdoutWrite.Ready a) :
    Memory.space o.store=Memory.space a.caller.mem ∧ ∀ (p : Ptr) (n : Nat), p.toNat+n/8≤Memory.userLimit →
      StdoutWrite.PreciseAway a p (n/8) → memLoad o.store p n=memLoad a.caller.mem p n := by
  obtain ⟨_,before,_,tid,raw,k,m,child,mid,_,_,_,io,sub,body,_,store⟩ := post
  obtain ⟨rd,_⟩ := ready.child _ _ _ _ _ io child sub
  have ret := body.boundary rd
  have childView := (ready.childMemory io sub).2.1
  rw [store]
  refine ⟨ret.2.1.trans childView,?_⟩
  intro p n low apart
  have call : memLoad mid.store p n=memLoad child.mem p n := body.precise rd p n low (apart.inner _ _ _ _ _ io _ sub)
  exact call.trans (sub.prefixLoad io ready.window p n low apart.outer)

namespace WriterCase

def PreciseAway : (first : Bool) → Activation first → Ptr → Nat → Prop
  | false,a,p,n => ∀ w∈WriteRequest.preciseWrites a.caller, Apart a.caller.mem p n w.1 w.2
  | true,a,p,n => StdoutWrite.PreciseAway a p n

theorem preciseLoad {first a o rs} (r : ready first a) (h : post first a o rs) :
    Memory.space o.store=Memory.space (caller first a).mem ∧ ∀ (p : Ptr) (n : Nat), p.toNat+n/8≤Memory.userLimit →
      PreciseAway first a p (n/8) → memLoad o.store p n=memLoad (caller first a).mem p n := by
  cases first
  · have b := (show WriteRequest.Post _ _ _ from h).boundary r
    exact ⟨b.2.1,(show WriteRequest.Post _ _ _ from h).precise r⟩
  · exact (show StdoutWrite.Post _ _ _ from h).preciseLoad r

end WriterCase
end ProvableZdr.Llama2c.Musl.Stdio
