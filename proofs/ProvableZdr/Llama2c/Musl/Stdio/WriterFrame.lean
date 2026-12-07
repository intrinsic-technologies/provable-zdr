import ProvableZdr.Llama2c.Musl.Stdio.WriterCase

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- On first use, the outer stdout call also writes the callback pointer,
ioctl buffer, line mode, and nested writer's return address. -/
structure StdoutWrite.Away (a : StdoutWrite.Activation) (p : Ptr) (n : Nat) : Prop where
  outer : ∀ r∈StdoutWrite.writes a.caller, Apart a.caller.mem p n r.1 r.2
  inner : ∀ tid before raw k m, StdoutWrite.AfterIoctl a.caller a.space tid before raw k m → ∀ child,
    StdoutWrite.Child a.caller raw m child → ∀ r∈WriteRequest.footprint child, Apart child.mem p n r.1 r.2

theorem StdoutWrite.Child.prefixLoad {a : StdoutWrite.Activation} {tid before raw k m child}
    (io : AfterIoctl a.caller a.space tid before raw k m) (sub : Child a.caller raw m child)
    (window : Window a.caller a.space) (p : Ptr) (n : Nat) (low : p.toNat+n/8≤Memory.userLimit)
    (away : ∀ r∈writes a.caller, Apart a.caller.mem p (n/8) r.1 r.2) :
    memLoad child.mem p n=memLoad a.caller.mem p n := by
  have mem := io.memory window
  have prefix_ := mem.2 p n low (away (word a.caller.args 7+72,8) (by simp [writes])) (away (a.caller.rsp-16,8) (by simp [writes]))
  have mode : KeptBytes m (lineMode a.caller raw m) [(word a.caller.args 7+144,4)] := by
    unfold lineMode; split
    · exact KeptBytes.refl _ _
    · exact KeptBytes.store ..
  have joined := mode.trans (KeptBytes.store (lineMode a.caller raw m) (a.caller.rsp-32) (0x40f15a : Ptr))
  rw [sub.memory]
  apply Eq.trans _ prefix_
  apply joined.load low
  intro w hw
  apply Apart.of_space' mem.1
  apply away
  simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl <;> simp [writes]

set_option maxHeartbeats 800000 in
theorem StdoutWrite.Post.keeps {a o rs} (post : StdoutWrite.Post a o rs) (ready : StdoutWrite.Ready a) :
    Memory.space o.store=Memory.space a.caller.mem ∧ ∀ (p : Ptr) (n : Nat), p.toNat+n/8≤Memory.userLimit →
      StdoutWrite.Away a p (n/8) → memLoad o.store p n=memLoad a.caller.mem p n := by
  obtain ⟨_,before,_,tid,raw,k,m,child,mid,_,_,_,io,sub,body,_,store⟩ := post
  obtain ⟨rd,_⟩ := ready.child _ _ _ _ _ io child sub
  have ret := body.boundary rd
  have childView := (ready.childMemory io sub).2.1
  rw [store]
  refine ⟨ret.2.1.trans childView,?_⟩
  intro p n low apart
  have call : memLoad mid.store p n=memLoad child.mem p n := ret.2.2.2 p n low (apart.inner _ _ _ _ _ io _ sub)
  exact call.trans (sub.prefixLoad io ready.window p n low apart.outer)

namespace WriterCase

def Away : (first : Bool) → Activation first → Ptr → Nat → Prop
  | false,a,p,n => ∀ w∈WriteRequest.footprint a.caller, Apart a.caller.mem p n w.1 w.2
  | true,a,p,n => StdoutWrite.Away a p n

theorem keeps {first a o rs} (r : ready first a) (h : post first a o rs) :
    Memory.space o.store=Memory.space (caller first a).mem ∧ ∀ (p : Ptr) (n : Nat), p.toNat+n/8≤Memory.userLimit →
      Away first a p (n/8) → memLoad o.store p n=memLoad (caller first a).mem p n := by
  cases first
  · have b := (show WriteRequest.Post _ _ _ from h).boundary r
    exact ⟨b.2.1,b.2.2.2⟩
  · exact (show StdoutWrite.Post _ _ _ from h).keeps r

end WriterCase
end ProvableZdr.Llama2c.Musl.Stdio
