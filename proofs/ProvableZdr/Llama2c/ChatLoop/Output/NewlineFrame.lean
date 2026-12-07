import ProvableZdr.Llama2c.ChatLoop.Output.NewlineCost
import ProvableZdr.Llama2c.Musl.Stdio.WriterFrame

namespace ProvableZdr.Llama2c.ChatLoop.Output.Newline
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs
open Musl.Stdio

inductive Result (c : Call) (o : Overflow.Out) : Overflow.History → Prop
  | buffered (post : Putchar.BufferedPost c o) : Result c o []
  | slow (post : Putchar.slowBufferSpec.post c o) : Result c o []
  | writer (first : Bool) {rs} (post : Putchar.WritePost c first o rs) : Result c o rs

def Outside (m : KernelData) (p : Ptr) (n : Nat) (ranges : List Range) :=
  ∀ w ∈ ranges, Apart m p n w.1 w.2

/-- A caller word can survive all three putchar paths, including the
    activation-specific scratch and errno footprint of the reached writer. -/
structure Protected (c : Call) (p : Ptr) (n : Nat) : Prop where
  direct : Outside c.mem p n (Putchar.writes c)
  setup : ∀ inner, Putchar.Tail c inner → Outside inner.mem p n (Overflow.setupWrites inner)
  put : ∀ inner, Putchar.Tail c inner → Outside inner.mem p n (Overflow.putWrites inner)
  push : ∀ inner, Putchar.Tail c inner → Apart inner.mem p n (Overflow.childSlot inner) 8
  writer : ∀ inner, Putchar.Tail c inner → ∀ first v (a : WriterCase.Activation first), Overflow.Live inner v →
    Overflow.WriterChild inner v (Overflow.setup inner) (WriterCase.caller first a) →
    WriterCase.ready first a → WriterCase.Away first a p n

theorem Result.space {c o rs} (result : Result c o rs) : Memory.space o.store=Memory.space c.mem := by
  cases result with
  | buffered post => exact post.memory ▸ (Putchar.frame c).space
  | slow post =>
    obtain ⟨_,_,inner,tail,body⟩ := post
    exact tail.memory ▸ body.memory ▸ ((Overflow.setupFrame inner).trans (Overflow.putFrame inner)).space
  | writer first post =>
    obtain ⟨_,_,inner,tail,_,_,v,a,mid,_,child,ready,body,_,store,_⟩ := post
    have fr := (Overflow.setupFrame inner).trans (KeptBytes.store (Overflow.setup inner) (Overflow.childSlot inner) Overflow.writePC)
    exact store ▸ tail.memory ▸ (WriterCase.keeps ready body).1.trans (child.memory ▸ fr.space)

theorem Result.load {c o rs p bits} (result : Result c o rs) (low : p.toNat+bits/8≤Memory.userLimit)
    (safe : Protected c p (bits/8)) : memLoad o.store p bits=memLoad c.mem p bits := by
  cases result with
  | buffered post => exact post.memory ▸ (Putchar.frame c).load low safe.direct
  | slow post =>
    obtain ⟨_,_,inner,tail,body⟩ := post
    have setup := Overflow.setupFrame inner
    have put := (Overflow.putFrame inner).load low (fun w hw => Apart.of_space' setup.space (safe.put inner tail w hw))
    exact body.memory ▸ tail.memory ▸ put.trans (setup.load low (safe.setup inner tail))
  | writer first post =>
    obtain ⟨_,_,inner,tail,_,_,v,a,mid,live,child,ready,body,_,store,_⟩ := post
    have setup := Overflow.setupFrame inner
    have push := KeptBytes.store (Overflow.setup inner) (Overflow.childSlot inner) Overflow.writePC
    have save := push.load low (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' setup.space (safe.push inner tail))
    have kept := (WriterCase.keeps ready body).2 p bits low (safe.writer inner tail first v a live child ready)
    rw [child.memory] at kept
    exact store ▸ tail.memory ▸ kept.trans (save.trans (setup.load low (safe.setup inner tail)))

end ProvableZdr.Llama2c.ChatLoop.Output.Newline
