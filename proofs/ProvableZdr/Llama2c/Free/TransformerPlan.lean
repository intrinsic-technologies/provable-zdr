import ProvableZdr.Llama2c.Free.ActionGame
import ProvableZdr.Llama2c.Free.State

namespace ProvableZdr.Llama2c.Free.Transformer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

structure Plan extends Free.Plan where
  classifier : BitVec 64
  mapping : BitVec 64
  length : BitVec 64
  fd : BitVec 32
  run : Nat → BitVec 64

def Plan.omit (p : Plan) : Action → Prop
  | .classifier => p.classifier=p.fields 0
  | .mapping => p.mapping=0xffffffffffffffff
  | .fd => p.fd=0xffffffff

instance (p : Plan) (a : Action) : Decidable (p.omit a) := by cases a <;> unfold Plan.omit <;> infer_instance

def Plan.value (p : Plan) : Action → BitVec 64
  | .classifier => p.classifier | .mapping => p.mapping | .fd => p.fd.setWidth 64

def balance (p : Plan) (a : Action) (old : List Range) : List Range := match a with
  | .classifier => if p.omit .classifier then old else old.filter (·.1 != p.classifier)
  | _ => old

def weightsLeft (p : Plan) := balance p .classifier (remaining p.fields p.initial.allocs 9)

structure Fields (p : Plan) (a : Action) (v : Regs) (m : KernelData) : Prop where
  value : a.arg v m=p.value a
  skips : a.Skip v m ↔ p.omit a
  length : a=.mapping → ¬a.Skip v m → memLoad m (word v 3+280) 64=p.length

def Observed (p : Plan) (a : Action) (rs : Replies) :=
  ∃ v m, Fields p a v m ∧ Action.Event a v m rs

def sameHeap (p : Plan) (H : HeapState) : (a : Action) → a.spec.Ctx → Prop
  | .classifier,c => c.H=H ∧ c.E=p.env
  | .mapping,_ | .fd,_ => True

def heapEffect (H : HeapState) : (a : Action) → a.spec.Ctx → Out → HeapState → Prop
  | .classifier,c,o,H' => HeapPost c o H' freeScratch none ∧ H'.allocs=c.H.allocs.filter (·.1 != word c.call.args 7) ∧
      BytesKept c.call.mem o.store H'.allocs
  | .mapping,_,_,H' | .fd,_,_,H' => H'=H

structure OptionalAt (p : Plan) (a : Action) (v : Regs) (m : KernelData) (H : HeapState) (prior : Replies) : Prop where
  room : a.GuardRoom v m
  fields : Fields p a v m
  skip : ∀ w, Action.Tested a v m w → a.Skip v m → p.holds (a.label+2) w m H prior
  use : ∀ w, Action.Tested a v m w → ¬a.Skip v m → Writable Img.image.code m (word w 4-8) 8 ∧
    (a=.mapping → Readable m (word w 3+280) 8) ∧ ∀ z, Action.Called a w m z →
      ∃ c : a.spec.Ctx, a.caller c=⟨z,a.pushed w m⟩ ∧ sameHeap p H a c ∧ a.spec.pre c z (a.pushed w m) ∧
      ∀ o rs, a.spec.post c o rs → SafeLog rs ∧ ∀ H', heapEffect H a c o H' →
        p.holds (a.label+2) o.values o.store H' (prior++rs)

structure Ready (p : Plan) : Prop extends PrefixReady .transformer p.toPlan where
  action : ∀ a v m H rs, p.holds a.label v m H rs → OptionalAt p a v m H rs
  tail : ∀ v m H prior, p.holds 15 v m H prior →
    Readable m (word v 4) 8 ∧ Footer p.outer v m ∧ word v 3=word p.outer.args 7 ∧
    ∀ w, TailArgs .transformer v m w → ∃ child : Free.Plan,
      child.outer=⟨w,m⟩ ∧ child.env=p.env ∧ child.initial=H ∧ child.fields=p.run ∧
      State.Ready child ∧ ∀ o rs, State.Returned child o rs → p.frame o (prior++rs)

structure Returned (p : Plan) (o : Out) (rs : Replies) : Prop where
  abi : p.outer.Returns o
  df : o.values[22].get 1=0
  quiet : ReturnTimers o.store p.tid
  safe : SafeLog rs
  frame : p.frame o rs
  heap : ∃ H, HeapInv p.env o.store H ∧ HeapSys o.store ∧ H.allocs=remaining p.run (weightsLeft p) 16
  history : ∃ prior cl un fd released child, (∃ H, Releases p.toPlan 9 H prior) ∧ Observed p .classifier cl ∧ Observed p .mapping un ∧
    Observed p .fd fd ∧ State.Returned child o released ∧ word child.outer.args 7=word p.outer.args 7+136 ∧
    rs=prior++cl++un++fd++released

def spec : CallsSpec true where
  Ctx := Plan
  pre p v m := p.outer.Holds v m ∧ Ready p
  post := Returned

end ProvableZdr.Llama2c.Free.Transformer
