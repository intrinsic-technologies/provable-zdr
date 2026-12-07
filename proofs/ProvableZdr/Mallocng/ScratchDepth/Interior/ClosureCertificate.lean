import ProvableZdr.Mallocng.ScratchDepth.Interior.ImageLayout
import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalFacts
import LinuxUserProofs.Instructions.Syscall

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

namespace ClosureCertificate

private def jump (count : Sym → Nat) (f : Sym) : Target → Bool
  | .local b => decide (b < count f)
  | .fn g => decide (0 < count g)
  | _ => false

private def call (count : Sym → Nat) (f : Sym) : Target → Bool
  | .sys | .trap => true
  | t => jump count f t

/-- Direct user transfers stay in the named closure. A count of zero excludes
    the function. The count also bounds local targets within a member. -/
def targets (count : Sym → Nat) (f : Sym) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => targets count f next
  | _, .terminate (.br e) => jump count f e.target
  | _, .terminate (.condBr _ l r) => jump count f l.target && jump count f r.target
  | _, .terminate (.switchBr _ es) => es.all fun e => jump count f e.2.target
  | _, .terminate (.switchCall _ es k) => es.all (fun e => call count f e.2.target) && jump count f k.target
  | _, .terminate (.call e k) => call count f e.target && jump count f k.target
  | _, .terminate (.ret ..) => true

end ClosureCertificate

/-- Static evidence the image owner supplies for one native call graph.
    The user PC predicate can distinguish the wrapper from every callee. -/
structure ClosureCertificate where
  count : Sym → Nat
  userPC : Sym → BitVec 64 → Prop
  blocks : ∀ {f e}, 0 < count f → image.entry f = some e →
    ∀ b body, e.func.blocks b = some body → ClosureCertificate.targets count f body = true
  addresses : ∀ {f e}, 0 < count f → image.entry f = some e → ∀ i, userPC f (e.place.pc e.fn.code i)

namespace ClosureCertificate

abbrev Member (C : ClosureCertificate) (f : Sym) : Prop := 0 < C.count f

private theorem tailTargets {count f n m} (ops : Ops (OpOn KernelData) n m) {body : Body KernelData m}
    (h : targets count f (ops.append body) = true) : targets count f body = true := by
  induction ops with
  | nil => exact h
  | letOp _ _ _ ih => exact ih h

private theorem residualTargets {count f n} (is : InstrsOn KernelData Target Target.sig n)
    (all_ : targets count f is.block = true) (i : Nat) : targets count f (is.drop i).2.block = true := by
  induction is generalizing i with
  | last => cases i <;> exact all_
  | cons _ _ _ _ tail ih =>
    cases i with
    | zero => exact all_
    | succ i => exact ih (tailTargets _ all_) i

theorem cursorTargets (C : ClosureCertificate) {t root s} (hat : ThreadAt instrs root t s) (mem : C.Member t.fn) :
    targets C.count t.fn t.cursor.body = true := by
  obtain ⟨e,found,⟨whole,block⟩,is,_,pos,bodyEq,_⟩ := hat
  have safe := C.blocks mem found _ _ block
  rw [←((instrs.fn _ _ found).block _ _ block).block] at safe
  have tail := residualTargets _ safe t.index
  rw [pos] at tail
  exact bodyEq.symm ▸ tail

theorem runningPC (C : ClosureCertificate) {x : State image} {tid t} (ag : Agrees instrs.lifting x)
    (run : Running x tid t) (mem : C.Member t.fn) : C.userPC t.fn (Machine.ThreadContext.capture x.machine).RIP := by
  obtain ⟨e,found,pc⟩ := (running_relation ag run).boundary.rip
  change C.userPC t.fn x.machine.RIP
  rw [pc]
  exact C.addresses mem found _

end ClosureCertificate
end ProvableZdr.Mallocng.ScratchDepth.Interior
