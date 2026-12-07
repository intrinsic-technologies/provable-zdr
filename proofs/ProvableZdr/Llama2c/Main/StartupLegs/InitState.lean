import ProvableZdr.Llama2c.Main.StartupLegs.InitEvidence
import ProvableZdr.Llama2c.Main.StartupLegs.InitTrace
import ProvableZdr.Llama2c.Main.StartupLegs.TaskView

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup ProvableZdr.Llama2c.Main.Startup.Status Spec Concrete CallLegs

structure InitPoint (l : Launch) (c : Musl.InitLibcCall) (ds : List Decision) (x : State Img.image) : Prop where
  input : Input l.initial c
  trace : InitTrace l ds
  state : x.machine = atPrefix l ds
  physical : Physical l x.machine
  es : fswES x.machine.FP87_Status = 0

structure InitUser (l : Launch) (x : State Img.image) (t : Thread KernelData) : Prop where
  agrees : Agrees Img.instrs.lifting x
  running : Running x l.tid t
  only : OnlyTask x.machine l.tid
  scope : Scope.inside t
  caller : StackAt callerMask t.fn t.stack

structure InitWait (l : Launch) (c : Musl.InitLibcCall) (n : Nat) (rs : List (KernelState × Decision))
    (x : State Img.image) where
  args : CFG.Values Value Reg.count
  fn : Func KernelData
  name : Sym
  site : Nat
  cont : Nat
  frames : List (Frame KernelData)
  predicate : KernelData → Prop
  regs : CFG.Values Value Reg.count
  previous : KernelData
  pending : CallAt Img.instrs.lifting l.tid args fn name site cont frames predicate x regs previous
  keep : ExpiryKeeps predicate
  syscall : SysCall Img.image name fn site cont
  block : ∃ b, fn.blocks cont = some b
  scope : name ∈ Scope.names ∧ Scope.stackOk frames
  caller : StackAt callerMask name frames
  replies : ∀ y reg k, CallAt Img.instrs.lifting l.tid args fn name site cont frames predicate y reg k →
    ReplyEvery Img.instrs.knows l.tid y
  resume : ∀ y reg k a z v, CallAt Img.instrs.lifting l.tid args fn name site cont frames predicate y reg k →
    Status.vm.step y (.reply a) = .next z [] → Running z l.tid v →
    InitSteps l c n (rs ++ [(y.machine,.reply a)]) v

inductive InitState (l : Launch) : List Decision → Nat → Prop where
  | run {ds c x t n rs} (point : InitPoint l c ds x) (user : InitUser l x t)
      (path : InitSteps l c n rs t) : InitState l ds (n + armedCount x.machine.external)
  | wait {ds c x n rs} (point : InitPoint l c ds x) (w : InitWait l c n rs x) :
      InitState l ds (n+1 + armedCount x.machine.external)

def InitEnd (l : Launch) (ds : List Decision) : Prop :=
  ∃ c x t rs, InitPoint l c ds x ∧ InitUser l x t ∧ InitDone l c rs t

theorem beginInit {l ds} (arrival : Nonempty (InitEntry l ds)) :
    ∃ n ≤ initBudget + armedCount l.initial.external, InitState l ds n := by
  obtain ⟨entry⟩ := arrival
  exact ⟨_,Nat.add_le_add_left entry.physical.kernel.armedBound _, .run
    ⟨entry.input,.ofOutside entry.outside,entry.state,entry.physical,entry.es⟩
    ⟨entry.agrees,entry.running,entry.only,entry.scope,entry.caller⟩ entry.path⟩

theorem InitPoint.next {l c ds x y d} (p : InitPoint l c ds x) (out : ¬OrdinaryTravel.HeapEntry l ds)
    (go : Engine.step P x.machine d = .next y.machine []) (phys : Physical l y.machine)
    (sw : fswES y.machine.FP87_Status = 0) : InitPoint l c (ds++[d]) y := by
  have next := p.trace.append (p.state ▸ go) out
  exact ⟨p.input,next.1,next.2.symm,phys,sw⟩

theorem InitUser.outside {l x t} (u : InitUser l x t) :
    outsideSites (Machine.ThreadContext.capture x.machine).RIP = true := by
  apply runningOutside u.agrees u.running
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ u.scope.1))

end ProvableZdr.Llama2c.Composition.Startup
