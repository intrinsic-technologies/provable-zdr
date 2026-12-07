import ProvableZdr.Mallocng.ScratchDepth.Interior.FinalReturn
import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Walk
import ProvableZdr.Llama2c.Main.Startup.StatusScope
import ProvableZdr.Llama2c.Main.Startup.StatusInitializer
import ProvableZdr.Mallocng.ScratchDepth.Interior.DeferredExpiry
import ProvableZdr.Mallocng.ScratchDepth.Interior.CallTransport

namespace ProvableZdr.Llama2c.Composition.Startup

open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main.Startup ProvableZdr.Llama2c.Main.Startup.Status Mallocng.ScratchDepth.Interior

/-- A native completion on the same thread, with any intervening armed expiries
    recorded in its store. The reply transcript is common to both threads. -/
def AfterTimers {α : Type} (Q : List α → Thread KernelData → Prop)
    (rs : List α) (actual : Thread KernelData) : Prop :=
  ∃ source, Q rs source ∧ Shifted source actual

private theorem shifts {a b c : Thread KernelData} (left : Shifted a b)
    (right : Shifted b c) : Shifted a c := by
  obtain ⟨m,early,rfl⟩ := left
  obtain ⟨k,late,rfl⟩ := right
  have compose {p q r : KernelData} (pq : TimersExpired p q) (qr : TimersExpired q r) :
      TimersExpired p r := by
    induction pq with
    | refl => exact qr
    | expire tm found target armed _ ih => exact .expire tm found target armed (ih qr)
  exact ⟨k,compose early late,rfl⟩

/-- Replay a residual initializer proof at the identical instruction budget on
    the actual VM thread. The syscall constructor already quantifies over the
    chosen pending VM and its eventual reply. -/
theorem restartInit {α : Type} {obs : KernelState → Decision → List α}
    {tid n rs t} {Q : List α → Thread KernelData → Prop}
    (blocks : Locality.Table Scope.names)
    (path : CallSteps Img.instrs.lifting tid obs ExpiryKeeps (AfterTimers Q) n rs t)
    {actual} {x : State Img.image} (shift : Shifted t actual) (ag : Agrees Img.instrs.lifting x)
    (run : Running x tid actual) (scope : Scope.inside actual) :
    CallSteps Img.instrs.lifting tid obs ExpiryKeeps (AfterTimers Q) n rs actual := by
  induction path generalizing actual x with
  | stop end_ =>
    obtain ⟨u,post,prior⟩ := end_
    exact .stop ⟨u,post,shifts prior shift⟩
  | @step n acc src u next _ ih =>
    have rel := (runningRel ag run).boundary
    have body := blocks.cursor rel scope.1
    have original : ExpiryLocal Img.code src.cursor.body := by
      obtain ⟨_,_,rfl⟩ := shift
      exact body
    obtain ⟨v,go,shifted⟩ := shift.next original next
    obtain ⟨_,_,rv,av⟩ := Img.instrs.run_step go ag run {}
    exact .step go (ih shifted av rv (Scope.next rel scope go))
  | @call n acc src args store f F site cont stack P keep inst sys ready every resume _ =>
    obtain ⟨k,times,rfl⟩ := shift
    have rel : ThreadAt Img.instrs 0 src x.machine := (runningRel ag run).boundary
    exact .call P keep (syscall_store rel inst sys k) sys (keep.along times ready) every resume

/-- Start from the native musl invariant and preserve its exact transcript
    and rank through the timer history before the first initializer instruction. -/
theorem initAtShift {s c tid Inv n rs t actual} {x : State Img.image}
    (blocks : Locality.Table Scope.names) (game : InitProgress s c tid Inv) (live : Inv n rs t)
    (shift : Shifted t actual) (ag : Agrees Img.instrs.lifting x) (run : Running x tid actual)
    (scope : Scope.inside actual) :
    CallSteps Img.instrs.lifting tid replyHistory ExpiryKeeps
      (AfterTimers (fun rs u => ∃ o, ReturnThread Img.image [] o u ∧ Initialized s c o rs)) n rs actual :=
  restartInit blocks ((game.next.callSteps n rs t live).imp
    (fun _ u post => ⟨u,post,Shifted.start u⟩)) shift ag run scope

/-- Restore the initializer's actual RET after any final timer notifications.
    The original output retains the musl postcondition and the actual output
    has the same tag and values with precisely the intervening expiry history. -/
theorem initReturned {s c tid rs actual} {x : State Img.image}
    (blocks : Locality.Table Scope.names) (ag : Agrees Img.instrs.lifting x)
    (run : Running x tid actual) (scope : Scope.inside actual)
    (finished : AfterTimers (fun rs u => ∃ o, ReturnThread Img.image [] o u ∧ Initialized s c o rs) rs actual) :
    ∃ o k, Initialized s c o rs ∧ TimersExpired o.store k ∧
      ReturnThread Img.image [] {o with store := k} actual := by
  obtain ⟨u,⟨o,ret,init⟩,shift⟩ := finished
  have local_ := blocks.cursor (runningRel ag run).boundary scope.1
  have body : ExpiryLocal Img.code u.cursor.body := by
    obtain ⟨_,_,rfl⟩ := shift
    exact local_
  obtain ⟨k,times,real⟩ := shift.returnedStore body ret
  exact ⟨o,k,init,times,real⟩

end ProvableZdr.Llama2c.Composition.Startup
