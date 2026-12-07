import ProvableZdr.Llama2c.Main.StartupLegs.Decode
import ProvableZdr.Llama2c.Main.StartupLegs.Ordinary
import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Tables
import ProvableZdr.Llama2c.Main.StartupLegs.ParserPath
import ProvableZdr.Llama2c.Main.Startup.InstructionConversions

namespace ProvableZdr.Llama2c.Composition.Startup

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main Spec Concrete CallLegs

/-- The libc-to-main call captured at the prefix used by the parser. -/
structure Parsing (l : Launch) (ds : List Decision) (H : Mallocng.HeapState) where
  call : Call
  origin : State Img.image
  thread : Thread KernelData
  ptr : Fin 12 → BitVec 64
  cut : CutState l .main ds H
  here : Here carry l .main (atPrefix l ds)
  state : origin.machine = atPrefix l ds
  agrees : Agrees Img.instrs.lifting origin
  running : Running origin l.tid thread
  entry : Thread.enterFn Img.image "main" call.args call.mem thread.stack = some thread
  geometry : Argv.Geometry call (reg l.initial .rsp) ptr
  argc : word call.args 7 = 12
  stack : call.rsp = reg l.initial .rsp - 56
  aligned : call.rsp.toNat % 16 = 8
  df : call.args[22].get 1 = 0
  fs : word call.args 53 = 0x418078
  controls : Temperature.Controls call.args

theorem Parsing.ready {l ds H} (a : Parsing l ds H) : Argv.Ready a.call :=
  a.geometry.ready (by rw [a.argc]; decide) a.controls

def Parsing.completed {l ds H} (a : Parsing l ds H) (u : Thread KernelData) : Prop :=
  ∃ w m k, Argv.At a.call 5 w m ∧ TimersExpired m k ∧
    u = (Argv.head 5 w k).withStack a.thread.stack

theorem Parsing.expire {l ds H} (a : Parsing l ds H) {u file opened st dl} (tm)
    (done_ : a.completed u) (found : u.cursor.store.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .timerfd st) (armed : st.timer = .armed dl) :
    a.completed (u.withStore (expiredKernel u.cursor.store file st dl tm)) := by
  obtain ⟨w,m,k,parsed,times,rfl⟩ := done_
  exact ⟨w,m,_,parsed,times.appendExpiry tm found target armed,rfl⟩

/-- Admission to the ordinary all-decisions walker. The continuation receives
    the post at the actual terminal state and the exact consumed decision list. -/
theorem Parsing.span {l ds H} (a : Parsing l ds H)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (finish : ∀ {turns x t}, OutsidePrefix l ds turns → x.machine = atPrefix l (ds ++ turns) →
      Physical l x.machine → Agrees Img.instrs.lifting x → Running x l.tid t → a.completed t →
      SiteBoundary l .parsed (ds ++ turns)) :
    ∃ n ≤ 678 + armedCount l.initial.external, SpanState l .parsed parserFns ds n := by
  obtain ⟨w,m,parsed,n,le,walk⟩ := Argv.parsedInScope a.ready a.entry
  let post : SpanPost l .parsed ds := ⟨a.completed,a.expire,finish⟩
  have slot : MainSlot l ds H (atPrefix l ds) := a.cut.extra
  have physical : Physical l (atPrefix l ds) :=
    ⟨a.here.1.2.2,a.here.2.2.1,a.cut.kernel,
      (inodesUnmappedAtLaunch l).of_view slot.space a.cut.kernel.fileSystem,slot.space,slot.singleSpace⟩
  refine ⟨n+armedCount a.origin.machine.external,?_,ds,[],post,a.origin,a.thread,_,n,
    by simp,OutsidePrefix.start ex,a.state,a.state ▸ physical,a.agrees,a.running,
    a.state ▸ a.here.2.1.onlyTask,walk,⟨w,m,m,parsed,.refl _,rfl⟩,rfl⟩
  rw [a.state]
  exact Nat.add_le_add le a.cut.kernel.armedBound

theorem parserRanked (l : Launch) : RankedWalk l .parsed (SpanState l .parsed parserFns) :=
  ordinaryRanked (l:=l) (b:=.parsed) (names:=parserFns) Locality.parserTable
    (fun _ m => List.mem_append_right _ m)
    (fun ag run member i => observedRun i (ProvableZdr.Llama2c.Main.Startup.Instruction.parserAllowed ag run member))

end ProvableZdr.Llama2c.Composition.Startup
