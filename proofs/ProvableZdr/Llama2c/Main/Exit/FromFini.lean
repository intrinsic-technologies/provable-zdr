import ProvableZdr.Llama2c.Main.Exit.Prologue
import ProvableZdr.Llama2c.Main.Exit.WeakWalk

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Img Spec Spec.Llama2c Composition Composition.CallLegs
open LinuxUserProofs.Musl.ExitProof (exitAt)

def BeforeFini (c : ExitCall) (u : Thread KernelData) : Prop :=
  ∃ w m, u = exitAt 8 (Fn.exit.b8 place_exit) w m [] ∧ HookRegisters c w m

/-- The twelve instructions from the physical exit cut through the weak callback.
The reached thread holds EBX, RSP, FS and DF for the destructor call. -/
theorem beforeFini {c : ExitCall} (words : EntryWords c.mem) (entry : Exit.Entry c) (slots : Exit.History.Slots c) :
    ShutdownWalk (BeforeFini c) 12 (exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem []) := by
  apply lockPrefix (k:=2) words entry slots []
  intro w held
  apply weakPrefix (k:=0) slots held []
  exact fun z m kept => .stop ⟨z,m,rfl,kept⟩

/-- A bounded shutdown path starting at the destructor call suffices for the
full exit row. Timer decisions may occur as early as the first lock instruction. -/
theorem finishFromFini {l : Launch} {endAt : Thread KernelData → Prop} {native suffix : Nat}
    (cleanup : ∀ {s c}, Here Concrete.carry l .exit s → HookAdmission s c →
      ∀ w m, HookRegisters c w m → ∃ k ≤ native,
        ShutdownWalk endAt k (exitAt 8 (Fn.exit.b8 place_exit) w m []))
    (stable : ∀ v f st dl tm, endAt v → endAt (v.withStore (expiredKernel v.cursor.store f st dl tm)))
    (finish : ∀ {x v}, Agrees instrs.lifting x → Running x l.tid v → TravelReady l x.machine →
      endAt v → ExitPath l x.machine (suffix + armedCount x.machine.external)) :
    Finish Concrete.carry l := by
  refine ⟨segmentOfToCut (12 + native + suffix + armedCount l.initial.external) ?_⟩
  intro s here
  obtain ⟨c,admits,entry,ag,run,_⟩ := entryAtCut here
  obtain ⟨k,bound,path⟩ := (beforeFini (admits.mem.symm ▸ EntryWords.atCut here) entry admits.slots).extend (cap:=native) (nextAt:=endAt) (by
    rintro _ ⟨w,m,rfl,held⟩
    exact cleanup here admits w m held)
  have count : armedCount s.external ≤ armedCount l.initial.external := by
    obtain ⟨_,_,_,rfl,cut⟩ := here.2.1
    exact cut.kernel.armedBound
  apply ExitPath.game
  apply path.toCut stable suffix finish ag run (travelAtCut here)
  change k+suffix+armedCount s.external ≤ _
  omega

end ProvableZdr.Llama2c.Main.Exit
