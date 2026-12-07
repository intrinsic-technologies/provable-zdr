import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ModePath
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ChatHandoff

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng

noncomputable abbrev modeStart (g : KernelState) :=
  LegPlans.Site.chat.start (argsOf (Machine.ThreadContext.capture g)) g.external []

noncomputable abbrev modeTarget (c : Call) := Inline.mode.entry c []

structure ModeRun (g : KernelState) (c : Call) (k : Nat) : Prop where
  walk : Walk k (modeStart g) (modeTarget c)
  args : LegPlans.ChatArgs (argsOf (Machine.ThreadContext.capture g)) g.external c
  ret : c.ret=0x401293
  bound : k≤79

theorem ModeSource.enter {l ds H g} (src : ModeSource l ds H g) : ∃ c k, ModeRun g c k := by
  obtain ⟨c,k,le,path,args,ret⟩ := modeWalk (outer:=[]) src.layout
  exact ⟨c,k,path,args,ret,le⟩

theorem ModeRun.inside {l ds H g c k} (run : ModeRun g c k) (src : ModeSource l ds H g)
    {j u} (path : StepsN Img.image j (modeStart g) u) (short : j<k) :
    ((u.fn="main" ∨ u.fn="strcmp") ∧ Files g.external u.cursor.store) ∧
      ExpiryLocal Img.code u.cursor.body :=
  run.walk.beforeLocal short path ⟨src.timed.kernel.filesApart,rfl,fun _ _ _ _ => rfl⟩

theorem ModeRun.sameEnd {n a u v} (one : StepsN Img.image n a u) (two : StepsN Img.image n a v) : u=v := by
  have tail := Musl.Fmt.Scan.stepsPrefix' one two (Nat.le_refl _)
  rw [Nat.sub_self] at tail
  cases tail
  rfl

/-- A fresh native walk after an interleaved timer cannot have returned to
chat before the retimed prefix, since every earlier instruction is in main or strcmp. -/
theorem ModeRun.expirePrefix {l ds H g c k u j} (run : ModeRun g c k) (src : ModeSource l ds H g)
    (path : StepsN Img.image j (modeStart g) u) (le : j≤k) (e : Expiration) (armed : e.armed g.external) :
    ∃ c' k', ModeRun (e.atState g) c' k' ∧ j≤k' ∧
      StepsN Img.image j (modeStart (e.atState g)) (u.withStore (e.apply u.cursor.store)) := by
  obtain ⟨c',k',new_⟩ := (src.expired e armed).enter
  refine ⟨c',k',new_,?_,expiredPath path (fun pre short => (run.inside src pre (by omega)).2) ..⟩
  by_cases fits : j≤k'
  · exact fits
  have early : k'<j := by omega
  exfalso
  obtain ⟨v,pre⟩ := takeSteps path k' (Nat.le_of_lt early)
  have retimed : StepsN Img.image k' (modeStart (e.atState g)) (v.withStore (e.apply v.cursor.store)) :=
    expiredPath pre (fun q h => (run.inside src q (by omega)).2) ..
  have fn : v.fn="chat" := congrArg (·.fn) (ModeRun.sameEnd retimed new_.walk.steps)
  rcases (run.inside src pre (by omega)).1.1 with main|strcmp
  · exact (by decide : "main"≠"chat") (main.symm.trans fn)
  · exact (by decide : "strcmp"≠"chat") (strcmp.symm.trans fn)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
