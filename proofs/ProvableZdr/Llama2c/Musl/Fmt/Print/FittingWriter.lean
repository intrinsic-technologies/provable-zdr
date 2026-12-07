import ProvableZdr.Llama2c.Musl.Stdio.CallReturn
import ProvableZdr.Llama2c.Basic.Direction.Frozen
import ProvableZdr.Llama2c.Musl.Stdio.FwritexFitting

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

open Stdio

/-- Reinstall a caller frame around a counted execution and apply the
frozen image's DF theorem at the returner's actual continuation. -/
theorem writerDirection {b body v m o n}
    (found : (Fn.__fwritex.ir place___fwritex).blocks b=some (body place___fwritex))
    (run : ExecWithin image n (Fwritex.block b body v m) o) : o.values[22]=v[22] := by
  let frame : Frame KernelData := .call "__fwritex" 0 none
  obtain ⟨k,u,cap,steps,back⟩ := run.under rfl [frame]
  have ret : Thread.ret image [frame] o=.next (Fwritex.block 0 Fn.__fwritex.b0 o.values o.store) := by
    rw [Thread.ret_call_of_accepts (by rfl),Thread.enter_of_func Fwritex.lookup]; rfl
  have path : StepsLe image (k+1) (Fwritex.block b body v m [frame]) (Fwritex.block 0 Fn.__fwritex.b0 o.values o.store) :=
    ⟨_,Nat.le_refl _,steps.trans (.succ (back.trans ret) (.zero _))⟩
  exact ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen Fwritex.lookup found path

def fittingWriterSpec : CallsSpec true where
  Ctx := Call
  size c := (Fwritex.count c).toNat
  pre c v m := c.Holds v m ∧ Fwritex.FittingRoom c ∧ NoArmedTimer m
  post c o log := Fwritex.FittingPost c o ∧ o.values[22]=c.args[22] ∧ log=[]

theorem fittingWriterBudget (limit : Nat) : CallsBudgetAt image "__fwritex" fittingWriterSpec limit (10*limit+73) := by
  intro c v m sz hp stack
  obtain ⟨⟨rfl,rfl⟩,room,quiet⟩ := hp
  change Call at c
  obtain ⟨t,o,entered,path,post⟩ := Fwritex.fittingWithin c c.args c.mem ⟨⟨rfl,rfl⟩,room⟩
  have eq : t=Fwritex.block 0 Fn.__fwritex.b0 c.args c.mem := by
    rw [Thread.enterFn_of_func Fwritex.lookup,Thread.enter_of_func Fwritex.lookup] at entered
    exact (Option.some.inj entered).symm
  subst t
  have dir := writerDirection (by rfl) path
  have ent : Thread.enterFn image "__fwritex" c.args c.mem stack=
      some (Fwritex.block 0 Fn.__fwritex.b0 c.args c.mem stack) := by
    rw [Thread.enterFn_of_func Fwritex.lookup]; rfl
  refine ⟨_,ent,?_⟩
  intro K L tid cur alone α obs acc
  change (Fwritex.count c).toNat≤limit at sz
  apply CallsSegment.mono (n:=10*(Fwritex.count c).toNat+73) _ (by omega)
  apply CallReturn.segment path rfl stack quiet (fun loc => loc "__fwritex" _ 0 _ Fwritex.lookup rfl)
  intro u ret
  exact CallsEnd.of_returnThread (rs:=[]) ret ⟨post,dir,rfl⟩ (by simp [callsObserved])

end ProvableZdr.Llama2c.Musl.Fmt.Print
