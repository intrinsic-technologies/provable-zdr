import ProvableZdr.Llama2c.Musl.Libm.Blocks

namespace ProvableZdr.Llama2c.Musl.Libm.Blocks
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs.VM

/-- Continue a counted block execution after a guard-checked direct call. -/
theorem afterCall {img : Image KernelData} {caller callee : Sym} {F : Func KernelData}
    {S : FnSpec KernelData} {bound : S.Ctx → Nat} (sat : SatisfiesWithin img callee S bound)
    {c : S.Ctx} {args : Regs} {mem : KernelData} (pre : S.pre c args mem)
    (lookup : img.func caller = some F) {j : Nat} {body : Body KernelData} (target : F.blocks j = some body)
    {guard : Option Value} {post : Post} {n : Nat}
    (cont : ∀ o, S.post c o → Frame.accepts guard o.tag = true ∧
      Run img post n ⟨caller, j, 0, ⟨o.values, body, o.store⟩, []⟩) :
    Continues img post ((bound c + 1) + n)
      (.ofOption (Thread.enterFn img callee args mem [.call caller j guard])) := by
  obtain ⟨o, hp, t, k, u, enter_, hk, steps, returned⟩ := sat.under pre [.call caller j guard]
  obtain ⟨accepted, out, rest, final⟩ := cont o hp
  let next : Thread KernelData := ⟨caller, j, 0, ⟨o.values, body, o.store⟩, []⟩
  have enterNext : Thread.enter img caller j o.values o.store [] = some next := by
    rw [Thread.enter_of_func lookup, target]
    rfl
  have last : u.step img = .next next := by
    rw [returned, Thread.ret_call_of_accepts accepted, enterNext]
    rfl
  have before : StepsLe img (bound c + 1) t next := ⟨k+1, by omega, steps.trans (.succ last (.zero _))⟩
  rw [enter_]
  exact ⟨out, before.exec rest, final⟩

end ProvableZdr.Llama2c.Musl.Libm.Blocks
