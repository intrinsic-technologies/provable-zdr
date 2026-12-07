import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.Musl.Libm

/-- Place each linked callee at its own symbol address using the ELF symbol resolver. -/
def placement (symbols : X86Proofs.VM.Sym → BitVec 64) (name : X86Proofs.VM.Sym) :
    X86Proofs.VM.Placement := ⟨symbols name, symbols⟩

end ProvableZdr.Llama2c.Musl.Libm

namespace ProvableZdr.Llama2c.Musl.Libm.Blocks
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs.VM

abbrev Post := CFG.Output Value KernelData Reg.count → Prop

variable {img : Image KernelData} {sym : Sym} {F : Func KernelData} (lookup : img.func sym = some F)

def Run (img : Image KernelData) (post : Post) (n : Nat) (t : Thread KernelData) : Prop :=
  ∃ o, ExecWithin img n t o ∧ post o

theorem Run.mono {post : Post} {n t k} (h : Run img post n t) (bound : n ≤ k) : Run img post k t := by
  obtain ⟨o, run, rest⟩ := h
  exact ⟨o, run.mono bound, rest⟩

def Continues (img : Image KernelData) (post : Post) (n : Nat) : Thread.Outcome KernelData → Prop
  | .next t => Run img post n t
  | .done o => post o
  | _ => False

include lookup in
theorem block {post : Post} {b n k : Nat} {v : Regs} {mem : KernelData} {body : Body KernelData}
    (cost : max 1 (F.counts b).length ≤ k)
    (h : Continues img post n ((⟨sym, b, 0, ⟨v, body, mem⟩, []⟩ : Thread KernelData).blockStep img)) :
    Run img post (k+n) ⟨sym, b, 0, ⟨v, body, mem⟩, []⟩ := by
  let t : Thread KernelData := ⟨sym, b, 0, ⟨v, body, mem⟩, []⟩
  change Continues img post n (t.blockStep img) at h
  cases hs : t.blockStep img with
  | stuck | kernel _ _ _ => simp [hs, Continues] at h
  | done o =>
    rw [hs] at h
    exact ⟨o, (ExecWithin.done (t := t) lookup hs).mono (by change (F.counts b).length - 0 ≤ k+n; omega), h⟩
  | next t' =>
    rw [hs] at h
    obtain ⟨o, tail, hp⟩ := h
    refine ⟨o, (ExecWithin.next (t := t) lookup hs tail).mono ?_, hp⟩
    change max 1 ((F.counts b).length - 0) + n ≤ k + n
    simpa only [Nat.sub_zero] using Nat.add_le_add_right cost n

theorem branch {post : Post} {n b} {p : Prop} [Decidable p] {yes no_}
    (hy : Continues img post n (Thread.transfer img sym b [] yes))
    (hn : Continues img post n (Thread.transfer img sym b [] no_)) :
    Continues img post n (Thread.transfer img sym b [] (if p then yes else no_)) := by
  split <;> assumption

include lookup in
theorem go {post : Post} {n b j v body mem}
    (target : F.blocks j = some body)
    (h : Run img post n ⟨sym, j, 0, ⟨v, body, mem⟩, []⟩) :
    Continues img post n (Thread.transfer img sym b [] (.jump ⟨.local j, v, mem⟩)) := by
  simpa only [Thread.transfer_jump_local, Thread.enter_of_func lookup, target, Option.map_some,
    Thread.Outcome.ofOption_some, Continues] using h

theorem tail {post : Blocks.Post} {sym callee : Sym} {F : Func KernelData}
    {b n v body mem} (lookup : img.func callee = some F) (entry : F.blocks F.entry = some body)
    (h : Run img post n ⟨callee, F.entry, 0, ⟨v, body, mem⟩, []⟩) :
    Continues img post n (Thread.transfer img sym b [] (.jump ⟨.fn callee, v, mem⟩)) := by
  simpa only [Thread.transfer_jump_fn, Thread.enterFn_of_func lookup, Thread.enter_of_func lookup,
    entry, Option.map_some, Thread.Outcome.ofOption_some, Continues] using h

end ProvableZdr.Llama2c.Musl.Libm.Blocks
