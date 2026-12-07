import ProvableZdr.Mallocng.ScratchDepth.Interior.Frames

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs

/-- Geometry of the transfer produced by a block's last instruction. The
    input is the physical RSP just before this instruction, and `d` its depth
    below the active function's entry. A call must pass the actual memory
    write guard in the incoming store. -/
def ExitGeometry (depthAt : Sym → Nat → Nat) (member : Sym → Prop)
    (f : Sym) (cm : CodeMap) (before : KernelData) (sp : BitVec 64) (d : Nat) :
    Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump ⟨.local b,args,_⟩ => (args[4]'(by exact (by decide : 4 < Reg.count))).get 64 = sp + BitVec.ofNat 64 d - BitVec.ofNat 64 (depthAt f b)
  | .jump ⟨.fn g,args,_⟩ => (args[4]'(by exact (by decide : 4 < Reg.count))).get 64 = sp ∧ d = 0 ∧ member g
  | .call ⟨.fn g,args,_⟩ ⟨.local k,_,_,_⟩ =>
      (args[4]'(by exact (by decide : 4 < Reg.count))).get 64 = sp - 8 ∧ depthAt f k = d ∧ member g ∧ Writable cm before (sp-8) 8
  | .call ⟨.sys,args,_⟩ ⟨.local k,_,_,_⟩ =>
      (args[4]'(by exact (by decide : 4 < Reg.count))).get 64 = sp ∧ depthAt f k = d
  | .call ⟨.trap,_,_⟩ _ => True
  | .returned out => out.values[4].get 64 = sp + 8 ∧ d = 0
  | .stuck => True
  | _ => False

theorem ExitGeometry.mono {depthAt₁ depthAt₂ : Sym → Nat → Nat} {m₁ m₂ : Sym → Prop}
    {f : Sym} {cm : CodeMap} {before : KernelData} {sp : BitVec 64} {d : Nat}
    {tr : Transfer Value KernelData Target Target.sig Reg.count}
    (hd : ∀ b, depthAt₁ f b = depthAt₂ f b) (hm : ∀ g, m₁ g → m₂ g)
    (h : ExitGeometry depthAt₁ m₁ f cm before sp d tr) :
    ExitGeometry depthAt₂ m₂ f cm before sp d tr := by
  cases tr with
  | stuck => exact trivial
  | returned out => exact h
  | jump loc =>
    obtain ⟨target, args, k⟩ := loc
    cases target with
    | «local» b => simpa only [ExitGeometry, hd b] using h
    | fn g => exact ⟨h.1, h.2.1, hm g h.2.2⟩
    | dyn | sys | trap | sigreturn => exact h
  | call loc ret =>
    obtain ⟨target, args, k⟩ := loc
    obtain ⟨dest, kept, arity, guard⟩ := ret
    cases target <;> cases dest <;> first | exact h |
      exact ⟨h.1, (hd _).symm.trans h.2.1, hm _ h.2.2.1, h.2.2.2⟩ |
      exact ⟨h.1, (hd _).symm.trans h.2⟩

/-- Check the terminal transfer against the IR of the last actual instruction
    and the SSA slot its register map assigns to RSP. -/
def Terminal (depthAt : Sym → Nat → Nat) (member : Sym → Prop) (fn : Sym) (cm : CodeMap) (d : Nat) :
    {n : Nat} → InstrsOn KernelData Target Target.sig n → Prop
  | _, .cons _ _ _ _ tail => Terminal depthAt member fn cm d tail
  | n, .last map _ _ _ body =>
    ∃ i, (4,i) ∈ map ∧ ∀ (v : Values Value n) (k : KernelData) (hi : i < n),
      ExitGeometry depthAt member fn cm k (v[i].get 64) d (body.eval (dialect cm) v k)

theorem Terminal.drop {depthAt member fn cm d n} {is : InstrsOn KernelData Target Target.sig n}
    (checked : Terminal depthAt member fn cm d is) (i : Nat) :
    Terminal depthAt member fn cm d (is.drop i).2 := by
  induction is generalizing i with
  | last => cases i <;> exact checked
  | cons _ _ _ _ _ ih =>
    cases i with
    | zero => exact checked
    | succ i => exact ih checked i

theorem Terminal.actual {depthAt member fn cm d n map address bytes count}
    {body : Body KernelData n}
    (checked : Terminal depthAt member fn cm d (.last map address bytes count body))
    {v : Values Value n} {s : KernelState} (k : KernelData) (view : At map v s) :
    ExitGeometry depthAt member fn cm k (rsp s) d (body.eval (dialect cm) v k) := by
  obtain ⟨i,mem,evaluate⟩ := checked
  obtain ⟨hi,val⟩ := view 4 i mem
  have h := evaluate v k hi
  rw [val] at h
  exact h

theorem Terminal.mono {depthAt₁ depthAt₂ : Sym → Nat → Nat} {m₁ m₂ : Sym → Prop}
    {fn : Sym} {cm : CodeMap} {d n : Nat} {is : InstrsOn KernelData Target Target.sig n}
    (hd : ∀ b, depthAt₁ fn b = depthAt₂ fn b) (hm : ∀ g, m₁ g → m₂ g)
    (h : Terminal depthAt₁ m₁ fn cm d is) :
    Terminal depthAt₂ m₂ fn cm d is := by
  induction is with
  | cons _ _ _ _ _ ih => exact ih h
  | last _ _ _ _ _ =>
    obtain ⟨i, mem, eval⟩ := h
    exact ⟨i, mem, fun v k hi => ExitGeometry.mono hd hm (eval v k hi)⟩

/-- For the direct CALL of an allocator, install a depth-zero activation
    above the exact saved continuation and its parent. -/
theorem Frames.push_at_depth {layout entry outer base stack f k pc d s t}
    (parent : Frames layout entry outer base stack) (here : AtDepth base d s)
    (continuation : layout f k = d) (room : d + 8 ≤ base.toNat)
    (pushed : rsp t = rsp s - 8) :
    ∃ child, Frames layout entry outer child (.call f k pc :: stack) ∧ AtDepth child 0 t := by
  refine ⟨_,.call parent (continuation ▸ room),?_,Nat.zero_le _⟩
  rw [pushed,here.address,continuation,BitVec.ofNat_add]
  simp only [BitVec.sub_zero]
  bv_omega

/-- At a nested RET, lift the native `+8` into the caller's recorded entry
    frame. The outermost RET is excluded by the allocator interior witness. -/
theorem Frames.resume_at_depth {layout entry outer base stack f k pc s t}
    (frames : Frames layout entry outer base (.call f k pc :: stack))
    (nested : outer.length < (.call f k pc :: stack).length) (here : AtDepth base 0 s)
    (popped : rsp t = rsp s + 8) :
    ∃ caller, Frames layout entry outer caller stack ∧ AtDepth caller (layout f k) t := by
  obtain ⟨caller,prior,room,restore⟩ := frames.pop nested
  refine ⟨caller,prior,?_,by omega⟩
  rw [popped,here.address,BitVec.sub_zero]
  exact restore

end ProvableZdr.Mallocng.ScratchDepth.Interior
