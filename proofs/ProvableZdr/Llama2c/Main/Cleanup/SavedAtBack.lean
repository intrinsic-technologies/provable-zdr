import ProvableZdr.Llama2c.Main.Cleanup.ReturnCut

namespace ProvableZdr.Llama2c.Main.Cleanup.Epilogue

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete

set_option maxRecDepth 18000
set_option maxHeartbeats 250000

private theorem captured (s : KernelState) (r : X86.Syntax.Reg) :
    word (argsOf (ThreadContext.capture s)) r.fin.val (by have := r.fin.isLt; unfold Reg.count; omega) =
      reg s r := by cases r <;> exact argsOf_get64 _ _ (by decide)

private theorem physicalWord {t : KernelState} {w : Regs}
    (registers : ∀ i ∈ [0,3,4,5,12,13,14,15,22,53], ∀ hi : i < Reg.count,
      (argsOf (ThreadContext.capture t))[i] = w[i])
    (r : X86.Syntax.Reg) (listed : r.fin.val ∈ [0,3,4,5,12,13,14,15,22,53]) :
    reg t r = word w r.fin.val (by have := r.fin.isLt; unfold Reg.count; omega) :=
  (captured t r).symm.trans (congrArg (Value.get 64) (registers r.fin.val listed _))

private theorem frameRestored (b : BitVec 64) : b - 968 + 976 = b+8 := by bv_omega

private theorem restored {s t entry : KernelState} {w m}
    (popped : Popped (argsOf (ThreadContext.capture s)) m w)
    (mem : ∀ a, memLoad m a 64 = memLoad s.external a 64)
    (registers : ∀ i ∈ [0,3,4,5,12,13,14,15,22,53], ∀ hi : i < Reg.count,
      (argsOf (ThreadContext.capture t))[i] = w[i])
    (depth : reg s .rsp = reg entry .rsp - 968)
    (slots : ∀ save ∈ savedRegisters, Composition.Word s (reg entry .rsp-968+BitVec.ofNat 64 save.2) 8
      (reg entry save.1).toNat) :
    reg t .rax = 0 ∧ reg t .rsp = reg s .rsp+976 ∧ reg t .rsp = reg entry .rsp+8 ∧
      ∀ save ∈ savedRegisters, reg t save.1 = reg entry save.1 := by
  have phys := physicalWord (t:=t) (w:=w) registers
  have rsp : word (argsOf (ThreadContext.capture s)) 4 = reg s .rsp := captured s .rsp
  have sp : reg t .rsp = reg s .rsp+976 :=
    calc
      reg t .rsp = word w 4 := phys .rsp (by decide)
      _ = word (argsOf (ThreadContext.capture s)) 4 + 976 := popped.sp
      _ = _ := congrArg (fun (v : BitVec 64) => v+976) rsp
  have wordAt (k : Nat) (r : X86.Syntax.Reg) (member : (r,k) ∈ savedRegisters) :
      memLoad m (word (argsOf (ThreadContext.capture s)) 4+BitVec.ofNat 64 k) 64 = reg entry r := by
    rw [mem,rsp,depth]
    exact loadSaved (s:=s) (v:=reg entry r) (slots (r,k) member)
  refine ⟨(phys .rax (by decide)).trans popped.zero,sp,?_,?_⟩
  · rw [sp,depth,frameRestored]
  · intro save listed
    simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (phys .rbx (by decide)).trans (popped.bx.trans (wordAt 920 .rbx (by decide)))
    · exact (phys .rbp (by decide)).trans (popped.bp.trans (wordAt 928 .rbp (by decide)))
    · exact (phys .r12 (by decide)).trans (popped.r12.trans (wordAt 936 .r12 (by decide)))
    · exact (phys .r13 (by decide)).trans (popped.r13.trans (wordAt 944 .r13 (by decide)))
    · exact (phys .r14 (by decide)).trans (popped.r14.trans (wordAt 952 .r14 (by decide)))
    · exact (phys .r15 (by decide)).trans (popped.r15.trans (wordAt 960 .r15 (by decide)))

theorem savedAtBack {l ds turns w m} (source : Saved l .transformerFreed ds)
    (popped : Popped (argsOf (ThreadContext.capture (atPrefix l ds))) m w)
    (mem : ∀ a, memLoad m a 64 = memLoad (atPrefix l ds).external a 64)
    (registers : ∀ i ∈ [0,3,4,5,12,13,14,15,22,53], ∀ hi : i < Reg.count,
       (argsOf (ThreadContext.capture (atPrefix l (ds++turns))))[i] = w[i]) :
    Saved l .mainBack (ds++turns) ∧ Cut.mainBack.layout l (atPrefix l (ds++turns)) ∧
      reg (atPrefix l (ds++turns)) .rsp = reg (atPrefix l ds) .rsp+976 := by
  obtain ⟨entered,tail,eqn,main,_,depth,_,slots⟩ := source
  have d0 (v : BitVec 64) : v+(0 : BitVec 64)=v := BitVec.add_zero v
  change reg (atPrefix l ds) .rsp + 0 = reg (atPrefix l entered) .rsp-968 at depth
  rw [d0] at depth
  obtain ⟨z,sp,stack,regs⟩ := restored (s:=atPrefix l ds) (t:=atPrefix l (ds++turns)) (entry:=atPrefix l entered) (m:=m) (w:=w) popped mem registers depth slots
  exact ⟨⟨entered,tail++turns,congrArg (· ++ turns) eqn |>.trans (List.append_assoc ..),main,stack,regs⟩,z,sp⟩

end ProvableZdr.Llama2c.Main.Cleanup.Epilogue
