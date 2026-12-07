import ProvableZdr.Llama2c.Main.Cleanup.TransformerClassifier
import ProvableZdr.Llama2c.Main.Cleanup.TransformerDescriptor

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.RunState

/-- Recover the caller's footer from each actual public callee return. -/
theorem optionalReturn {outer : Call} {a v m w z o sp}
    (stack : outer.rsp=sp-8) (regs : OrdinalBank outer v m)
    (test : Free.Action.Tested a v m w) (call : Free.Action.Called a w m z)
    (abi : (⟨z,a.pushed w m⟩ : Call).Returns o) (df : o.values[22].get 1=0)
    (bank : BytesKept m o.store (saved sp false)) : OrdinalBank outer o.values o.store := by
  obtain ⟨_,rsp,bx,bp,r12,r13,r14,r15,ctrl⟩ := abi
  have before : word v 4=sp-16 := by have := regs.footer.sp.trans stack; bv_omega
  have preserved (i : Nat) (hi : i<Reg.count) (callKept : i∉[4,6]) (testKept : i∉[7,19]) : z[i]=v[i] :=
    (call.kept.get i hi callKept).trans (test.kept.get i hi testKept)
  have wordEq (i : Nat) (hi : i<Reg.count) (ca : i∉[4,6]) (te : i∉[7,19]) :=
    congrArg (Value.get 64) (preserved i hi ca te)
  have stackW : word w 4=word v 4 := congrArg (Value.get 64) (test.kept.get 4 (by decide) (by decide))
  have outSP : word o.values 4=word v 4 := by
    change word o.values 4=word z 4+8 at rsp; rw [rsp,call.sp,stackW]; bv_omega
  have pc := ByteFrame.keptLoad bank (List.mem_cons_of_mem _ (List.mem_cons_self (a:=(sp-8,8))))
    (off:=0) (bits:=64) (by decide)
  have save := ByteFrame.keptLoad bank (List.mem_cons_self (a:=(sp-16,8)))
    (off:=0) (bits:=64) (by decide)
  have controls : savedControls z=savedControls v := savedControls_of_eq (wordEq 53 (by decide) (by decide) (by decide))
    (congrArg (fun q : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (q.get 32))
      (preserved 39 (by decide) (by decide) (by decide)))
  refine ⟨⟨outSP ▸ regs.footer.sp,?_,?_,bp.trans ((wordEq 5 (by decide) (by decide) (by decide)).trans regs.footer.bp),
    r12.trans ((wordEq 12 (by decide) (by decide) (by decide)).trans regs.footer.r12),
    r13.trans ((wordEq 13 (by decide) (by decide) (by decide)).trans regs.footer.r13),
    r14.trans ((wordEq 14 (by decide) (by decide) (by decide)).trans regs.footer.r14),
    r15.trans ((wordEq 15 (by decide) (by decide) (by decide)).trans regs.footer.r15),
    ctrl.trans (controls.trans regs.footer.controls)⟩,
    bx.trans ((wordEq 3 (by decide) (by decide) (by decide)).trans regs.object),df⟩
  · apply Eq.trans _ regs.footer.pc; rw [stack]; simpa using pc
  · rw [outSP]; apply Eq.trans _ regs.footer.bx; rw [before]; simpa using save

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
