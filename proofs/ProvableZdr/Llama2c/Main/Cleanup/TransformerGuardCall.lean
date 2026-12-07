import ProvableZdr.Llama2c.Main.Cleanup.TransformerActions

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.RunState Llama2c.Calls

set_option maxRecDepth 8192

/-- Both linked blocks of the classifier, mapping and descriptor branches.
    Every actual call has a saved return word at main RSP − 24. -/
theorem guardedCall {l s H J base v m keep outer} (original : Cleanup.Transformer l H s base)
    (res : Resources l s base) (heap : HeapHere (heapEnv l) J 0x418078 keep m (base+968) 32712 56)
    (main : (base,976)∈keep) (words : BytesKept s.external m keep) (bank : OrdinalBank outer v m)
    (obj : word outer.args 7=base+80) (rsp : outer.rsp=base-8)
    (a : Free.Action) (stack : Free.Frames) :
    ∃ w z, (Free.Owner.transformer.block a.label v m stack).blockStep Img.image =
        .next (Free.Owner.transformer.block (a.label+1) w m stack) ∧
      Free.Action.Tested a v m w ∧
      (Free.Owner.transformer.block (a.label+1) w m stack).blockStep Img.image =
        .ofOption (Thread.enterFn Img.image a.symbol z (a.pushed w m) (a.frames stack)) ∧
      Free.Action.Called a w m z ∧ word z 7=actionArgument a s.external base ∧
      (a=.mapping → word z 6=BitVec.ofNat 64 Llama2c.ckptLen) ∧
      word z 4=base-24 ∧ memLoad (a.pushed w m) (word z 4) 64=a.pc ∧
      HeapHere (heapEnv l) J 0x418078 (protectedRanges base false keep) (a.pushed w m) (base+968) 32712 56 := by
  have bx := bank.object.trans obj
  have fields := actionGuard original heap main words bx a
  obtain ⟨w,guard,tested,arg⟩ := takeAction original heap main words bx a stack
  have reg (n : Nat) (h : n<Reg.count) (away : n∉[7,19]) : word w n h=word v n h :=
    congrArg (Value.get 64) (tested.kept.get n h away)
  have sp : word w 4-8=base-24 := by
    have live := bank.footer.sp.trans rsp
    rw [reg 4 (by decide) (by decide)]; bv_omega
  have off : word w 4-8=base+968-992 := sp.trans (by bv_omega)
  have wr : Writable Img.code m (word w 4-8) 8 := off ▸ heap.window.writeAt (k:=992) (n:=8) (by decide) (by decide)
  obtain ⟨z,go,called⟩ := a.call w m stack wr (fun _ => by rw [reg 3 (by decide) (by decide)]; exact fields.2.2.2.1)
  refine ⟨w,z,guard,tested,go,called,called.ptr.trans arg,?_,called.sp.trans sp,?_,?_⟩
  · intro mapping
    rw [called.size,ite_eq_left mapping,reg 3 (by decide) (by decide)]
    exact fields.2.2.2.2
  · rw [Free.Action.pushed,called.sp]
    exact memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ wr
  · apply (bankHere res heap false).kept (KeptBytes.store m (word w 4-8) a.pc)
    intro r member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨992,by decide,by change 8≤992+56; decide,off⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
