import ProvableZdr.Llama2c.Main.Cleanup.TransformerGuardCall

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.RunState Llama2c.Calls

set_option maxRecDepth 8192

/-- The guard and its CALL preserve FS and DF for every optional action. -/
theorem actionControls {a v m w z outer} (bank : OrdinalBank outer v m)
    (fs : word outer.args 53=0x418078) (test : Free.Action.Tested a v m w)
    (call : Free.Action.Called a w m z) : word z 53=0x418078 ∧ z[22].get 1=0 := by
  have same (i : Nat) (hi : i<Reg.count) (x : i∉[4,6]) (y : i∉[7,19]) :=
    (call.kept.get i hi x).trans (test.kept.get i hi y)
  exact ⟨(congrArg (Value.get 64) (same 53 (by decide) (by decide) (by decide))).trans
    ((congrArg Prod.fst bank.footer.controls).trans fs),
    (congrArg (Value.get 1) (same 22 (by decide) (by decide) (by decide))).trans bank.df⟩

/-- After the nine weight releases, the classifier still belongs to this
    heap. The actual CALL enters free with its saved return word and no R35 request. -/
theorem classifierCall {l s H J base v m keep outer} (built : Cleanup.Transformer l H s base)
    (res : Resources l s base) (heap : HeapHere (heapEnv l) J 0x418078 keep m (base+968) 32712 56)
    (main : (base,976)∈keep) (words : BytesKept s.external m keep) (bank : OrdinalBank outer v m)
    (obj : word outer.args 7=base+80) (rsp : outer.rsp=base-8) (fs : word outer.args 53=0x418078)
    (allocs : J.allocs=Free.remaining (transformerField s.external (base+80)) H.allocs 9)
    (clear : ∀ r∈keep, NumDisjoint r (base+968-BitVec.ofNat 64 (992+freeScratch),freeScratch))
    (stack : Free.Frames) :
    let a := Free.Action.classifier
    ∃ w z, (Free.Owner.transformer.block a.label v m stack).blockStep Img.image =
        .next (Free.Owner.transformer.block (a.label+1) w m stack) ∧
      (Free.Owner.transformer.block (a.label+1) w m stack).blockStep Img.image =
        .ofOption (Thread.enterFn Img.image "free" z (a.pushed w m) (a.frames stack)) ∧
      Free.Action.Tested a v m w ∧ Free.Action.Called a w m z ∧
      word z 7=transformerField s.external (base+80) 9 ∧
      (let d : Call := ⟨z,a.pushed w m⟩
       Free.callee.pre ⟨d,heapEnv l,J,0x418078,protectedRanges base false keep⟩ d.args d.mem) := by
  let a := Free.Action.classifier
  obtain ⟨w,z,guard,test,enter,called,arg,_,sp,pc,here⟩ :=
    guardedCall built res heap main words bank obj rsp a stack
  let d : Call := ⟨z,a.pushed w m⟩
  have off : d.rsp=base+968-992 := sp.trans (by bv_omega)
  have ctl := actionControls bank fs test called
  have own := nextOwned (i:=9) built (by decide)
  change transformerField s.external (base+80) 9=0 ∨ ∃ n,
    (transformerField s.external (base+80) 9,n)∈_ at own
  change word z 7=transformerField s.external (base+80) 9 at arg
  rw [←allocs,←arg] at own
  exact ⟨w,z,guard,enter,test,called,arg,innerFree (d:=d) res false here off
    ⟨off ▸ here.window.readAt (k:=992) (by decide) (by decide),by change (memLoad _ (word z 4) 64).toNat < _; rw [pc]; decide⟩
    ctl.1 ctl.2 own (scratchProtected heap.window false clear)⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
