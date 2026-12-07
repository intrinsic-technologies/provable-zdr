import ProvableZdr.Mallocng.ScratchDepth.DedicatedMap
import ProvableZdr.Mallocng.Public.DedicatedSequence

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint KeptBytes savedControls StepsLe)

/-- Failure at block 25 restores the public stack and register frame at the
null epilogue for either a libc refusal or a raw failed mapping. -/
theorem dedicated_refused_at_depth : PureEdge Refused25 (FooterAt ScratchDepth.dedicatedDepth) 8 := by
  rintro c s rs t hp ⟨v,m,rfl,atMap,fail⟩
  cases atMap with
  | @mk before after t d args m o start call ctx pre post trace =>
    obtain ⟨a,regs,_,dc,entry,mem⟩ := map_origin hp start call ctx
    have dregs : d.args=args := congrArg Call.args dc
    have dmem : d.mem=m := by simpa [mem] using congrArg Call.mem dc
    have old := dedicated_pushed hp regs (dmem.trans mem)
    obtain ⟨extra,effect⟩ := dedicated_map_effect hp regs (dmem.trans mem) (dregs ▸ entry)
      (dregs ▸ dmem ▸ pre) post.1.1
    obtain ⟨frame,_⟩ := mapped_caller 144 (by decide) (by decide) hp old effect
    have tight := ScratchDepth.dedicated_mapped_frame hp regs (dmem.trans mem) effect
    have empty : extra=[] := by
      rcases effect.layout with ⟨_,eq⟩|⟨placed,_⟩
      · exact eq
      · have ceiling := placed.ceiling
        rw [fail] at ceiling
        exact False.elim ((by decide : ¬(BitVec.allOnes 64).toNat≤AddressSpace.userAddressLimit)
          (Nat.le_trans (Nat.le_add_right _ _) ceiling))
    have same : mapHeap c.H extra=c.H := by simp [mapHeap,empty]
    have budget : ReturnBudget c (mapHeap c.H extra) := by
      rw [same];exact ⟨Nat.le_add_right _ _,ColdReturn.refl _⟩
    have ret : d.Returns o := by
      rcases post.1.1 with ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩|⟨_,_,h,_⟩ <;> exact h
    obtain ⟨_,sp,_,_,_,_,_,_,control⟩ := ret
    have rsp : word o.values 4=c.call.rsp-72 := by
      have here : d.rsp = word a 4-8 := (congrArg (fun v : Regs => word v 4) dregs).trans entry.sp
      rw [sp,here,regs.sp];bv_omega
    have ctl : savedControls o.values=savedControls c.call.args :=
      control.trans (dregs ▸ entry.ctl.trans regs.ctl)
    have df : o.values[22]=d.args[22] := post.1.2
    have dir : o.values[22].get 1=0 := by rw [df,dregs,entry.df,regs.df,hp.df]
    obtain ⟨u,step,_,keep⟩ := b25_result o.values o.store s
    rw [ite_eq_left fail] at step
    obtain ⟨sp',_,_,df',control'⟩ : word u 4=word o.values 4 ∧ word u 5=word o.values 5 ∧
        word u 12=word o.values 12 ∧ u[22]=o.values[22] ∧ savedControls u=savedControls o.values := by
      simpa only [mapPreserved,Prod.mk.injEq] using keep
    exact ⟨_,StepsLe.blockAt func_malloc step (by decide),
      .failed ⟨frame.toMemoryState,sp'.trans rsp,control'.trans ctl,df' ▸ dir,budget⟩ tight trace⟩

theorem dedicated_refused : PureEdge Refused25 Footer 8 :=
  ScratchDepth.pure_footer_forget dedicated_refused_at_depth

end ProvableZdr.Mallocng.Malloc.Public
