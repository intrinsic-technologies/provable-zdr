import ProvableZdr.Llama2c.Musl.Fn.QsortChildFrame
import ProvableZdr.Llama2c.Musl.Fn.QsortRepairOrder
import ProvableZdr.Llama2c.Musl.Fn.QsortRepairRun

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- Trinkle's direct return preserves every record. The other return first
rotates the predecessors and then the sift path inside the final tree. -/
theorem repairEffectsOrdered {c u earlier mask trust keys L src w m out off}
    (stk : Stack c) (st : ArrayState c keys L m src) (bound : u.endIdx≤32000)
    (lo : 1360≤off) (hi : off≤1376) (rsp : word w 4=stackAt c off)
    (result : Trinkle.Result (repairChild c u earlier mask trust (keys ∘ src) L w m) out) :
    ∃ p q, ArrayState c keys L out ((src ∘ sourceIndex p) ∘ sourceIndex q) ∧
      KeptBytes m out (childWrites c) ∧ RepairOrder (keys ∘ src) u earlier trust p q := by
  let rc := repairChild c u earlier mask trust (keys ∘ src) L w m
  have sp : rc.rsp.toNat=(bottom c).toNat+off := by
    change (word w 4).toNat=_; rw [rsp,stk.offset (by omega)]
  have bot : rc.bottom.toNat=rc.rsp.toNat-1360 := rsp_sub_toNat (by omega : 1360≤rc.rsp.toNat)
  have scratch {p : List Nat} : childWrite c p (rc.bottom,1360) := Or.inl ⟨by dsimp only; omega,by dsimp only; omega⟩
  change Trinkle.Result rc out at result
  cases result with
  | direct tr clean =>
    have ⟨after,frame⟩ := childRotation (p:=[]) stk st (by simp) (by simp) clean (by
      intro r hr; rw [List.mem_singleton] at hr; subst r; exact scratch) (by simp)
    have eq : sourceIndex []=id := funext (fun _ => sourceOutside (by simp))
    refine ⟨[],[],?_,frame,directOrder tr⟩
    simpa only [eq,Function.comp_id] using after
  | @repaired last leaf p q v mid tr rotate kept tree walk spEq shifted changed _ =>
    have start : ∀ j ∈ [rc.root.root], rc.root.root≤j ∧ j<rc.table.root.endIdx := by
      intro j hj; rw [List.mem_singleton] at hj; subst j; exact ⟨Nat.le_refl _,u.root_inside.2⟩
    obtain ⟨end_,unique,range,_⟩ := tr.bounds (Nat.le_refl _) (by simp) start
    have endU : last.endIdx≤u.endIdx := end_
    have valid : ∀ j ∈ p, j<32000 := fun j mem => Nat.lt_of_lt_of_le (range j mem).2 bound
    have first := childRotation stk st unique valid kept (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl|mem
      · exact scratch
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem; exact Or.inr ⟨j,hj,rfl⟩) rotate
    let sc := rc.siftCall last v mid
    have sp' : sc.rsp=rc.rsp := spEq
    have sb : sc.bottom.toNat=rc.rsp.toNat-1328 := by
      change (sc.rsp-1328).toNat=_; rw [sp']; exact rsp_sub_toNat (by omega : 1328≤rc.rsp.toNat)
    have inside : ∀ j ∈ q, j<32000 := by
      intro j hj; have := (tree.bounds.2.1 j hj).2; have := last.root_inside; omega
    have second := childRotation stk first.1 tree.bounds.1 inside changed (by
      intro r hr
      change r ∈ sc.writes 1328 q at hr
      simp only [Sift.SiftCall.writes,List.mem_cons,List.mem_map,List.mem_range] at hr
      rcases hr with rfl|⟨k,hk,rfl⟩
      · exact Or.inl ⟨by dsimp only; omega,by dsimp only; omega⟩
      · exact Or.inr ⟨_,Trinkle.pathIndex_mem hk,rfl⟩) shifted
    exact ⟨p,q,second.1,composeChild stk st.vocab first.2 second.2,repairedOrder tr tree walk⟩

theorem repairEffects {c u earlier mask trust keys L src w m out off}
    (stk : Stack c) (st : ArrayState c keys L m src) (bound : u.endIdx≤32000)
    (lo : 1360≤off) (hi : off≤1376) (rsp : word w 4=stackAt c off)
    (result : Trinkle.Result (repairChild c u earlier mask trust (keys ∘ src) L w m) out) :
    ∃ p q, ArrayState c keys L out ((src ∘ sourceIndex p) ∘ sourceIndex q) ∧
      KeptBytes m out (childWrites c) := by
  obtain ⟨p,q,after,frame,_⟩ := repairEffectsOrdered stk st bound lo hi rsp result
  exact ⟨p,q,after,frame⟩

end ProvableZdr.Llama2c.Qsort
