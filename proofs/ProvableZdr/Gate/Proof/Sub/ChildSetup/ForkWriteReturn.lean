import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkWriteOrigin
import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeFrame

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Census.Prov Pid1Prov CryptoBridge
open Pid1OpenSites.NoChild

/-- Carry the write across one PID-1 instruction and its passive suffix. -/
theorem InputWriteOrigin.after_run {h s w pre r idle} (origin : InputWriteOrigin pre r.before)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (cut : h = pre ++ r :: idle)
    (entry : Solo pid1 r.before) (solo : Solo pid1 r.after)
    (passive : ∀ x ∈ idle, parentInstruction x = none) : InputWriteOrigin h s := by
  obtain ⟨front,e,tail,a,f,id,fd,count,keys,i,q,split,head,cont,d_,pend,ph,rec,first,full,now,row,kept⟩ := origin
  obtain ⟨_,prior⟩ := Pid1FdSources.inv_at inv cut
  have source := Kept.src_prefix src cut
  obtain ⟨_,after,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src cut
  have step := Pid1FdSources.step_at inv cut
  have suffix : h = (pre ++ [r]) ++ idle := by simpa using cut
  have keep := (PrepKeeps.solo prior source.machine after entry step).trans
    (PrepKeeps.passive inv src suffix (last_segment (e := r) (cut ▸ inv.reached)).2 solo passive)
  exact ⟨front,e,tail ++ r :: idle,a,f,id,fd,count,keys,i,q,by simp [cut,split],head,cont,d_,pend,
    ph,rec,first,full,keep.session ▸ now,keep.attempts ▸ row,kept.trans keep⟩

/-- PID 1 has returned to the caller of the input write. A nonnegative result
identifies the full write in the history and preserves its queue through RET. -/
theorem inputWrite_at_continuation {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40337e) (ok : (s.regValue .rax).msb = false) :
    InputWriteOrigin h s := by
  obtain ⟨front,r,idle,_,_,f,older,cut,before,decision,on,ran,_,op,stack,_,cont,quiet⟩ :=
    lastPrepReturn_of_table inv src (target := 0x40337e) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have head : (callStack front).head? = some f := by rw [stack]; rfl
  have earlier := Kept.src_prefix src cut
  cases writeFrameStage_of_table (prepInv_of_source before earlier) head cont with
  | before _ pcs =>
    have absent := (by decide +kernel : ∀ n ∈ [0x400160,0x400163,0x400166,0x400169,0x40016e],
      Qemu.image.byte (0x23000+(n-0x400000)) ≠ 0xc3) _ (List.mem_map_of_mem (f := BitVec.toNat) pcs)
    exact (absent op.2.2).elim
  | pending _ _ _ _ pend =>
    obtain ⟨c,_⟩ := pend.call
    have user := on.2
    rw [show r.before.external.task? pid1 = some c.task from Option.get_mem c.present] at user
    simp [Cleanup.phase_of_pending c,Task.Phase.isUser] at user
  | returned solo ip rsp sw =>
    obtain ⟨su,_,_,regs,_,_,_⟩ := Launch.wrapper_ret_step before solo (.inr (.inl rfl)) ip rsp sw ran
    have passive : ∀ x ∈ idle, parentInstruction x = none := fun x m => (quiet x m).1
    obtain ⟨_,view,_⟩ := passive_path (last_segment (e := r) (cut ▸ inv.reached)).2 su passive
    have reg : r.after.regValue .rax = r.before.regValue .rax := regs 0 (by decide)
    rw [Receive.register_view view,reg] at ok
    exact (inputWrite_at_ret before earlier head cont on ip ok).after_run inv src cut solo su passive

end ProvableZdr.Gate.Proof.Sub.ChildSetup
