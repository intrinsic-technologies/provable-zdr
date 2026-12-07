import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeRet
import ProvableZdr.Gate.Proof.Pid1Prov.PrepReturnFrame

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov

/-- R13 at either later pipe continuation comes from the actual matching CALL
in this execution, across its wrapper, syscall reply, RET and passive suffix. -/
theorem pipeContinuationCaller_of_table {h s w} {target : BitVec 64} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (stages : PreparationHistory h) (mem : target.toNat ∈ [0x402c33,0x402c44])
    (here : parentAt s target) :
    ∃ pre, ∃ f : CallFrame, ∃ body ret idle j i, h = pre ++ f.edge :: (body ++ ret :: idle) ∧
      f.edge.decision = .run j ∧ Control.selected f.edge.before ∧
      previousStart target.toNat = some f.edge.before.RIP.toNat ∧ FrameInterval body [] ∧
      ret.decision = .run i ∧ Control.selected ret.before ∧ ret.before.RIP = 0x400117 ∧
      (∀ x ∈ idle, idleAt x target) ∧ SameProcessView ret.after s ∧ s.regValue .r13 = f.edge.before.regValue .r13 := by
  have valid := (by decide : ∀ n ∈ [0x402c33,0x402c44], n ∈ prepSyscallContinuations) _ mem
  obtain ⟨front,r,idle,v,i,f,older,cut,before,decision,on,ran,arrived,op,stack,top,cont,quiet⟩ :=
    lastPrepReturn_of_table inv src valid here
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past cut
  have member : f ∈ callStack front := stack ▸ List.mem_cons_self
  have slot := extra.liveFrames f member
  obtain ⟨pre,body,c,j,split,_,interval,_,callRun,selected,_,previous,_,_,word,_⟩ :=
    ret_origin_of_slot before on op.1 op.2.1 op.2.2 ran arrived stack slot top
  have head : (callStack front).head? = some f := by rw [stack]; rfl
  have source : SourceFacts front r.before := ⟨mi,extra,fun {p x rest} split =>
    src.past (pre := p) (tail := rest ++ r :: idle) (by simp [cut,split])⟩
  have chain : PreparationHistory front := fun {p x rest} split =>
    stages (pre := p) (tail := rest ++ r :: idle) (by simp [cut,split])
  have atCaller : f.continuation.toNat ∈ [0x402c1b,0x402c33,0x402c44] := cont ▸ (by simpa using List.mem_cons_of_mem 0x402c1b mem)
  cases pipeFrameStage_of_table (stages cut) head atCaller with
  | before _ _ _ st _ _ =>
    have absent := (by decide +kernel : ∀ n ∈ [0x400100,0x400105,0x400107,0x40010a,0x40010d,0x400110,0x400115],
      Qemu.image.byte (0x23000+(n-0x400000)) ≠ 0xc3) _ (List.mem_map_of_mem (f := BitVec.toNat) st.pc)
    exact (absent op.2.2).elim
  | pending _ _ pend =>
    obtain ⟨c,_⟩ := pend.call
    have user := on.2
    rw [show r.before.external.task? pid1 = some c.task from Option.get_mem c.present] at user
    simp [Cleanup.phase_of_pending c,Task.Phase.isUser] at user
  | returned solo ip rsp sw =>
    have old := pipeReturnCaller_at_ret_of_table before source chain head atCaller on ip
    obtain ⟨next,_,_,regs,_⟩ := Launch.wrapper_ret_step before solo (.inl rfl) ip rsp sw ran
    have view := (privconst% ProvableZdr.Gate.Contracts.CallSetup.LastProtected ProvableZdr.Gate.Proof.CallSetup.recorded_idle_view)
      (last_segment (e := r) (cut ▸ inv.reached)).2 next (fun x mem => (quiet x mem).1)
    have reg : r.after.regValue .r13 = r.before.regValue .r13 := regs 13 (by decide)
    exact ⟨pre,f,body,r,idle,j,i,by simp [cut,split],callRun,selected,previous,interval,decision,on,ip,quiet,view,
      (congrArg (fun t => t.regValue .r13) view.cpu).trans (reg.trans old)⟩

end ProvableZdr.Gate.Proof.Pid1Prov
