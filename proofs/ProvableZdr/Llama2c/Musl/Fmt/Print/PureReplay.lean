import ProvableZdr.Llama2c.Musl.Fmt.Print.ProgramSteps

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

/-- The string FILE selects a counted writer, including its callback, with
an empty syscall transcript. No timer or running-task premise is needed
for a counted machine execution. -/
def PureActions (s : FileSink) (writer : CallsSpec true) (limit bound : Nat) :=
  ∀ (kind : WriteAction) (ctx : (kind.spec s writer).Ctx) (d : Call),
    (kind.spec s writer).size ctx≤limit → (kind.spec s writer).pre ctx d.args d.mem →
    ∃ o, ExecWithin image bound (kind.entry d.args d.mem []) o ∧ (kind.spec s writer).post ctx o []

theorem WriteProgram.localStart {s w limit cost f finish xs t} (prog : WriteProgram s w limit cost f finish xs t) :
    LocalStart t := by
  cases xs with
  | nil => exact prog.start
  | cons x xs =>
    rcases prog with ended|⟨_,_,_,_,h,_⟩
    · exact ended.start
    · exact h.reached.start

private theorem WriteAction.entryStack (kind : WriteAction) (d : Call) (frame : Frame KernelData) :
    (kind.entry d.args d.mem []).withStack [frame]=kind.entry d.args d.mem [frame] := by cases kind <;> rfl

private theorem emptyStack {t : Thread KernelData} (empty : t.stack=[]) : t.withStack []=t := by
  cases t; simp_all [Thread.withStack]

/-- Replay the same ordered machine calls in the syscall-free semantics.
The stack return guard and the actual entry remain explicit at every call. -/
theorem WriteProgram.within {s w limit cost f finish xs t b} (prog : WriteProgram s w limit cost f finish xs t)
    (writer : PureActions s w limit b) :
    ∃ o, ExecWithin image (replayCost cost b xs.length) t o ∧ finish o ∧
      SuccessfulBytes s f xs.flatten t.cursor.store o.store ∧ ReturnTrace s w f xs o [] := by
  have terminal {ys u} (h : LocalEnd s f finish ys u cost) :
      ∃ o, ExecWithin image (replayCost cost b ys.length) u o ∧ finish o ∧
        SuccessfulBytes s f ys.flatten u.cursor.store o.store ∧ ReturnTrace s w f ys o [] := by
    obtain ⟨o,run,ok,eff,left,_⟩ := h.execution
    exact ⟨o,run.mono (localLeReplay ..),ok,eff,[],ys,rfl,.nil,left⟩
  induction xs generalizing t with
  | nil => exact terminal prog
  | cons x xs ih =>
    rcases prog with early|⟨kind,d,ctx,frame,visit,resume⟩
    · exact terminal early
    obtain ⟨child,call_,post⟩ := writer kind ctx d visit.size visit.admitted
    obtain ⟨eff,u,store,back,next⟩ := resume child [] post
    obtain ⟨out,tail_,finish_,wrote,trace⟩ := ih next
    obtain ⟨z,ent,head⟩ := visit.reached.path []
    have eq := Option.some.inj (ent.symm.trans (kind.enters d [frame]))
    subst z
    rw [emptyStack visit.reached.start.empty] at head
    have empty : (kind.entry d.args d.mem []).stack=[] := by cases kind <;> rfl
    obtain ⟨k,y,cap,steps,ret⟩ := call_.under empty [frame]
    rw [kind.entryStack] at steps
    have end_ := back []
    rw [emptyStack next.localStart.empty] at end_
    have route : StepsLe image (b+1) (kind.entry d.args d.mem [frame]) u :=
      ⟨k+1,by omega,steps.trans (.succ (ret.trans end_) (.zero _))⟩
    have result := (head.trans route).exec tail_
    have sent := visit.quiet.append (eff.append (store ▸ wrote))
    refine ⟨out,result.mono ?_,finish_,by simpa using sent,?_⟩
    · change cost+(b+1)+replayCost cost b xs.length≤cost+(b+(replayCost cost b xs.length+1)); omega
    · simpa using trace.cons visit.args visit.admitted post

end ProvableZdr.Llama2c.Musl.Fmt.Print
