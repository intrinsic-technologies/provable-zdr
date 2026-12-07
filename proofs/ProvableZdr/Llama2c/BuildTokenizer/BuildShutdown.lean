import ProvableZdr.Llama2c.BuildTokenizer.BuildResult
import ProvableZdr.Llama2c.BuildTokenizer.BuildErrors
import ProvableZdr.Llama2c.Musl.Fn.ExitDrainedLayout
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Musl.Stdio

abbrev shutdown := Exit.History.silentSpec ProvableZdr.Llama2c.ExitReady

/-- The diagnostic has drained its FILEs. Its caller supplies the session,
    heap and shutdown geometry in the actual store after the diagnostic. -/
def DrainedAt (d : Failure) (v : Regs) (m : KernelData) (session : Session) : Prop :=
  Writable Img.image.code m (slot v) 8 ∧ ∀ w, word w 7=1 → word w 4=slot v → RegistersKeptBut [4,7] v w →
    ∃ x : ExitCtx, x.caller.Holds w (pushed v m d.guard) ∧ x.session=session ∧ ProvableZdr.Llama2c.ExitReady x

abbrev ExitOneAt (session : Session) (tid : Tid) (t : Thread KernelData) : Prop :=
  ExitThread Img.image tid (fun k status => status=1 ∧ written session k≤Spec.Llama2c.outMax) t

theorem taskPush {v m tid} (cur : CallsTaskEntry m tid) (pc : BitVec 64) :
    CallsTaskEntry (pushed v m pc) tid := by
  obtain ⟨_,eq⟩ := memStore_kernel_eq m (slot v) pc
  unfold pushed; rw [eq]; exact cur.of_tasks rfl rfl

/-- Both linked exit sites invoke C's drained exit game with status one.
    The previous read and diagnostic histories are the existing accumulator.
    Shutdown appends no observation. -/
theorem shutdownGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α)
    (d : Failure) (v : Regs) (m : KernelData) (s : Frames) (session : Session)
    (ready : DrainedAt d v m session) (current : CallsTaskEntry m tid) :
    CallsSegment L tid obs (fun acc u => acc=base ∧ ExitOneAt session tid u)
      (2+callsBudget Img.image "exit" shutdown 0) base (block d.label d.body v m s) := by
  obtain ⟨wr,drained⟩ := ready
  obtain ⟨w,step,one,sp,kept⟩ := exitOne d v m s wr
  obtain ⟨x,⟨args,mem⟩,streams,ok⟩ := drained w one sp kept
  have status : x.status=1 := by unfold ExitCtx.status; rw [←args,one]; rfl
  have run := Calls.budget Exit.History.silentContract 0
  obtain ⟨u,entered,game⟩ := run x w (pushed v m d.guard) (Nat.le_refl 0) ⟨⟨args,mem⟩,ok⟩ (frames (d.label+1) d.guard s)
  rw [entered] at step
  have path := StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup step
  have task := taskPush (v:=v) current d.guard
  have final_ := game K L tid task.current task.alone α obs base
  have seg : CallsSegment L tid obs (fun acc u => acc=base ∧ ExitOneAt session tid u) (callsBudget Img.image "exit" shutdown 0) base u := by
    apply Calls.mapEnd final_
    rintro acc t ((⟨_,_,_,_,_,_,_,no,_⟩|⟨_,rs,⟨exit_,nil⟩,log⟩)|⟨_,_,no,_⟩)
    · exact no.elim
    · subst rs
      refine ⟨by simpa [callsObserved] using log,?_⟩
      unfold ProvableZdr.Llama2c.exitSpec at exit_
      simpa only [ExitOneAt,streams,status] using exit_
    · exact no.elim
  have exactLen : max 1 (((ir Img.place_build_tokenizer).counts d.label).length-0)=2 := by cases d <;> rfl
  have loc (l : ExpiryLocalImage Img.image) := l "build_tokenizer" _ d.label (d.body Img.place_build_tokenizer) lookup
    (show (ir Img.place_build_tokenizer).blocks d.label=some (d.body Img.place_build_tokenizer) by cases d <;> rfl)
  exact (CallsInvariant.steps loc path seg).mono (by change max 1 (((ir Img.place_build_tokenizer).counts d.label).length-0)+_≤_; rw [exactLen]; exact Nat.le_refl _)

end ProvableZdr.Llama2c.BuildTokenizer.Build
