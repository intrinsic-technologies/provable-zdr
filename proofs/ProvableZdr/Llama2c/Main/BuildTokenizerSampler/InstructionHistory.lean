import ProvableZdr.Llama2c.Main.Cleanup.Expiry
import ProvableZdr.Llama2c.Game.SiteIntervals
import ProvableZdr.Llama2c.Main.BuildTransformer.Prefix

namespace ProvableZdr.Llama2c.Main.Cleanup.InstructionFacts
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs

variable {l : Launch} {img : Image KernelData} {G : Image.Instrs engineMachine img}
  {inside : KernelState → Prop}

/-- The actual decision sequence, including schedules and timer expiries. Each
interior source PC is outside the public heap entry table. -/
inductive Travel (G : Image.Instrs engineMachine img) (start : State img) (inside : KernelState → Prop) :
    List Decision → State img → Prop where
  | start : Travel G start inside [] start
  | next {turns x y d} (walk : Travel G start inside turns x)
      (before : inside x.machine)
      (ordinary : publicRequest x.machine (Machine.ThreadContext.capture x.machine).RIP=none)
      (go : (linuxUserVM img G.knows).step x d=.next y []) :
      Travel G start inside (turns++[d]) y

/-- The prefix from execve and its heap-entry exclusion are indexed by every
decision the VM accepted, even when the hardware state did not change. -/
theorem Travel.outsidePrefix {ds turns x y} (walk : Travel G x inside turns y)
    (ex : (Ladder.trace P l.initial ds).ending=.exhausted) (entry : atPrefix l ds=x.machine) :
    OutsidePrefix l ds turns ∧ atPrefix l (ds++turns)=y.machine := by
  induction walk with
  | start => exact ⟨.start ex,by simpa using entry⟩
  | @next turns z y d prev before pc go ih =>
    obtain ⟨normal,at_⟩ := ih
    exact normal.next (at_.symm ▸ (step_next go).1) (at_.symm ▸ pc)

theorem Travel.prefix {ds turns x y} (walk : Travel G x inside turns y)
    (ex : (Ladder.trace P l.initial ds).ending=.exhausted) (entry : atPrefix l ds=x.machine) :
    (Ladder.trace P l.initial (ds++turns)).ending=.exhausted ∧
      atPrefix l (ds++turns)=y.machine ∧ OrdinaryTravel.NoEntry l ds (ds++turns) := by
  obtain ⟨actual,state⟩ := walk.outsidePrefix ex entry
  exact ⟨actual.exhausted,state,actual.noEntry⟩

/-- Exactly the positive-cost histories also satisfy the composition's OrdinaryRun. -/
theorem Travel.ordinaryRun {ds turns x y} (walk : Travel G x inside turns y)
    (ex : (Ladder.trace P l.initial ds).ending=.exhausted) (entry : atPrefix l ds=x.machine)
    (productive : ∀ d∈turns, Ladder.productive [d]=1) : OrdinaryTravel.OrdinaryRun l ds turns :=
  ⟨(walk.prefix ex entry).1,fun front d back split =>
    ⟨productive d (by simp [split]),(walk.outsidePrefix ex entry).1.away front d back split⟩⟩

/-- Select the admitted run decision at each physical instruction. Its exact
decision extension witnesses OrdinaryRun and reaches the state's stop. -/
theorem walkToStop {dest stop} (F : InstructionFacts l G dest stop)
    (outside : ∀ {z}, F.holds z → ¬stop z.machine →
      publicRequest z.machine (Machine.ThreadContext.capture z.machine).RIP=none)
    {ds x n} (ex : (Ladder.trace P l.initial ds).ending=.exhausted)
    (entry : atPrefix l ds=x.machine) (path : F.Path x n) :
    ∃ turns y, Travel G x (fun s => ¬stop s) turns y ∧ OrdinaryTravel.OrdinaryRun l ds turns ∧
      atPrefix l (ds++turns)=y.machine ∧ F.holds y ∧ stop y.machine := by
  obtain ⟨u,v,_,held,ag,run,only,_,steps,pc,_⟩ := path
  suffices ∃ turns y, Travel G x (fun s => ¬stop s) turns y ∧ (∀ d∈turns, Ladder.productive [d]=1) ∧ F.holds y ∧ stop y.machine by
    obtain ⟨turns,y,h,positive,kept,done_⟩ := this
    exact ⟨turns,y,h,h.ordinaryRun ex entry positive,(h.prefix ex entry).2.1,kept,done_⟩
  have advance {j now u target} (hist : Travel G x (fun s => ¬stop s) j now)
      (positive : ∀ d∈j, Ladder.productive [d]=1)
      {k} (rest : StepsN img k u target) (endPc : Thread.pc img target=some dest.pc) (h : F.holds now) (agree : Agrees G.lifting now)
      (active : Running now l.tid u) (alone : OnlyTask now.machine l.tid) :
      ∃ turns y, Travel G x (fun s => ¬stop s) turns y ∧ (∀ d∈turns, Ladder.productive [d]=1) ∧ F.holds y ∧ stop y.machine := by
    induction rest generalizing j now with
    | zero => exact ⟨_,_,hist,positive,h,F.endpoint h agree active endPc⟩
    | succ step _ ih =>
      by_cases finished : stop now.machine
      · exact ⟨_,_,hist,positive,h,finished⟩
      obtain ⟨y,go,running,agrees⟩ := G.run_step step agree active {}
      have only' : OnlyTask y.machine l.tid := by
        rcases agree.lone_running G active alone step (.run {}) with rej|⟨bad,_⟩|
          ⟨_,z,eq,moved,_,_,only',_⟩|⟨_,_,bad,_⟩|⟨_,bad,_⟩|⟨_,_,bad,_⟩|⟨_,bad,_⟩
        · rw [go] at rej; cases rej
        · cases bad
        · cases eq; cases go.symm.trans moved; exact only'
        all_goals cases bad
      apply ih (hist.next finished (outside h finished) go) ?_ endPc (F.keepRun h finished go) agrees running only'
      intro d mem
      rcases List.mem_append.mp mem with prev|last
      · exact positive d prev
      · obtain rfl := List.mem_singleton.mp last
        rfl
  exact advance .start (by simp) steps pc held ag run only

end ProvableZdr.Llama2c.Main.Cleanup.InstructionFacts
