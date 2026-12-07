import ProvableZdr.Llama2c.Game.GlobalSites

namespace ProvableZdr.Llama2c.Composition

open Concrete LinuxUser LinuxUserProofs LinuxUserProofs.VM X86Proofs X86Proofs.VM

/-- The remaining row intervals supply the global heap-room field from the concrete launch. -/
theorem heapRoom (rows : PendingSiteIntervals) :
    ∀ l, HeapRoom Concrete.accounts l :=
  rows.siteFields.1

/-- The remaining row intervals supply the global shutdown-words field from the concrete launch. -/
theorem shutdownWords (rows : PendingSiteIntervals) :
    ∀ l, ShutdownWords l :=
  rows.siteFields.2

/-- Frame evidence for the TLS word and the exit-read cells. Row owners may
    provide this independently of the interval chain. -/
structure ShutdownFrame (l : Launch) where
  main : KernelData
  startup : memLoad main 0x4180a8 32 = BitVec.ofNat 32 l.tid.val
  atExit : ∀ s, AtPC l s 0x401040 →
    CallLegs.ExitReads s.external ∧
      memLoad s.external 0x4180a8 32 = memLoad main 0x4180a8 32 ∧
      ∃ sp, s.external.currentSpace? = some sp

theorem shutdownWordsOfFrame (frames : ∀ l, ShutdownFrame l) :
    ∀ l, ShutdownWords l :=
  fun l => CallLegs.shutdownWordsOfFrame l (frames l).main (frames l).startup (frames l).atExit

private theorem callStepsReaches {α : Type} {obs : KernelState → Decision → List α}
    {Keep : (KernelData → Prop) → Prop} {Q : List α → Thread KernelData → Prop}
    {tid : Tid} {n : Nat} {acc : List α} {t : Thread KernelData}
    (steps : CallSteps Llama2c.Img.instrs.lifting tid obs Keep Q n acc t) :
    ∀ {x : State Llama2c.Img.image}, Agrees Llama2c.Img.instrs.lifting x → Running x tid t →
      OnlyTask x.machine tid → ∃ acc' u, Q acc' u := by
  induction steps with
  | stop hq => intro _ _ _ _; exact ⟨_, _, hq⟩
  | step hs _ ih =>
    intro x ha hrun halone
    rcases ha.lone_running Llama2c.Img.instrs hrun halone hs (.run {}) with
      hrej | ⟨h, _⟩ | ⟨_, y, _, _, hrun', hy, halone', _⟩ |
      ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩
    · obtain ⟨_, hvm, _, _⟩ := Llama2c.Img.instrs.run_step hs ha hrun {}
      rw [hvm] at hrej; cases hrej
    · cases h
    · exact ih hy hrun' halone'
    · cases h
    · cases h
    · cases h
    · cases h
  | @call _ _ t' args _ f F site cont s P _ hs hsite ready reply _ ih =>
    intro x ha hrun halone
    obtain ⟨y, _, hy, hphase, regs, hp, hnum, hlive⟩ := ha.run_call Llama2c.Img.instrs hrun hs hsite {}
    have hstore : t'.cursor.store = x.machine.external := by
      obtain ⟨task, htask, huser⟩ := hrun.user
      exact ((ha.tasks tid _ hrun.position).user htask huser).2.2.2.2.2
    have hc : CallAt Llama2c.Img.instrs.lifting tid args F f site cont s P y regs x.machine.external :=
      ⟨hy, hp, hnum, hlive, hphase.onlyTask halone, hstore ▸ ready, hphase⟩
    obtain ⟨answers, z, hz⟩ := (reply y regs x.machine.external hc).some
    rcases (reply y regs x.machine.external hc).every answers with
      hrej | ⟨z', u, hz', hrun', halone', _, _⟩
    · rw [hz] at hrej; cases hrej
    · rw [hz] at hz'; cases hz'
      exact ih y regs x.machine.external answers z u hc hz hrun' (Agrees.reply hy hz) hrun' halone'

/-- CRT startup reaches `main` with the launch TID stored at the TLS word `0x4180a8`. -/
theorem startupMainTid (l : Launch) :
    ∃ main : KernelData, memLoad main 0x4180a8 32 = BitVec.ofNat 32 l.tid.val := by
  obtain ⟨t, _, _, ag, run, input, seg⟩ :=
    ProvableZdr.Llama2c.Main.Startup.mainFromLaunch (startupLaunch l)
  obtain ⟨_, progress, _, start⟩ := seg Unit (fun _ _ => []) []
  have alone : OnlyTask (launchThread Llama2c.Img.image l.initial l.tid (some t)).machine l.tid :=
    (Concrete.start (Concrete.launchFacts l)).1.onlyTask
  obtain ⟨_, _, _, _, d, init, _, _, main, _⟩ :=
    callStepsReaches (progress.callSteps _ _ _ start) ag run alone
  exact ⟨d.mem, main.shutdownTid (startupLaunch l).loaded input init⟩

/-- Assemble `ShutdownFrame` evidence from the interval chain and CRT startup to `main`. -/
noncomputable def shutdownFrameOfIntervals (rows : PendingSiteIntervals) (l : Launch) :
    ShutdownFrame l := by
  have tid := startupMainTid l
  refine ⟨tid.choose, tid.choose_spec, ?_⟩
  intro s atPc
  have launch := Concrete.launchFacts l
  have start : SiteBoundary l .elf [] :=
    ⟨⟨initialAt l (initialFds l), (Concrete.start launch).1, initialPipeFrame l,
      (Concrete.start launch).2⟩, _, startState launch⟩
  obtain ⟨ds, finished, rfl⟩ := atPc.reached
  obtain ⟨reads, word, sp⟩ := ((rows.chain l).cover (tail := ds) start finished).exit atPc
  exact ⟨reads, word.trans tid.choose_spec.symm, sp⟩

/-- Global `heapRoom` field taking only the three remaining row intervals
    (`checkpointRead`, `tokenizer`, `chat`), discharged via `CallLegs.heapRoom`. -/
theorem heapRoomOf
    (checkpointRead : ∀ l, SiteInterval l .checkpoint (some .weights))
    (tokenizer : ∀ l, SiteInterval l .tokenizer (some .tokenizerBack))
    (chat : ∀ l, SiteInterval l .chat (some .chatBack)) :
    ∀ l, HeapRoom Concrete.accounts l :=
  heapRoom { checkpointRead := checkpointRead, tokenizer := tokenizer, chat := chat }

/-- Global `ShutdownFrame` evidence taking only the three remaining row intervals
    (`checkpointRead`, `tokenizer`, `chat`). -/
noncomputable def shutdownFrameOf
    (checkpointRead : ∀ l, SiteInterval l .checkpoint (some .weights))
    (tokenizer : ∀ l, SiteInterval l .tokenizer (some .tokenizerBack))
    (chat : ∀ l, SiteInterval l .chat (some .chatBack)) :
    ∀ l, ShutdownFrame l :=
  shutdownFrameOfIntervals { checkpointRead := checkpointRead, tokenizer := tokenizer, chat := chat }

/-- Global `shutdownWords` field taking only the three remaining row intervals
    (`checkpointRead`, `tokenizer`, `chat`), discharged via `CallLegs.shutdownWordsOfFrame`. -/
theorem shutdownWordsOf
    (checkpointRead : ∀ l, SiteInterval l .checkpoint (some .weights))
    (tokenizer : ∀ l, SiteInterval l .tokenizer (some .tokenizerBack))
    (chat : ∀ l, SiteInterval l .chat (some .chatBack)) :
    ∀ l, ShutdownWords l :=
  shutdownWordsOfFrame (shutdownFrameOf checkpointRead tokenizer chat)

end ProvableZdr.Llama2c.Composition
