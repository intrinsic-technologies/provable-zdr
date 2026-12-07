import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerCursor
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnLocal
import LinuxUserProofs.VM.TimerProcess

namespace ProvableZdr.Llama2c.Composition.TransformerEnter.Cursor
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete CallLegs Spec

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {l : Launch} {ds turns : List Decision} {H : Mallocng.HeapState}
  {x y : State Img.image} {j : Nat} {t : Thread KernelData} {m : KernelData}

theorem running (p : Cursor l ds turns x j t m) (src : CutState l .parsed ds H)
    (at_ : At l .parsed (atPrefix l ds)) (less : j<35) {i}
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y []) :
    ∃ u, Cursor l ds (turns++[.run i]) y (j+1) u m := by
  obtain ⟨_,_,_,route⟩ := p.ready src at_
  have rest := ReturnBlock.tail p.path p.count route.steps
  rw [show 35-j=(34-j)+1 by omega] at rest
  cases rest with
  | succ first _ =>
    obtain ⟨_,actual,runs,agrees⟩ := Img.instrs.run_step first p.agree p.run i
    rw [go] at actual
    cases actual
    have outside := p.noHeap src at_ less
    rw [←p.state] at outside
    obtain ⟨span,now⟩ := p.exhausted.next (by rw [p.state]; exact (step_next go).1) outside
    have diff := thread_step_store first
    have store₁ := (runningAt p.agree p.run).1
    have store₂ := (runningAt agrees runs).1
    rw [store₁,store₂] at diff
    have only : OnlyTask y.machine l.tid := by
      unfold OnlyTask
      rw [diff]
      exact p.only
    exact ⟨_,span,now,p.history,agrees,runs,only,by omega,p.path.trans (.succ first (.zero _))⟩

theorem schedule (p : Cursor l ds turns x j t m) (src : CutState l .parsed ds H)
    (at_ : At l .parsed (atPrefix l ds)) (less : j<35)
    (go : Engine.step P x.machine (.schedule l.tid) = .next x.machine []) :
    Cursor l ds (turns++[.schedule l.tid]) x j t m := by
  have outside := p.noHeap src at_ less
  rw [←p.state] at outside
  obtain ⟨span,now⟩ := p.exhausted.next (by rwa [p.state]) outside
  exact ⟨span,now,p.history,p.agree,p.run,p.only,p.count,p.path⟩

theorem trigger (p : Cursor l ds turns x j t m) (src : CutState l .parsed ds H)
    (at_ : At l .parsed (atPrefix l ds)) (less : j<35) {file answers}
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.trigger file answers) = .next y []) :
    ∃ u k, Cursor l ds (turns++[.trigger file answers]) y j u k := by
  rcases p.agree.trigger_every file answers with rejected | ⟨f,st,dl,tm,found,target,armed,actual,_⟩
  · rw [go] at rejected; cases rejected
  rw [go] at actual
  cases actual
  have outside := p.noHeap src at_ less
  rw [←p.state] at outside
  obtain ⟨span,now⟩ := p.exhausted.next (by rw [p.state]; exact (step_next go).1) outside
  obtain ⟨_,_,_,route⟩ := p.ready src at_
  have prefixWalk := LocalExpiry.Walk.ofSteps p.path fun run small => (route.proper (by omega) run).2.1
  have shifted := (prefixWalk.expire file st dl tm).steps
  have store := (runningAt p.agree p.run).1
  rw [store] at shifted
  have physical : m.openFiles.openFiles.get? file = some f := by
    rw [p.backing] at found
    exact found
  exact ⟨_,_,span,now,p.history.expire physical target armed tm,p.agree.expired file st dl tm,
    p.run.expired ..,onlyTask_expiredKernel p.only file st dl tm,p.count,shifted⟩

end ProvableZdr.Llama2c.Composition.TransformerEnter.Cursor
