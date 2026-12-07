import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnLocal
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnCursor
import LinuxUserProofs.VM.TimerProcess

namespace ProvableZdr.Llama2c.Composition.CheckpointReturn

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete CallLegs Spec

set_option maxRecDepth 14000
set_option maxHeartbeats 900000

theorem Cursor.nextInstruction {l ds turns H G x j t} (c : Cursor l ds turns G x j t)
    (source : CutState l .weightsBack ds H) (less : j < 8) :
    ∃ u, t.step Img.image = .next u := by
  obtain ⟨_, _, full⟩ := replay source c.stores
  have rest := ReturnBlock.tail c.path c.count full
  rw [show 8-j = (7-j)+1 by omega] at rest
  cases rest with
  | succ next _ => exact ⟨_,next⟩

theorem Cursor.nextStore {l ds turns H G x j t u} (c : Cursor l ds turns G x j t)
    (source : CutState l .weightsBack ds H) (less : j < 8)
    (step : t.step Img.image = .next u) :
    u.cursor.store = x.machine.external := by
  have path := c.path.trans (.succ step (.zero u))
  by_cases interior : j+1 < 8
  · exact (ReturnBlock.interior path (F := Img.Fn.read_checkpoint.ir Img.place_read_checkpoint)
      Llama2c.ReadCheckpoint.lookup (by
        change 0 + (j+1) < (Img.Fn.read_checkpoint.counts 22).length
        rw [show (Img.Fn.read_checkpoint.counts 22).length = 8 by decide +kernel, Nat.zero_add]
        exact interior) ReturnBlock.bodies.1).2.2.2
  · obtain ⟨out, regs, full⟩ := replay source c.stores
    have endAt : j+1 = 8 := by omega
    rw [endAt] at path
    rw [ReturnBlock.unique path full]
    exact regs.store

theorem Cursor.runDecision {l ds turns H G x y j t i} (c : Cursor l ds turns G x j t)
    (source : CutState l .weightsBack ds H) (start : At l .weightsBack (atPrefix l ds)) (less : j < 8)
    (go : (linuxUserVM Img.image G.knows).step x (.run i) = .next y []) :
    ∃ u, Cursor l ds (turns ++ [.run i]) G y (j+1) u := by
  obtain ⟨u, step⟩ := c.nextInstruction source less
  obtain ⟨z, accepted, running, agree⟩ := G.run_step step c.agree c.run i
  rw [go] at accepted
  cases accepted
  have eq : y.machine.external = x.machine.external :=
    (runningAt agree running).1.symm.trans (c.nextStore source less step)
  have outside := c.noHeap source start
  rw [← c.state] at outside
  obtain ⟨span, at_⟩ := c.exhausted.next (by rw [c.state]; exact (step_next go).1) outside
  refine ⟨u, span, at_, eq ▸ c.stores, agree, running, ?_, by omega, ?_⟩
  · simpa only [OnlyTask, eq] using c.only
  · rw [eq]
    exact c.path.trans (.succ step (.zero _))

theorem Cursor.trigger {l ds turns H G x y j t file answers} (c : Cursor l ds turns G x j t)
    (source : CutState l .weightsBack ds H) (start : At l .weightsBack (atPrefix l ds))
    (go : (linuxUserVM Img.image G.knows).step x (.trigger file answers) = .next y []) :
    ∃ u, Cursor l ds (turns ++ [.trigger file answers]) G y j u := by
  rcases c.agree.trigger_every file answers with rejected | ⟨f, st, dl, tm, found, target, armed, actual, _⟩
  · rw [go] at rejected; cases rejected
  rw [go] at actual
  cases actual
  have outside := c.noHeap source start
  rw [← c.state] at outside
  obtain ⟨span, at_⟩ := c.exhausted.next (by rw [c.state]; exact (step_next go).1) outside
  have localWalk := LocalExpiry.Walk.ofBlock (fn := Img.Fn.read_checkpoint.ir Img.place_read_checkpoint)
    c.path Llama2c.ReadCheckpoint.lookup (by
      change 0+j ≤ (Img.Fn.read_checkpoint.counts 22).length
      rw [show (Img.Fn.read_checkpoint.counts 22).length = 8 by decide +kernel, Nat.zero_add]
      exact c.count) ReturnBlock.localBodies.1
  have shift := (localWalk.expire file st dl tm).steps
  have store := (runningAt c.agree c.run).1
  rw [store] at shift
  exact ⟨_, span, at_, c.stores.expire found target armed tm, c.agree.expired file st dl tm,
    c.run.expired .., onlyTask_expiredKernel c.only file st dl tm, c.count, shift⟩

theorem Cursor.schedule {l ds turns H G x j t d} (c : Cursor l ds turns G x j t)
    (source : CutState l .weightsBack ds H) (start : At l .weightsBack (atPrefix l ds))
    (go : Engine.step P x.machine d = .next x.machine []) :
    Cursor l ds (turns ++ [d]) G x j t := by
  have outside := c.noHeap source start
  rw [← c.state] at outside
  obtain ⟨span, at_⟩ := c.exhausted.next (by rwa [c.state]) outside
  exact ⟨span, at_, c.stores, c.agree, c.run, c.only, c.count, c.path⟩

end ProvableZdr.Llama2c.Composition.CheckpointReturn
