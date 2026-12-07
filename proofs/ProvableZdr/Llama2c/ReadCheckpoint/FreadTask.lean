import ProvableZdr.Llama2c.ReadCheckpoint.OpenedSpace
import ProvableZdr.Llama2c.Musl.Stdio.FreadRegularInv

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

/-- The task and selected address space carried by a live regular fread. -/
structure FreadTask (first m : KernelData) : Prop where
  space : Memory.space m=Memory.space first
  single : SingleSpaceId m
  current : m.current=first.current
  timer : NoArmedTimer m

namespace FreadTask

theorem kept {first m k W} (h : FreadTask first m) (fr : KeptBytes m k W) : FreadTask first k := by
  obtain ⟨_,eq⟩ := fr.eq
  exact ⟨fr.space.trans h.space,h.single.kept fr,eq ▸ h.current,eq ▸ h.timer⟩

theorem callback {first a o rs} (h : FreadTask first a.caller.mem)
    (p : ReadFile.Post a o rs) (ready : ReadFile.Ready a) : FreadTask first o.store := by
  have space := (p.memory ready).1.trans h.space
  have timer := p.noTimer ready
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := p
  have input := h.kept (ReadRequest.frame a.caller a.buf)
  have entered := input.single.phase inc (inc.current.symm.trans cur)
  have returned : SingleSpaceId out := by
    cases data with
    | error _ => exact entered
    | copied count mid _ _ _ fr _ _ =>
      obtain ⟨task,now,only⟩ := entered.kept fr
      exact ⟨task,now,only⟩
  obtain ⟨_,stores,_⟩ := actual.writes ready.scratch (ReadFile.Across.of_data inc cur data back)
  obtain ⟨_,eq⟩ := stores.eq
  exact ⟨space,(returned.phase back (data.current.trans cur)).kept stores,
    eq ▸ back.current.trans (data.current.trans (inc.current.trans input.current)),timer⟩

theorem refill {first c n m a o log} (h : FreadTask first m) (step : Fread.RefillStep c n m a o log) :
    FreadTask first o.store := by
  obtain ⟨u,mode,v,loop,child⟩ := step.oriented
  have link : KeptBytes u.store a.caller.mem [(Fread.childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  exact ((h.kept mode.frame).kept link).callback step.result step.ready

theorem history {c n m log} (one : SingleSpaceId c.mem) (timer : NoArmedTimer c.mem)
    (past : Fread.History c n m log) : FreadTask c.mem m := by
  induction past with
  | start copy => exact (show FreadTask c.mem c.mem from ⟨rfl,one,rfl,timer⟩).kept copy.frame
  | next _ step _ ih => exact ih.refill step

theorem result {c o log} (one : SingleSpaceId c.mem) (timer : NoArmedTimer c.mem)
    (out : Fread.Result c o log) : FreadTask c.mem o.store := by
  cases out with
  | full past _ => exact history one timer past
  | sticky past _ stop _ =>
    obtain ⟨u,mode,_,store⟩ := stop
    exact store ▸ (history one timer past).kept mode.frame
  | stopped past _ step _ store _ => exact store ▸ (history one timer past).refill step

end FreadTask
end ProvableZdr.Llama2c.ReadCheckpoint
