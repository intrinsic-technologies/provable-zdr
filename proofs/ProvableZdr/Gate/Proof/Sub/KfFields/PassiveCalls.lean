import ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors

namespace ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

private theorem pipe_slot {s u : KernelState} {old new : Task} {fd f p}
    («slots» : EntriesKept s.external u.external) (files : FilesKept s.external u.external)
    (prior : s.external.task? pid1 = some old) (now : u.external.task? pid1 = some new)
    (table : new.fileTable = old.fileTable) (seen : descriptorFile? s pid1 fd = some f) (kind : f.target = .pipe p) :
    ∃ g, descriptorFile? u pid1 fd = some g ∧ g.target = .pipe p ∧ g.status = f.status := by
  simp only [descriptorFile?,prior,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at seen
  obtain ⟨tab,tr,d,slot,hit⟩ := seen
  obtain ⟨tab',tr',slot',live⟩ := «slots» old.fileTable fd d ⟨tab,tr,slot,Option.isSome_of_eq_some hit⟩
  obtain ⟨g,got⟩ := Option.isSome_iff_exists.mp live
  obtain ⟨b,was,status,target⟩ := files.opened _ _ got
  cases Option.some.inj (was.symm.trans hit)
  have plain : PlainTarget f.target := by rw [kind]; exact ⟨fun _ => nofun,fun _ => nofun,fun _ => nofun⟩
  exact ⟨g,by simp only [descriptorFile?,now,Option.bind_eq_bind,Option.bind_some,table,tr',slot',got],
    (target.eq plain).trans kind,status⟩

/-- Retrying a child preserves the pipe status bits at PID 1's selected fork instruction.
The source fork witnesses, including both descriptor entries, transport through the retry. -/
theorem fork_statuses {s u tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : ForkPipeStatuses u := by
  by_cases parent : tid = pid1
  · subst tid; exact parent_fork_statuses mi step
  have frame := KernelFrame.resume mi step
  have «slots» := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
    ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors.entryRows) mi step
  obtain ⟨_,_,_,_,_,_,_,_,_,hist,_,_⟩ := frame.trace
  intro selected pc number
  have current := hist.current _ selected.1
  have user := selected.2
  obtain ⟨t,got,active⟩ : ∃ t, u.external.task? pid1 = some t ∧ t.phase.isUser = true := by
    cases row : u.external.task? pid1 with
    | none => simp [row] at user
    | some t => exact ⟨t,rfl,by simpa only [row,Option.any_some] using user⟩
  obtain ⟨b,was,keep⟩ := hist.others pid1 t (Ne.symm parent) got
  obtain ⟨b',seen,_,ph,_⟩ := hist.tasks pid1 t got
  cases Option.some.inj (seen.symm.trans was)
  have userPhase : t.phase = .user := by cases h : t.phase <;> first | rfl | (rw [h] at active; cases active)
  have before : Control.selected s := ⟨current,by rw [was]; simp [ph userPhase,Task.Phase.isUser]⟩
  obtain ⟨r,_,eq⟩ := Resume.resume_cases step
  obtain ⟨i,o,p,q,si,so,pi,vi,po,vo⟩ := mi.fds.2.2.2 before (by simpa only [eq] using pc) (by simpa only [eq,X86.State.regValue] using number)
  obtain ⟨i',si',pi',vi'⟩ := pipe_slot «slots» frame.files was got keep.2.1 si pi
  obtain ⟨o',so',po',vo'⟩ := pipe_slot «slots» frame.files was got keep.2.1 so po
  exact ⟨i',o',p,q,si',so',pi',vi'.trans vi,po',vo'.trans vo⟩

end ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
