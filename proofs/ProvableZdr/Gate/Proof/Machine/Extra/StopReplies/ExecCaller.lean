import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.Held
import ProvableZdr.Gate.Proof.Machine.ProcessExecComplete

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies.Exec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

/-- Replacing the exec caller preserves every parked or blocked peer. A new
image can change its own address space, but keeps each blocked peer's space. -/
theorem caller {h s k u tid old fresh entry} (held : Held h s k)
    (found : k.task? tid = some old) (pending : old.phase = .syscall entry)
    (phase : fresh.phase = .syscall entry ∨ fresh.phase = .user)
    (robust : fresh.robustHead = 0) (process : fresh.process = old.process)
    (signals : fresh.pendingSignals ⊆ old.pendingSignals)
    (tasks : ∀ id, u.task? id = if tid = id then some fresh else k.task? id)
    (groups : ∀ pid p, u.process? pid = some p → ∃ before, k.process? pid = some before ∧ p.sharedPending ⊆ before.sharedPending)
    (files : u.openFiles = k.openFiles) (sockets : u.sockets = k.sockets)
    (pipes : u.pipes = k.pipes) (ident : u.nextPidIdentity = k.nextPidIdentity)
    (fs : u.fileSystem = k.fileSystem)
    (spaces : ∀ id t e w, k.task? id = some t → t.phase = .blocked e w → u.space? t.space = k.space? t.space) :
    Held h s u := by
  have prior := held.stop
  have rows {id t} (hit : u.task? id = some t) : (id = tid ∧ t = fresh) ∨ k.task? id = some t := by
    rw [tasks] at hit
    split at hit
    · cases hit; exact .inl ⟨(by symm; assumption),rfl⟩
    · exact .inr hit
  have empty : fresh.heldWait = none := by rcases phase with ph | ph <;> simp [Task.heldWait,ph]
  have keptWait {id t w} (hit : u.task? id = some t) (eq : t.heldWait = some w) : k.task? id = some t := by
    rcases rows hit with ⟨_,rfl⟩ | row
    · rw [empty] at eq; cases eq
    · exact row
  refine ⟨collapse (m := paused s k) (a := []) (b := []) (es := []) (fs := []) ?_,?_⟩
  · refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
    · apply debug_of_saved _ (fun _ _ _ _ on => by cases on)
      intro id t hit
      rcases rows hit with ⟨rfl,rfl⟩ | row
      · obtain ph | ph := phase
        · rw [ph,← pending]; exact saved_of_stop prior _ _ found
        · rw [ph]; trivial
      · exact saved_of_stop prior _ _ row
    · intro id t e hit en
      have was : ∃ before, k.task? id = some before ∧ entryOf before.phase = some e := by
        rcases rows hit with ⟨rfl,rfl⟩ | row
        · rcases phase with ph | ph
          · exact ⟨_,found,(pending.trans ph.symm) ▸ en⟩
          · rw [ph] at en; cases en
        · exact ⟨_,row,en⟩
      obtain ⟨before,seen,b⟩ := was
      exact issued_next (prior.issue _ _ _ seen b) _ ⟨_,seen,b⟩ ⟨_,hit,en⟩
    · simpa only [paused,usableFiles,KernelData.pipe?,KernelData.socket?,files,pipes,sockets] using prior.files
    · apply List.all_eq_true.mpr
      rintro ⟨id,t⟩ mem
      have hit : u.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
      cases hw : t.heldWait with
      | none => simp [hw]
      | some w =>
        have was := keptWait hit hw
        have ok := List.all_eq_true.mp prior.sockets.1 (id,t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
        simpa only [paused,files,sockets,KernelData.nextPidIdentity] using ok
    · simpa only [paused,socketErrors,KernelData.socket?,sockets] using prior.sockets.2
    · intro id t w hit hw
      simpa only [paused,retainedFile,files] using prior.held _ _ _ (keptWait hit hw) hw
    · intro id t e w hit ph scope
      change u.task? id = some t at hit
      have was := keptWait hit (show t.heldWait = some w by simp [Task.heldWait,ph])
      have sp := spaces _ _ _ _ was ph
      have exe : childExecutable (paused s u) id = childExecutable (paused s k) id := by
        change (((u.task? id).bind (fun t => u.space? t.space)).bind _) = (((k.task? id).bind (fun t => k.space? t.space)).bind _)
        simp only [hit,was,Option.bind_some]; exact congrArg (·.bind (·.executable)) sp
      obtain ⟨args,reset,roles⟩ := prior.blocked _ _ _ _ was ph (exe ▸ scope)
      exact ⟨waitArgs_of_space (s := paused s k) (t := t) sp fs args,by simpa only [paused,resetError,sockets,files] using reset,roles⟩
    · intro id t p hit gp i queued
      obtain ⟨before,bp,sub⟩ := groups _ _ gp
      rcases rows hit with ⟨rfl,rfl⟩ | row
      · exact prior.signals _ _ _ found (process ▸ bp) i (queued.imp (fun x => signals x) (fun x => sub x))
      · exact prior.signals _ _ _ row bp i (queued.imp (fun x => x) (fun x => sub x))
    · intro id t hit
      rcases rows hit with ⟨_,rfl⟩ | row
      · refine ⟨robust,?_⟩
        rcases phase with ph | ph <;> simp [Task.exitWork,ph]
      · exact prior.exitWork _ _ row
    · simpa only [paused,SocketOwnership,SocketIdsBelowNext,KernelData.socket?,sockets,files] using prior.ownership
  · intro id t ctx addr hit
    rcases rows hit with ⟨_,rfl⟩ | row
    · rcases phase with ph | ph <;> rw [ph] <;> exact nofun
    · exact held.noStart _ _ _ _ row

theorem setCaller {h s k tid old fresh entry} (held : Held h s k)
    (found : k.task? tid = some old) (pending : old.phase = .syscall entry)
    (phase : fresh.phase = .syscall entry ∨ fresh.phase = .user)
    (robust : fresh.robustHead = 0) (process : fresh.process = old.process)
    (signals : fresh.pendingSignals ⊆ old.pendingSignals) : Held h s (k.setTask tid fresh) :=
  caller held found pending phase robust process signals (fun _ => task?_setTask ..)
    (fun _ p gp => ⟨p,gp,fun _ x => x⟩) rfl rfl rfl rfl rfl (fun _ _ _ _ _ _ => rfl)

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies.Exec
