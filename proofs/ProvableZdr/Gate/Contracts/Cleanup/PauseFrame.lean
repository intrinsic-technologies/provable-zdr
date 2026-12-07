import ProvableZdr.Gate.Contracts.Cleanup.TerminalScrub
import ProvableZdr.Gate.Contracts.Cleanup.Monitor
import ProvableZdr.Gate.Proof.Engine
import LinuxUserProofs.Instructions.Syscall

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem pauseGuard_run {h s u i} (old : TerminalPauseGuard installed h s)
    (inode : u.external.fileSystem.contents.get? 7 = s.external.fileSystem.contents.get? 7)
    (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    TerminalPauseGuard installed (h ++ [⟨s,.run i,u,[]⟩]) u := by
  let e := Edge.mk s (.run i) u []
  have ns := nsm_silent (e := e) log
  have call : e.call = none := rfl
  have events : e.events = [] := rfl
  have same (a : Monitor) : observe installed a e = a := by
    simp [observe,call,events,ns,Id.run,bind,pure,forIn]
    rfl
  change TerminalPauseGuard installed (h ++ [e]) u
  apply old.frame inode <;> simp [monAt,monitor,List.foldl_append,same]

theorem pauseGuard_stos {h s w u} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x4000a7) (i : StepInputs)
    (step : Engine.step P s (.run i) = .next u []) :
    TerminalPauseGuard installed (h ++ [⟨s,.run i,u,[]⟩]) u := by
  have old := inv.endpoint.memory.terminalPause (.inl ⟨_, Control.activeContext active.1 active.2,
    show s.RIP.toNat ∈ 0x4000a7 :: ReleasePC.pauseLoop by rw [pc]; decide⟩)
  obtain ⟨_,_,_,_,run,_,_,_,_,_,_,store,_⟩ := terminal_scrub_iteration inv active pc i
  cases (Step.Result.next.inj (run.symm.trans step)).1
  rw [Memory.writeByte_eq] at store
  exact pauseGuard_run old (by rw [store]) (by rw [store])

end ProvableZdr.Gate.Proof.Cleanup
