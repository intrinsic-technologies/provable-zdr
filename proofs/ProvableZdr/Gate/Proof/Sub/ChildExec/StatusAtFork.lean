import ProvableZdr.Gate.Proof.Sub.ChildExec.PipeReaders

namespace ProvableZdr.Gate.Proof.Sub.ChildExec

open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Sub.ExecIsolation Sub.Pid1OpenSites Extra.ChildTrack

/-- The read end installed by the status pipe allocation is still held by PID 1
at the pending fork. Every later prepare close names a writable end. -/
theorem statusAtFork (frame : Pid1FdsFrame) (starting : Sub.Pid1OpenSites.Launch.LaunchStarting)
    (window : OutputToClock) {h fork tid p w} (inv : Invariant installed h fork.before w)
    (valid : (monAt installed (h ++ [fork])).valid = true) (birth : Birth h fork tid p) :
    LedgerReads h p.status := by
  obtain ⟨call,pending,nr,_⟩ := birth.2.2.2.1
  obtain ⟨_,active',rec',_,_,_,slot'⟩ := birth.2.2.2.2.1
  obtain ⟨i,q,_,output,status,_,_,active,rec,_,_,slot,_,pre,o,mid,st,tail,split,alloc,allocSt⟩ :=
    Pid1Prov.orderedPipeAllocations_at_fork inv inv.sourceFacts pending nr
  have same := pipe_across_fork (by decide : 0 < 2) inv valid active rec slot active' rec' slot'
  obtain ⟨_,_,_,_,_,_,_,seen,who,nr293,created,_⟩ := allocSt.record
  have atSt : h = (pre ++ o :: mid) ++ st :: tail := by simp [split]
  obtain ⟨_,cutSt⟩ := inv.prefix (pre ++ o :: mid).length st (by rw [atSt]; simp)
  rw [atSt,List.take_left] at cutSt
  have stepSt := (CallSetup.last_segment (atSt ▸ inv.reached)).1
  have anchor := readEnd_at_alloc frame cutSt stepSt seen who nr293 created
  have fresh : st.before.external.pipes.contains status = false :=
    allocationFresh cutSt cutSt.sourceFacts (MachineInv.step cutSt cutSt.sourceFacts.machine stepSt)
      stepSt seen who nr293 created
  have base := simplex_fresh cutSt (ledgerAt cutSt cutSt.sourceFacts.prefixMachine frame) fresh
  have kept := ledger_keep frame tail (base := (pre ++ o :: mid) ++ [st]) (post := []) inv
    (by simp [split]) (by
      intro past e rest part n args fd
      have position : h = pre ++ o :: ((mid ++ st :: past) ++ e :: rest) := by simp [split,part]
      rcases prepDescriptorKind starting window inv pending nr position alloc active fd with
        pipe | ⟨close,id0,fd0,closing,arg⟩
      · exact .inl pipe
      refine .inr ⟨close,?_⟩
      have beforeE : h = ((pre ++ o :: mid) ++ (st :: past)) ++ e :: rest := by simp [split,part]
      obtain ⟨_,cutE⟩ := inv.prefix ((pre ++ o :: mid) ++ (st :: past)).length e (by rw [beforeE]; simp)
      rw [beforeE,List.take_left] at cutE
      have simplex := simplex_keep frame (st :: past) (base := pre ++ o :: mid) (post := e :: rest) inv beforeE (by
        intro prior x later section_ number a reply
        have atX : h = pre ++ o :: ((mid ++ prior) ++ x :: (later ++ e :: rest)) := by
          rw [beforeE, section_]
          simp
        exact (prepDescriptorKind starting window inv pending nr atX alloc active reply).imp (fun h => h) (·.1)) base
      rw [arg]
      exact close_not_readable (ledgerAt cutE cutE.sourceFacts.prefixMachine frame) simplex closing) anchor
  rw [same]
  simpa [split] using kept

end ProvableZdr.Gate.Proof.Sub.ChildExec
