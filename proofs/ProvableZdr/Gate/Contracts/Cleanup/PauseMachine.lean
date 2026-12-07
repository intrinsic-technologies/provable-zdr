import ProvableZdr.Gate.Contracts.Cleanup.PauseCuts
import ProvableZdr.Gate.Contracts.Cleanup.ScrubFetch

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Control

/-- The blocked task has no user or parked context. Its mapped bytes, including
the completed wipe, still belong to the same address space. -/
private theorem blocked_scrub {h s u d es} (old : ScrubProgress h s)
    (blocked : scrubContext u = none) (bytes : ∀ addr, gateByte u addr = gateByte s addr)
    (guard : PauseGuard (h ++ [⟨s,d,u,es⟩]) u) :
    ScrubProgress (h ++ [⟨s,d,u,es⟩]) u := by
  let edge := Edge.mk s d u es
  have reads {start stop byte} (before : filled s start stop byte) : filled u start stop byte :=
    fun addr lo hi => (bytes addr).trans (before addr lo hi)
  constructor
  · intro ctx live; simp [blocked] at live
  · intro pre e tail split peer ctx source site start count byte progress
    rcases List.eq_nil_or_concat tail with rfl | ⟨prior,last,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
      exact reads progress.observed
    · have eqn : h ++ [edge] = (pre ++ e :: prior) ++ [last] := by
        simpa only [List.concat_eq_append,List.append_assoc,List.cons_append] using split
      exact old.peer pre e prior (List.append_singleton_inj.mp eqn).1 peer ctx source site start count byte progress
  · intro paused
    apply reads
    apply old.terminal
    rcases paused with ⟨_,live,_⟩ | ⟨e,member,atPause⟩
    · simp [blocked] at live
    · rcases List.mem_append.mp member with past | last
      · exact .inr ⟨e,past,atPause⟩
      · obtain rfl := List.mem_singleton.mp last
        exact .inl atPause

  · exact fun _ => guard

/-- The actual blocking pause reply preserves the after-state of every machine
obligation, including the mapped ELF image, file-page separation and any
previously established observation that the BSS is zero. -/
theorem pid1_pause_machine {h s w} (inv : Invariant installed h s w)
    {c : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some c)
    (nr : Engine.syscallNumber c.entry.context = 34) :
    ∃ u, Engine.step P s (.reply []) = .next u [] ∧
      MachineControl (h ++ [⟨s,.reply [],u,[]⟩]) u := by
  obtain ⟨u,t,step,off,after,blocked,_,_,_,frame⟩ :=
    pid1_pause_reply_frame inv.endpoint.pid1Quiet pending nr (inv.endpoint.pid1Process.seccomp c) []
  let old := inv.endpoint.refined.machine
  let hist := h ++ [Edge.mk s (.reply []) u []]
  have before : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have spaces : u.external.spaces = s.external.spaces := by rw [frame.kernel]
  have backing : u.external.backing = s.external.backing := by rw [frame.kernel]
  have files : u.external.fileSystem = s.external.fileSystem := by rw [frame.kernel]
  have idle : ¬selected u := by simp [selected,off]
  have context : scrubContext u = none := by simp [scrubContext,after,blocked,bind,Option.bind]
  have bytes (addr : Nat) : gateByte u addr = gateByte s addr := by
    simp only [gateByte,before,after,frame.space,spaces,KernelData.space?,backing,bind,Option.bind]
  have guard : PauseGuard hist u := pid1_blocked_pause_guard inv pending nr step
  have images : ImageLayout hist u := by
    obtain ⟨arg,cfg,ch,vm,boot,atVM,bound,map⟩ := old.images.source
    refine ⟨?_,arg,cfg,ch,vm,?_,?_,backing ▸ bound,?_⟩
    · intro task lookup
      cases Option.some.inj (after.symm.trans lookup)
      exact frame.space.trans (old.images.taskSpace _ before)
    · cases h <;> exact boot
    · simpa only [KernelData.space?,spaces] using atVM
    · simpa only [backing] using map
  have dispatcher : DispatcherFrame u := by
    constructor <;> intro ctx live <;> simp [context] at live
  have priv : PrivateWrites u.external := by
    constructor
    · simpa only [KernelData.space?,spaces] using old.privateWrites.anonymous
    · simpa only [KernelData.space?,spaces,files] using old.privateWrites.disjoint
  refine ⟨u,step,fun _ => gate_code_in_image images,?_,fun user => (idle user).elim,
    fun user => (idle user).elim,fun user => (idle user).elim,fun user => (idle user).elim,
    blocked_scrub old.scrub context bytes guard,images,dispatcher,priv,
    old.backingPages.of_frame (by simp only [KernelData.space?,spaces]) (by rw [backing]; exact Nat.le_refl _)⟩
  intro initial cur fromBoot now x member
  apply old.mappings initial cur (by cases h <;> exact fromBoot) _ x member
  simpa only [KernelData.space?,spaces] using now

end ProvableZdr.Gate.Proof.Cleanup
