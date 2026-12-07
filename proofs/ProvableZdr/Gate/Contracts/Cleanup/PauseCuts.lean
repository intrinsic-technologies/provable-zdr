import ProvableZdr.Gate.Contracts.Cleanup.PauseTrace

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A blocked pause can only invalidate an existing monitor. Every attempt and
the prior truncation state remain available even when the guard fails. -/
theorem blocking_pause_observation {a : Monitor} {e : Edge} {args : Syscalls.RawArguments}
    (silent : e.events.filterMap installed.vsock.output = []) (ns : installed.nsm.observe e = ([],[]))
    (call : e.call = some ⟨pid1,34,args,none⟩) :
    observe installed a e = a ∨ observe installed a e = {a with valid := false} := by
  simp [observe,call,ns,silent,Id.run,bind,pure,forIn]
  split <;> by_cases present : 7 ∈ e.before.external.fileSystem.contents <;>
    cases a.truncateAttempted <;> simp [present]

private theorem blocked_wire {h u w} (off : u.external.current = none) (site : siteAt h u = .cleanup) :
    WireRefinement installed h u w := by
  have idle : ¬gateUser u := by simp [gateUser,off]
  constructor
  · intro _ user; exact (idle user).elim
  · intro _ _ _ _ _ reading; simp [site] at reading
  · intro user; exact (idle user).elim
  · intro _ _ _ _ _ writing; simp [site,Site.writes] at writing
  · intro user; exact (idle user).elim
  · intro user; exact (idle user).elim
  · intro user; exact (idle user).elim
  · intro user; exact (idle user).elim
  · intro user; exact (idle user).elim
  · intro _ allowed; simp [site] at allowed

/-- A blocking pause frame preserves both kernel ID domains. PID 1 already
existed before the reply. All other task lookups are identical. -/
private theorem pause_lifetime {h s w u t} (inv : Invariant installed h s w)
    (c : KernelData.PendingSyscall s.external pid1) (frame : PauseFrame s u c.task t)
    (off : u.external.current = none)
    (call : (Edge.mk s (.reply []) u []).call = some ⟨pid1,34,Engine.syscallArguments c.entry.context,none⟩) :
    ChildLifetime (h ++ [⟨s,.reply [],u,[]⟩]) u := by
  apply inv.endpoint.refined.lifetime.advance (e := ⟨s,.reply [],u,[]⟩)
  · simp [childAfter,call]
  · intro id mem
    apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
    change (s.external.task? id).isSome = true
    by_cases parent : id = pid1
    · subst id; exact c.present
    · rw [←frame.peer id parent]; exact Std.TreeMap.mem_iff_isSome_getElem?.mp mem
  · intro id mem
    change id ∈ u.external.processes at mem
    rwa [frame.kernel] at mem
  · intro _ _ selected
    simp [off] at selected

/-- The actual reply retains the monitor and inode guard in the blocked successor,
even after PID 1 has ceased to have a pending syscall. -/
theorem pid1_blocked_pause_guard {h s w u} (inv : Invariant installed h s w)
    {c : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some c)
    (nr : Engine.syscallNumber c.entry.context = 34) (step : Engine.step P s (.reply []) = .next u []) :
    TerminalPauseGuard installed (h ++ [⟨s,.reply [],u,[]⟩]) u := by
  obtain ⟨v,t,ran,_,after,blocked,_,_,_,frame⟩ :=
    pid1_pause_reply_frame inv.endpoint.pid1Quiet pending nr (inv.endpoint.pid1Process.seccomp c) []
  cases (Step.Result.next.inj (ran.symm.trans step)).1
  let e := Edge.mk s (.reply []) u []
  let hist := h ++ [e]
  have call : e.call = some ⟨pid1,34,Engine.syscallArguments c.entry.context,none⟩ := by
    simp [e,Edge.call,c.selected,pending,after,blocked,nr,bind,pure,Option.bind]
  have guard := inv.endpoint.memory.pendingPause c nr
  have same := blocking_pause_observation (a := monAt installed h) (e := e) rfl (nsm_silent (by
    change u.external.drivers.nsmRequests = s.external.drivers.nsmRequests; rw [frame.kernel])) call
  have snoc : monAt installed hist = {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
      simp [hist,monAt,monitor,List.foldl_append]
  apply guard.frame (by change u.external.fileSystem.contents.get? 7 = _; rw [frame.kernel])
  all_goals rw [snoc]
  all_goals rcases same with kept | kept <;> rw [kept]

/-- A peer socket turn preserves the same guard, including when PID 1 remains blocked
and the endpoint's pending-syscall implication is vacuous. -/
theorem pause_guard_network {h s id event u es} (guard : TerminalPauseGuard installed h s)
    (protocols : ∀ id sock, s.external.socket? id = some sock → ∃ st, sock.protocolState = .vsock st)
    (step : Engine.step P s (.network id event) = .next u es) :
    TerminalPauseGuard installed (h ++ [⟨s,.network id event,u,es⟩]) u := by
  have empty := network_no_events protocols step
  have mon := (network_observations (h := h) (network_silent step empty) empty).2
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  have inode := congrArg (fun k : KernelState => k.external.fileSystem.contents.get? 7) view
  change u.external.fileSystem.contents.get? 7 = s.external.fileSystem.contents.get? 7 at inode
  apply guard.frame inode <;> rw [mon]

/-- The actual pause transition preserves every cleanup memory cut, the
pending-kill and overflow guards, the wire cuts and child-lifetime bound. -/
theorem pid1_pause_cuts {h s w} (inv : Invariant installed h s w)
    (site : siteAt h s = .cleanup)
    {c : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some c)
    (nr : Engine.syscallNumber c.entry.context = 34) :
    ∃ u, Engine.step P s (.reply []) = .next u [] ∧
      let hist := h ++ [Edge.mk s (.reply []) u []]
      MachineCuts installed hist u w ∧ KillCut installed hist u ∧ OverflowCleanup installed hist u ∧
        WireRefinement installed hist u w ∧ ChildLifetime hist u := by
  obtain ⟨u,t,step,off,after,blocked,_,_,_,frame⟩ :=
    pid1_pause_reply_frame inv.endpoint.pid1Quiet pending nr (inv.endpoint.pid1Process.seccomp c) []
  let e := Edge.mk s (.reply []) u []
  let hist := h ++ [e]
  have call : e.call = some ⟨pid1,34,Engine.syscallArguments c.entry.context,none⟩ := by
    simp [e,Edge.call,c.selected,pending,after,blocked,nr,bind,pure,Option.bind]
  have idle : u.external.current ≠ some pid1 := by simp [off]
  have wire : WireRefinement installed hist u w := by
    apply blocked_wire off
    have past : enterSite u = none := by simp [enterSite,off]
    simpa only [hist,e,siteAt,past,Option.getD_none,List.foldl_append,List.foldl_cons,List.foldl_nil] using site
  have nsLog : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [frame.kernel]
  have observed := blocking_pause_observation (a := monAt installed h) rfl (nsm_silent (e := e) nsLog) call
  have held : (monAt installed hist).session = (monAt installed h).session := by
    change (monAt installed (h ++ [e])).session = _
    simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    rcases observed with same | same <;> rw [same]
  have low (a : Nat) (lo : 0x1000 ≤ a) (hi : a < 0x3000) : Control.gateByte u a = none := by
    have old := inv.endpoint.memory.lowPagesClear a lo hi
    have prior : s.external.task? pid1 = some c.task := Option.get_mem c.present
    have spaces : u.external.spaces = s.external.spaces := by rw [frame.kernel]
    have backing : u.external.backing = s.external.backing := by rw [frame.kernel]
    simpa only [Control.gateByte,after,prior,frame.space,KernelData.space?,spaces,backing,bind,Option.bind] using old
  refine ⟨u,step,⟨fun a => (idle a.1).elim,fun cur => (idle cur).elim,fun cur => (idle cur).elim,
    fun cur => (idle cur).elim,fun _ => pid1_blocked_pause_guard inv pending nr step,
    fun selected => (idle selected.1).elim,SendPendingCut.frame inv.endpoint.memory.sendPending held,low⟩,⟨fun user => (idle user.1).elim,fun user => (idle user.1).elim,?_⟩,
    ?_,wire,pause_lifetime inv c frame off call⟩
  · intro task entry found phase kill
    cases Option.some.inj (after.symm.trans found)
    rw [blocked] at phase
    rcases phase with bad | ⟨_,same⟩
    · contradiction
    · cases same; rw [nr] at kill; contradiction
  · change OverflowCleanup installed hist u
    have before : s.external.task? pid1 = some c.task := Option.get_mem c.present
    have sameFd (fd : Nat) : descriptorFile? u pid1 fd = descriptorFile? s pid1 fd := by
      have tbl : u.external.fileTables = s.external.fileTables := by rw [frame.kernel]
      have files : u.external.openFiles = s.external.openFiles := by rw [frame.kernel]
      simp only [descriptorFile?,before,after,bind,Option.bind,frame.files,KernelData.fileTable?,tbl,files]
    have ns : installed.nsm.observe e = ([],[]) := nsm_silent (by change u.external.drivers.nsmRequests = s.external.drivers.nsmRequests; rw [frame.kernel])
    have silent : e.events.filterMap installed.vsock.output = [] := rfl
    let a := monAt installed h
    have unchanged := blocking_pause_observation (a := a) silent ns call
    intro seen
    have old : OverflowSeen h := by
      obtain ⟨z,mem,late⟩ := seen
      rcases List.mem_append.mp mem with left | right
      · exact ⟨z,left,late⟩
      · obtain rfl := List.mem_singleton.mp right
        obtain ⟨obs,_,hcall,_,number,_⟩ := late
        cases Option.some.inj (call.symm.trans hcall)
        exact (by decide : (34 : Nat) ≠ 228) number |>.elim
    obtain ⟨ph,attempt,pipes⟩ := inv.endpoint.overflow old
    have mon : monAt installed hist = {observe installed a e with pos := a.pos + 1} := by
      simp [a,hist,monAt,monitor,List.foldl_append]
    rw [mon]
    rcases unchanged with same | same <;> rw [same]
    all_goals
      refine ⟨ph,attempt,?_⟩
      intro guard fd f desc pipe
      rcases guard with here | tried
      · exact (idle here.1).elim
      · apply pipes (.inr tried) fd f _ pipe; exact (sameFd fd).symm.trans desc

end ProvableZdr.Gate.Proof.Cleanup
