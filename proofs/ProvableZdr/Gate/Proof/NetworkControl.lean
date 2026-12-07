import ProvableZdr.Gate.Proof.Network
import ProvableZdr.Gate.Contracts.Wire.WrapperCut
import ProvableZdr.Gate.Proof.CryptoReturn

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/-- A peer changes only network objects. The parent registers, mapped byte
readback and active attempt that identify a kill remain observable. -/
theorem network_killCut {h s u id event es} (old : KillCut installed h s)
    (view : engineSocketView u = engineSocketView s)
    (mon : monAt installed (h ++ [⟨s,.network id event,u,es⟩]) =
      {monAt installed h with pos := (monAt installed h).pos + 1}) :
    KillCut installed (h ++ [⟨s,.network id event,u,es⟩]) u := by
  have project {α : Sort _} (f : KernelState → α) :
      f (engineSocketView u).machine = f (engineSocketView s).machine :=
    congrArg f (congrArg EngineSocketView.machine view)
  have user : gateUser u = gateUser s := project gateUser
  have pc : u.RIP = s.RIP := project (fun x : KernelState => x.RIP)
  have regs (reg : X86.Syntax.Reg) : u.regValue reg = s.regValue reg :=
    project (fun x : KernelState => x.regValue reg)
  have task : u.external.task? pid1 = s.external.task? pid1 :=
    project (fun x : KernelState => x.external.task? pid1)
  have proc (tid : ProcessId) : u.external.process? tid = s.external.process? tid :=
    project (fun x : KernelState => x.external.process? tid)
  have signal (tid : Tid) : u.external.signalGroup? tid = s.external.signalGroup? tid :=
    project (fun x : KernelState => x.external.signalGroup? tid)
  have target (arg) : ActiveKillTarget installed (h ++ [⟨s,.network id event,u,es⟩]) u arg ↔
      ActiveKillTarget installed h s arg := by simp only [ActiveKillTarget, mon, proc, signal]
  constructor
  · simpa only [user, pc, regs, target] using old.call
  · simpa only [user, pc, regs, target] using old.syscall
  · simpa only [task, target] using old.pending

theorem network_lifetime {h s u id event es} (old : ChildLifetime h s)
    (view : engineSocketView u = engineSocketView s) :
    ChildLifetime (h ++ [⟨s,.network id event,u,es⟩]) u := by
  have same := congrArg EngineSocketView.machine view
  have tasks : u.external.tasks = s.external.tasks := congrArg (fun k => k.external.tasks) same
  have groups : u.external.processes = s.external.processes := congrArg (fun k => k.external.processes) same
  have current : u.external.current = s.external.current := congrArg (fun k => k.external.current) same
  have rip : u.RIP = s.RIP := congrArg (fun k => k.RIP) same
  apply old.advance (e := ⟨s,.network id event,u,es⟩) rfl
  · exact fun _ found => tasks ▸ found
  · exact fun _ found => groups ▸ found
  · simpa only [current, KernelData.task?, tasks, rip] using old.parent

namespace Control
/-- The user-mode wrapper and the saved CALL still precede the same syscall
after peer traffic. Receiver and sender cuts retain the original buffer
base, record boundary, and active REP attempt. -/
theorem network_wrappers {h s w id event u es} (old : WireRefinement installed h s w)
    (view : engineSocketView u = engineSocketView s)
    (descriptors : ∀ ch : SessionFd, ch.live installed s → ch.live installed u)
    (empty : es = []) (rx : rxAt installed (h ++ [⟨s,.network id event,u,es⟩]) = rxAt installed h)
    (mon : monAt installed (h ++ [⟨s,.network id event,u,es⟩]) =
      {monAt installed h with pos := (monAt installed h).pos+1}) :
    let hist := h ++ [Edge.mk s (.network id event) u es]
    ReadWrapperCut installed hist u ∧ WriteWrapperCut installed hist u w := by
  let e := Edge.mk s (.network id event) u es
  have project {α : Sort _} (f : KernelState → α) :
      f (engineSocketView u).machine = f (engineSocketView s).machine :=
    congrArg f (congrArg EngineSocketView.machine view)
  have user : gateUser u = gateUser s := project gateUser
  have pc : u.RIP = s.RIP := project (fun x : KernelState => x.RIP)
  have enter : enterSite u = enterSite s := project enterSite
  have owner : siteAt (h ++ [e]) u = siteAt h s := by
    simp only [siteAt,e,List.foldl_append,List.foldl_cons,List.foldl_nil,enter]
    cases enterSite s <;> rfl
  have frame : WrapperFrame installed h e := ⟨fun r _ => project (fun x : KernelState => x.regValue r),
    fun a n => project (fun x : KernelState => memory x pid1 a n),descriptors,owner,mon,rx,by simp [e,empty]⟩
  have fresh : gateUser e.before → (∃ i, e.decision = .run i) →
      e.before.RIP.toNat ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites := by
    rintro _ ⟨_,bad⟩; contradiction
  constructor
  · apply old.readWrapper.advance frame (fun a => user ▸ a) (fun pos => pc ▸ pos) fresh (fun _ => rfl)
  · apply old.writeWrapper.advance frame (fun a => user ▸ a) (fun pos => pc ▸ pos) fresh (fun _ => rfl)

/-- A peer step retains the very same crypto invocation, remaining RAM path,
and caller boundary, even when the network step changes socket credit. -/
theorem LiveCrypto.peer {h s d u es} (old : LiveCrypto h s)
    (other : CryptoBridge.Other pid1 s d) (step : Engine.step P s d = .next u es) :
    LiveCrypto (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨pre, call, suffix, img, ret, hist, issued, c, edges, inside, ram, fuel, path, live⟩ := old
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
  have kept := c.cert.frame live other step trivial
  refine ⟨pre, call, suffix ++ [⟨s,d,u,es⟩], img, ret, ?_, issued, c, acceptedEdges_snoc edges step, ?_,
    ram, fuel, path, kept⟩
  · simp [hist, List.append_assoc]
  · intro e member selected
    rcases List.mem_append.mp member with prior | last
    · exact inside e prior selected
    · obtain rfl := List.mem_singleton.mp last
      exact c.inside kept selected

private theorem region_peer {h ctx start count byte} (reg : StosRegion h ctx start count byte)
    (e : Edge) (peer : ∀ i, e.decision ≠ .run i) : StosRegion (h ++ [e]) ctx start count byte := by
  rcases reg with fixed | fixed | ⟨site, dst, pre, entry, tail, original, hist, saved, pc, run,
    selected, base, len, value, live⟩
  · exact .inl fixed
  · exact .inr (.inl fixed)
  · refine .inr (.inr ⟨site, dst, pre, entry, tail ++ [e], original, ?_, saved, pc, run,
      selected, base, len, value, ?_⟩)
    · simp [hist, List.append_assoc]
    · intro edge member i ran active
      rcases List.mem_append.mp member with prior | last
      · exact live edge prior i ran active
      · obtain rfl := List.mem_singleton.mp last
        exact (peer i ran).elim

/-- Transport of a saved or selected STOS and its entire historical prefix
over any peer input, including the epoll wakeups of a transport reset. -/
theorem network_scrub_of_guard {h s u id event es} (old : ScrubProgress h s)
    (view : engineSocketView u = engineSocketView s)
    (transport : PauseGuard h s → PauseGuard (h ++ [⟨s,.network id event,u,es⟩]) u) :
    ScrubProgress (h ++ [⟨s,.network id event,u,es⟩]) u := by
  let net : Edge := ⟨s,.network id event,u,es⟩
  have project {α : Sort _} (f : KernelState → α) :
      f (engineSocketView u).machine = f (engineSocketView s).machine :=
    congrArg f (congrArg EngineSocketView.machine view)
  have context : scrubContext u = scrubContext s := project scrubContext
  have bytes (addr) : gateByte u addr = gateByte s addr := project (fun x => gateByte x addr)
  have reads {start stop byte} (src : filled s start stop byte) : filled u start stop byte := by
    intro addr lo hi
    exact (bytes addr).trans (src addr lo hi)
  change ScrubProgress (h ++ [net]) u
  constructor
  · intro ctx current site
    obtain ⟨start, count, byte, p⟩ := old.stos ctx (context.symm.trans current) site
    refine ⟨start, count, byte, region_peer p.region net (by intro i bad; contradiction),
      p.fixedPositive, p.forward, p.fillByte, p.lower, p.remaining, p.noWrap, reads p.observed, ?_, ?_⟩
    · intro left i bound
      rw [bytes]
      exact p.nextReadable left i bound
    · intro addr lower upper
      rw [bytes]
      exact p.readableRest addr lower upper
  · intro pre e tail split peer ctx source site start count byte progress
    rcases List.eq_nil_or_concat tail with rfl | ⟨prior,last,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
      exact reads progress.observed
    · have decomp : h ++ [net] = (pre ++ e :: prior) ++ [last] := by
        simpa only [List.concat_eq_append, List.append_assoc, List.cons_append] using split
      exact old.peer pre e prior (List.append_singleton_inj.mp decomp).1 peer ctx source site
        start count byte progress
  · intro paused
    apply reads
    apply old.terminal
    rcases paused with ⟨ctx, lookup, site⟩ | ⟨edge, member, atPause⟩
    · exact .inl ⟨ctx, context.symm.trans lookup, site⟩
    · rcases List.mem_append.mp member with past | last
      · exact .inr ⟨edge, past, atPause⟩
      · obtain rfl := List.mem_singleton.mp last
        exact .inl atPause
  · intro cut
    have oldCut : PauseGuardCut s := by
      rcases cut with ⟨ctx,f,pc⟩ | ⟨t,r,f,ph,nr⟩
      · exact .inl ⟨ctx,context.symm.trans f,pc⟩
      · exact .inr ⟨t,r,(project (fun v => v.external.task? pid1)).symm.trans f,ph,nr⟩
    exact transport (old.pauseGuard oldCut)

theorem network_images {h s u id event es} (old : ImageLayout h s)
    (view : engineSocketView u = engineSocketView s) :
    ImageLayout (h ++ [⟨s,.network id event,u,es⟩]) u := by
  have machine := congrArg EngineSocketView.machine view
  have tasks : u.external.tasks = s.external.tasks := congrArg (fun k => k.external.tasks) machine
  have spaces : u.external.spaces = s.external.spaces := congrArg (fun k => k.external.spaces) machine
  have backing : u.external.backing = s.external.backing := congrArg (fun k => k.external.backing) machine
  obtain ⟨arg,cfg,choice,space,boot,vm,extent,mapped⟩ := old.source
  refine ⟨?_,arg,cfg,choice,space,?_,?_,?_,?_⟩
  · intro t lookup
    exact old.taskSpace t (by simpa only [KernelData.task?,tasks] using lookup)
  · cases h <;> exact boot
  · simpa only [KernelData.space?,spaces] using vm
  · exact backing ▸ extent
  · simpa only [backing] using mapped

theorem network_dispatcher {s u} (old : DispatcherFrame s)
    (view : engineSocketView u = engineSocketView s) : DispatcherFrame u := by
  have project {α : Sort _} (f : KernelState → α) :
      f (engineSocketView u).machine = f (engineSocketView s).machine :=
    congrArg f (congrArg EngineSocketView.machine view)
  have ctx : scrubContext u = scrubContext s := project scrubContext
  have byte (a) : gateByte u a = gateByte s a := project (fun k => gateByte k a)
  have word (a b) : frameWord u a b = frameWord s a b := project (fun k => frameWord k a b)
  have mem (a n) : memory u pid1 a n = memory s pid1 a n := project (fun k => memory k pid1 a n)
  constructor
  · simpa only [ctx] using old.stack
  · simpa only [ctx] using old.clockSession
  · simpa only [ctx,byte] using old.low
  · intro c found pc
    have g := old.secret c (ctx.symm.trans found) pc
    exact ⟨g.pointers,g.arity,g.lengths,g.output,g.capacity,g.arena,g.forward,
      (word _ _).mpr g.pointerWord,(word _ _).mpr g.lengthWord,(word _ _).mpr g.stackArg,
      by simpa only [mem] using g.scalar⟩
  · simpa only [ctx,word] using old.readySeal
  · simpa only [ctx,word] using old.replyCall
  · simpa only [ctx,word] using old.replySeal

theorem network_privateWrites {s u} (old : PrivateWrites s.external)
    (view : engineSocketView u = engineSocketView s) : PrivateWrites u.external := by
  have machine := congrArg EngineSocketView.machine view
  have spaces : u.external.spaces = s.external.spaces := congrArg (fun k => k.external.spaces) machine
  have files : u.external.fileSystem = s.external.fileSystem := congrArg (fun k => k.external.fileSystem) machine
  exact ⟨by simpa only [KernelData.space?,spaces] using old.anonymous,
    by simpa only [KernelData.space?,spaces,files] using old.disjoint⟩

theorem network_backingPages {s u} (old : PrivateBacking s)
    (view : engineSocketView u = engineSocketView s) : PrivateBacking u := by
  have machine := congrArg EngineSocketView.machine view
  apply old.of_frame
  · exact congrArg (fun k => k.external.space? ⟨0⟩) machine
  · exact Nat.le_of_eq (congrArg (fun k => k.external.backing.nextPage) machine).symm

end Control
end ProvableZdr.Gate.Proof
