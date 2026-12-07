import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Contracts.Cleanup.TerminalSetup
import ProvableZdr.Gate.Contracts.Cleanup.ScrubMachine
import ProvableZdr.Gate.Contracts.Cleanup.PauseGuard

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.UserProcess X86Proofs Control

private theorem terminal_start_progress {h u} (images : ImageLayout h u) (selected : Control.selected u)
    (pc : u.RIP = 0x4000a7) (rax : (Operand.reg 0 : Operand 64).read u = 0)
    (dst : rdi.read u = 0x408000) (count : rcx.read u = 0x14c728) (df : u.RFLAGS.DF = 0) :
    StosProgress h u (Machine.ThreadContext.capture u) 0x408000 0x14c728 0 := by
  let ctx := Machine.ThreadContext.capture u
  have width : stosWidth ctx.RIP.toNat = 1 := by change stosWidth u.RIP.toNat = 1; rw [pc]; rfl
  have remaining : stosRemaining ctx = (rcx.read u).toNat := by
    unfold stosRemaining
    change (if u.RIP.toNat = _ then _ else if u.RIP.toNat = _ then _ else if u.RIP.toNat = _ then _ else _) = _
    rw [pc]; rfl
  obtain ⟨t,found,_⟩ := (Option.any_eq_true _ _).mp selected.2
  have reads (a : Nat) (lo : 0x408000 ≤ a) (hi : a < 0x408000 + 0x14c728) :=
    images.gateBssReadable found lo hi
  refine ⟨.inr (.inl ⟨.terminal,pc,rfl,rfl,rfl⟩),?_,df,?_,?_,?_,by decide,?_,?_,?_⟩
  · intro _; change 0 < (rcx.read u).toNat; rw [count]; decide
  · intro i hi
    change i < stosWidth ctx.RIP.toNat at hi
    rw [width] at hi
    obtain rfl : i = 0 := by omega
    change (((Operand.reg 0 : Operand 64).read u).toNat / 256^0).toUInt8 = 0
    rw [rax]; rfl
  · change 0x408000 ≤ (rdi.read u).toNat
    rw [dst]; decide
  · change (rdi.read u).toNat + stosRemaining ctx = _
    rw [remaining,dst,count]; rfl
  · intro a lo hi
    change a < (rdi.read u).toNat at hi
    rw [dst] at hi
    exact (Nat.not_lt_of_ge lo hi).elim
  · intro _ j hj
    change j < stosWidth ctx.RIP.toNat at hj
    rw [width] at hj
    obtain rfl : j = 0 := by omega
    change (gateByte u ((rdi.read u).toNat + 0)).isSome = true
    rw [dst]; exact reads _ (by decide) (by decide)
  · intro a lo hi
    change (rdi.read u).toNat ≤ a at lo
    rw [dst] at lo
    exact reads _ lo hi

/-- The measured SUB enters the terminal REP with an empty erased prefix.
Every byte still to erase is readable in the gate BSS. The prior truncation
guard and actual setup registers discharge the terminal-entry cuts. -/
theorem terminal_count_effect {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x4000a4)
    (rax : (Operand.reg 0 : Operand 64).read s = 0) (dst : rdi.read s = 0x408000)
    (stop : rcx.read s = 0x554728) (df : s.RFLAGS.DF = 0) (guard : PauseGuard h s)
    (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  obtain ⟨u,run,ip,count,di,zero,direction,ext,fixed,ready⟩ := terminal_count_step inv active pc i
  rw [stop,dst] at count
  let e : Edge := ⟨s,.run i,u,[]⟩
  let old := inv.endpoint.refined
  have user : Control.selected u := by simpa only [Control.selected,ext] using active
  have images := Successor.image_no_store (e := e) old.machine.images ext
  have start := terminal_start_progress images user ip (zero.trans rax) (di.trans dst) count (direction.trans df)
  have log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := congrArg (fun k : KernelData => k.drivers.nsmRequests) ext
  have ok : PauseGuard (h ++ [e]) u := guard.silent (e := e) (by change u.external.fileSystem.contents.get? 7 = _; rw [ext]) log rfl rfl
  have ctx := Control.activeContext user.1 user.2
  have scrub : ScrubProgress (h ++ [e]) u := by
    apply Successor.scrub_run old.machine.scrub active.1
    · intro c got _
      cases Option.some.inj (ctx.symm.trans got)
      exact ⟨_,_,_,start⟩
    · rintro ⟨c,got,here⟩
      cases Option.some.inj (ctx.symm.trans got)
      change u.RIP.toNat ∈ _ at here
      rw [ip] at here
      exact (of_decide_eq_false (by decide) here).elim
    · simpa only [filled,gateByte,ext] using id
    · exact fun _ => ok
  have priv : PrivateWrites u.external := ext ▸ old.machine.privateWrites
  have gate : GateInstruction u := ⟨⟨_,ip ▸ terminal_location,terminal_rep_guard_framed user images priv scrub ip⟩,
    fun _ => ready.readyMidRepAt.of_inputs,fun flag => by rw [ready.repeatClear] at flag; contradiction⟩
  have machine := Successor.machine_of_layout images scrub (Successor.dispatcher_main user (by rw [ip]; decide)) priv
    (old.machine.backingPages.of_frame (by rw [ext]) (by rw [ext]; exact Nat.le_refl _))
    (fun _ => (old.machine.syscall active).of_fixedPart fixed) (fun _ => .inl gate)
  have hist := history_nonempty_of_pc inv (by rw [pc]; decide)
  obtain ⟨rx,mon⟩ := Successor.run_observations (h := h) (i := i) active.1 log
  have enter : enterSite u = none := by simp only [enterSite,user.1,user.2,ip]; rfl
  have owner : siteAt (h ++ [e]) u = siteAt h s := by simp [siteAt,enter,List.foldl_append,e]
  have refined : Refinement installed (h ++ [e]) u w := by
    refine ⟨fun _ => Successor.wire_away (e := e) (old.wire hist) user
      (by change u.RIP.toNat ∉ _; rw [ip]; decide) (by change ¬ (_ ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ _); rw [ip]; decide)
      (fun member => owner ▸ member) (by rw [mon]) rx
      (by change memory u _ _ _ = _; simp only [e,memory,ext]),?_,machine,?_,?_⟩
    · exact Successor.attempts_run_backing (i := i) inv active.1 (backing := s.external.backing) ext
    · exact Successor.kill_away user (by rw [ip]; decide) (by rw [ip]; decide)
    · exact old.lifetime.advance (e := e) rfl (fun t mem => by simpa only [e,ext] using mem)
        (fun p mem => by simpa only [e,ext] using mem) (fun _ _ _ _ => by change ChildWindow u.RIP.toNat; rw [ip]; decide)
  have cuts : MachineCuts installed (h ++ [e]) u w := by
    refine ⟨?_,?_,?_,?_,fun _ => ok,CreateOpenCut.away (by rw [ip]; decide),
      SendPendingCut.frame inv.endpoint.memory.sendPending (by rw [mon]),
      by simpa only [Control.gateByte,ext] using inv.endpoint.memory.lowPagesClear⟩
    · intro record
      have atPc := record.2.2
      rw [ip] at atPc
      contradiction
    all_goals intro _ mem; rw [ip] at mem; exact (of_decide_eq_false (by decide) mem).elim
  have overflow : OverflowCleanup installed (h ++ [e]) u := by
    intro late
    have prior : OverflowSeen h := by
      obtain ⟨x,mem,why⟩ := late
      rcases List.mem_append.mp mem with old | last
      · exact ⟨x,old,why⟩
      · obtain rfl := List.mem_singleton.mp last
        obtain ⟨_,_,call,_⟩ := why
        contradiction
    obtain ⟨phase,attempt,pipes⟩ := inv.endpoint.overflow prior
    rw [mon]
    refine ⟨phase,attempt,?_⟩
    rintro (⟨_,pos⟩ | opened)
    · rw [ip] at pos; exact (of_decide_eq_false (by decide) pos).elim
    · simpa only [NoGatePipes,descriptorFile?,ext] using pipes (.inr opened)
  refine ⟨u,run,Contracts.Wire.ordinary_effect inv hist ?_ ?_ ?_ log ?_ ?_ ?_ ?_ ?_ ?_ cuts overflow refined⟩
  · exact ⟨by rw [ext],fun _ _ _ _ => by rw [ext]⟩
  · simpa only [EngineSocketFree,descriptorFile?,ext] using inv.endpoint.sockets
  · intro id; simp only [ttyWritten,ext]; cases s.external.tty? id <;> simp
  all_goals rw [ext]

end ProvableZdr.Gate.Proof.Cleanup
