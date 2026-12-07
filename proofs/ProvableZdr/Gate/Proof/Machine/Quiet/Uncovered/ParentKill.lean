import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillSites
import ProvableZdr.Gate.Proof.Machine.Quiet.RestParent
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ProcessKept
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Walk
import ProvableZdr.Gate.Proof.ReceiveRunSilent
import ProvableZdr.Gate.Census.Prov.Wrappers

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine
open CallSetup Census.Prov Sub.Pid1FdSources

private def AtWrapper (h : List Edge) (s : KernelState) (ctx : ThreadContext) : Prop :=
  ActiveKillTarget installed h s (ctx.get .rdi) ∧ (ctx.RIP.toNat ≠ 0x400280 → ctx.get .rsi = 9)

theorem user_target {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (mi : MachineInv u) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    {arg} (old : ActiveKillTarget installed h s arg) :
    ActiveKillTarget installed (h ++ [⟨s,.run i,u,es⟩]) u arg := by
  have same := (run_pid1_exits inv src.machine sel.1 step).2.processes
  apply target_kept (monAt_peer_frame (fun _ c => by simp [Edge.call] at c)
    (by rw [(Receive.pid1_run_silent src.machine sel.1 step).1]; rfl)) mi _ old
  intro tid _ present
  simpa only [KernelData.process?, same] using present

private theorem from_user {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (mi : MachineInv u) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    {ctx : ThreadContext} (shown : Control.scrubContext u = some ctx) (pc : ctx.RIP.toNat ∈ wrapper)
    (old : s.RIP.toNat ∈ wrapper → AtWrapper h s (ThreadContext.capture s)) :
    AtWrapper (h ++ [⟨s,.run i,u,es⟩]) u ctx := by
  have after : Control.selected u := by
    rcases Census.pid1_run_row_or_syscall inv sel step with row | ⟨task, entry, found, phase, _⟩
    · exact ⟨row.current.trans sel.1, row.task ▸ sel.2⟩
    · simp [Control.scrubContext, found, phase, bind, Option.bind] at shown
  obtain rfl := Option.some.inj ((Control.activeContext after.1 after.2).symm.trans shown)
  change u.RIP.toNat ∈ wrapper at pc
  by_cases first : u.RIP.toNat = 0x400280
  · have call : s.RIP.toNat ∈ ReleasePC.killCalls := by
      apply own_from inv (Sub.Pid1FdSources.parts_of_src src) sel step (Control.activeContext after.1 after.2)
      change incomingOnly u.RIP.toNat _ = true
      exact first ▸ incoming_entry
    have length : gateCallLength s.RIP.toNat = some 5 :=
      (by decide +kernel : ∀ p ∈ ReleasePC.killCalls, gateCallLength p = some 5) _ call
    obtain ⟨row, _, loc, _⟩ := gateCallSite_of_length length
    have reg := row.register inv.endpoint.refined.machine sel loc step (BitVec.ofNat 5 7) (by decide)
    have rdi : u.regValue .rdi = s.regValue .rdi := reg
    exact ⟨show ActiveKillTarget _ _ _ (u.regValue .rdi) from
      rdi.symm ▸ user_target inv src mi sel step (inv.endpoint.refined.kill.call sel call),
      fun ne => (ne first).elim⟩
  · obtain ⟨op, member, next, before, keeps, set | untouched⟩ := setup_rows _ pc first
    all_goals
      have prev : s.RIP.toNat = op.pc := by
        apply List.mem_singleton.mp
        apply own_from inv (Sub.Pid1FdSources.parts_of_src src) sel step (Control.activeContext after.1 after.2)
        change incomingOnly u.RIP.toNat [op.pc] = true
        exact next ▸ setup_incoming member
      have reg := (Wrappers.pre400295_cert op member).1 inv.endpoint.refined.machine sel
        (by rw [← prev]; simp) step
      obtain ⟨target, signal⟩ := old (prev ▸ before)
      have rdi : u.regValue .rdi = s.regValue .rdi := by simpa [Ne.symm keeps] using reg .rdi
      refine ⟨show ActiveKillTarget _ _ _ (u.regValue .rdi) from
        rdi.symm ▸ user_target inv src mi sel step target, fun _ => ?_⟩
      change u.regValue .rsi = 9
    · simpa [set.2.1, set.2.2, RegisterSource.value] using reg .rsi
    · exact (by simpa [Ne.symm untouched.2] using reg .rsi : u.regValue .rsi = s.regValue .rsi).trans
        (signal (prev ▸ untouched.1))

private theorem at_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {ctx : ThreadContext} (visible : Control.scrubContext s = some ctx) (pc : ctx.RIP.toNat ∈ wrapper) :
    AtWrapper h s ctx := by
  have reached := inv.reached
  induction reached generalizing ctx w with
  | boot ok loaded =>
    have ip := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry
      (boot_pid1_process loaded).2 ctx visible
    rw [ip] at pc
    exact False.elim ((by decide : (0x400000 : BitVec 64).toNat ∉ wrapper) pc)
  | @snoc g t d u es reached step ih =>
    let e : Edge := ⟨t,d,u,es⟩
    obtain ⟨v, before⟩ := inv.prefix g.length e (by simp [e])
    have prior : Invariant installed g t v := by simpa [e] using before
    have facts : SourceFacts g t := QuietPid1.source_split src (tail := []) rfl
    by_cases idle : parentInstruction e = none
    · have shown := Cut.idle_visible_before prior facts.machine step idle (wrapper_not_return pc) visible
      obtain ⟨target, signal⟩ := ih prior facts shown pc
      have peer := Cut.visible_peer (e := e) shown
      have silent := Cut.idle_silent prior inv (facts.extra.prefixData facts.machine) step idle shown
      refine ⟨target_kept (monAt_peer_frame peer silent) src.machine ?_ target, signal⟩
      intro tid other present
      exact KfSigkill.processKept prior facts facts.machine step idle
        (fun c call who => (peer c call who).elim) other present
    · obtain ⟨address, observed⟩ := Option.ne_none_iff_exists'.mp idle
      obtain ⟨i, decision, sel, _⟩ := parentInstruction_source observed
      change d = .run i at decision
      subst d
      exact from_user prior facts src.machine sel step visible pc
        (fun live => ih prior facts (Control.activeContext sel.1 sel.2) live)

/-- At the kill SYSCALL the actual wrapper has kept its caller's child in RDI and set RSI to 9.
The caller's active attempt and its process row survive every interleaved edge. -/
theorem syscall {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (instruction : parentInstruction ⟨s,d,u,es⟩ ≠ none) (sel : Control.selected u)
    (pc : u.RIP.toNat = ReleasePC.killSyscall) :
    ActiveKillTarget installed (h ++ [⟨s,d,u,es⟩]) u (u.regValue .rdi) ∧ u.regValue .rsi = 9 := by
  obtain ⟨addr, observed⟩ := Option.ne_none_iff_exists'.mp instruction
  obtain ⟨i, decision, active, _⟩ := parentInstruction_source observed
  change d = .run i at decision
  subst d
  have result := from_user inv src target active step (Control.activeContext sel.1 sel.2)
    (show u.RIP.toNat ∈ wrapper from pc ▸ (by decide : ReleasePC.killSyscall ∈ wrapper))
    (fun live => at_source inv src (Control.activeContext active.1 active.2) live)
  exact ⟨result.1, result.2 (by change u.RIP.toNat ≠ _; rw [pc]; decide)⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
