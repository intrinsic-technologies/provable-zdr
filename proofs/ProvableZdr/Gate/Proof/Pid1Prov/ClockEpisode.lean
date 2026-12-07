import ProvableZdr.Gate.Proof.Pid1Prov.ForkPendingSpan
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Census.Prov.PassiveArrival
import ProvableZdr.Gate.Census.Prov.RootStack
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CryptoBridge CallSetup Census Census.Prov Contracts.Wire

private abbrev clockContinuation : BitVec 64 := 0x4036e0

/-- The unmatched CALL recovered at the RET whose target is the clock continuation. -/
structure ClockEpisode (h : List Edge) : Prop where
  matched : ∃ pre, ∃ f : CallFrame, ∃ body, ∃ ret : Edge, ∃ tail i j c,
    h = pre ++ f.edge :: (body ++ ret :: tail) ∧ Invariant installed pre f.edge.before c ∧
    Control.selected f.edge.before ∧ f.edge.before.RIP = 0x4036db ∧ f.edge.decision = .run j ∧
    Ordinary pid1 f.edge.before j f.edge.after ∧ FrameInterval body [] ∧
    ret.decision = .run i ∧ Control.selected ret.before ∧ Pid1Phase.RetSuccessor ret.before ∧
    ret.after.RIP = clockContinuation ∧ Control.selected ret.after ∧
    (∀ e ∈ tail, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) ∧
    ∀ e ∈ tail, SameProcessView e.before e.after


private theorem retiredAtClock {h s w i u es} (inv : Invariant installed h s w) (extra : InvariantExtra h s)
    (on : Control.selected s) (ran : Engine.step P s (.run i) = .next u es)
    (arrived : parentAt u clockContinuation) : ClockEpisode (h ++ [⟨s,.run i,u,es⟩]) ∧ Control.selected u := by
  have classify := strict_run_census_at inv on ran (extra.stack.toSS.switch.bound on)
  cases classify with
  | syscall t entry found phase _ =>
    obtain ⟨ctx,vis,_⟩ := arrived
    simp [Control.scrubContext,found,phase,bind,Option.bind] at vis
  | ordinary row cases_ =>
    have sel : Control.selected u := ⟨row.current.trans on.1,by rw [row.task]; exact on.2⟩
    have dest : u.RIP = clockContinuation := (parentAt_selected_eq sel arrived).symm
    rcases cases_ with crypto | static | ret
    · rcases live_gate_arrival crypto ran arrived (by decide) (by decide) with idle | ⟨_,_,_,_,_,exit_⟩
      · have recorded := idle.1
        simp [parentInstruction,on.1,on.2] at recorded
      · exact ((by decide +kernel : ∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ clockContinuation.toNat) _ exit_.call rfl).elim
    · rcases static with next | ⟨lo,hi,direct⟩ | repeated | indirect
      · rw [dest] at next
        have here : s.RIP = 0x4036db := BitVec.toNat_inj.mp (Option.some.inj
          (next.symm.trans (by decide +kernel : previousStart clockContinuation.toNat = some 0x4036db)))
        have jump := (F4011a0P09.step4036db inv on here ran).2.2.1
        exact ((by decide : (0x400310 : BitVec 64) ≠ clockContinuation) (jump.symm.trans dest)).elim
      · have origins := relative_source_listed lo hi (target := clockContinuation) (by decide) (by decide) (dest ▸ direct)
        have none : gateDirectSources clockContinuation.toNat = [] := by decide +kernel
        rw [none] at origins; cases origins
      · rw [dest] at repeated; exact ((by decide : clockContinuation.toNat ∉ ReleasePC.repeatString) repeated).elim
      · rw [dest] at indirect; exact ((by decide +kernel : clockContinuation.toNat ∉ indirectTargets) indirect).elim
    · obtain ⟨f,older,stack,top⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
        ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) extra.stack.toSS inv on ret.1 ret.2.1 ret.2.2
      have saved := extra.liveFrames f (stack ▸ List.mem_cons_self)
      obtain ⟨pre,body,v,j,split,_,interval,before,chosen,caller,exec,previous,_⟩ :=
        ret_origin_of_slot inv on ret.1 ret.2.1 ret.2.2 ran arrived stack saved top
      have atCall : f.edge.before.RIP = 0x4036db := BitVec.toNat_inj.mp (Option.some.inj
        (previous.symm.trans (by decide +kernel : previousStart clockContinuation.toNat = some 0x4036db)))
      exact ⟨⟨pre,f,body,⟨s,.run i,u,es⟩,[],i,j,v,by simp [split],before,caller,atCall,chosen,exec,interval,
        rfl,on,ret,dest,sel,by simp,by simp⟩,sel⟩

theorem clockEpisode_at_continuation {h s w} (inv : Invariant installed h s w)
    (past : History.EarlierAt Held h) (arrived : parentAt s 0x4036e0) :
    Solo pid1 s ∧ ClockEpisode h := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ load =>
    obtain ⟨ctx,vis,loc⟩ := arrived
    have first := Control.bootContext (boot_machine (img := Img.image) rfl load).entry (boot_pid1_process load).2 ctx vis
    exact ((by decide : (0x4036e0 : BitVec 64) ≠ 0x400000) (loc.symm.trans first)).elim
  | @snoc hist t d u es _ step ih =>
    let e : Edge := ⟨t,d,u,es⟩
    obtain ⟨v,archived⟩ := inv.prefix hist.length e (by simp [e])
    have prior : Invariant installed hist t v := by simpa using archived
    obtain ⟨⟨mi,extra⟩,_⟩ := past (pre := hist) (x := e) (tail := []) rfl
    cases seen : parentInstruction e with
    | some pc =>
      obtain ⟨i,run,on,_⟩ := parentInstruction_source seen
      change d = .run i at run
      subst d
      obtain ⟨episode,sel⟩ := retiredAtClock prior extra on step arrived
      have ip := (parentAt_selected_eq sel arrived).symm
      exact ⟨dispatcher_solo inv.endpoint sel (by rw [ip]; decide +kernel),episode⟩
    | none =>
      have source := passiveArrival (by decide +kernel) prior mi step seen arrived
      have earlier : History.EarlierAt Held hist := fun {pre a tail} split =>
        past (pre := pre) (tail := tail ++ [e]) (by simp [split,e])
      obtain ⟨solo,episode⟩ := ih prior earlier source
      obtain ⟨task,found,user⟩ := solo.user
      have sel : Control.selected t := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
      have passive : ∀ i, d ≠ .run i := by intro i eq; simp [e,parentInstruction,eq,sel.1,sel.2] at seen
      obtain ⟨view,noCall,nsm⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward
        ProvableZdr.Gate.Proof.Launch.nonrun_solo_silent) solo passive step
      obtain ⟨pre,f,body,ret,tail,i,j,c,split,before,on,ip,choice,ordinary,interval,returned,was,op,target,active,quiet,views⟩ := episode.matched
      refine ⟨view.solo solo,⟨pre,f,body,ret,tail ++ [e],i,j,c,by simp [split,e],before,on,ip,choice,ordinary,
        interval,returned,was,op,target,active,?_,?_⟩⟩
      · intro x mem
        exact (List.mem_append.mp mem).elim (quiet x) (fun last => List.mem_singleton.mp last ▸ ⟨noCall,nsm⟩)
      · intro x mem
        exact (List.mem_append.mp mem).elim (views x) (fun last => List.mem_singleton.mp last ▸ view)

end ProvableZdr.Gate.Proof.Pid1Prov
