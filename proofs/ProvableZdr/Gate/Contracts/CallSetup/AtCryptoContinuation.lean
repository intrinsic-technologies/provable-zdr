import ProvableZdr.Gate.Contracts.CallSetup.CryptoFrameInterval
import ProvableZdr.Gate.Contracts.CallSetup.FramesAt
import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Contracts.CallSetup.LateFacts

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census

/-- For a non-syscall continuation, peer decisions can only preserve a previously
visible context. It suffices to prove the desired fact on selected PID-1 run edges. -/
theorem visibleHistory_of_runs_when {target : BitVec 64} (obs : List Edge → KernelState → Machine.ThreadContext → Prop)
    {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    (nonEntry : target ≠ 0x400000) (nonSys : ∀ site ∈ syscallPCs, BitVec.add site 2 ≠ target)
    (idle : ∀ {h s d u es ctx}, Control.scrubContext s = some ctx → ctx.RIP = target →
      (∀ i, d = .run i → ¬ Control.selected s) → Engine.step P s d = .next u es →
      obs h s ctx → obs (h ++ [⟨s,d,u,es⟩]) u ctx)
    (ran : ∀ {h s w i u es v}, Q (h ++ [⟨s,.run i,u,es⟩]) → FramesAt (h ++ [⟨s,.run i,u,es⟩]) →
      Invariant installed h s w →
      Control.selected s → Engine.step P s (.run i) = .next u es →
      Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v →
      ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP = target → obs (h ++ [⟨s,.run i,u,es⟩]) u ctx)
    {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) :
    ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP = target → obs h s ctx := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    intro ctx found pos
    have entry := (boot_machine (img := Img.image) rfl loaded).entry
    exact (nonEntry (pos.symm.trans (Control.bootContext entry (boot_pid1_process loaded).2 ctx found))).elim
  | @snoc hist src d u es _ step ih =>
    intro ctx seen pos
    let e : Edge := ⟨src,d,u,es⟩
    obtain ⟨v,arch⟩ := inv.prefix hist.length e (by simp [e])
    have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
    by_cases own : ∃ i, d = .run i ∧ Control.selected src
    · obtain ⟨i,rfl,act⟩ := own
      exact ran q frames prior act step inv ctx seen pos
    · have kept := (nonPid1Frame_step handlers prior (PastFacts.last (e := e) (L.past q)) step (fun i eq sel => own ⟨i,eq,sel⟩)).1
      rcases kept.visible ctx seen with same | ⟨task,entry,val,found,held,rfl⟩
      · exact idle same pos (fun i eq active => own ⟨i,eq,active⟩) step (ih (L.trunc q) frames.prefix prior ctx same pos)
      · obtain ⟨site,ret,regs,_,_⟩ := Coverage.MeasuredEntry.of_carries ((PastFacts.last (e := e) (L.past q)).pid1Ctx.2 task found) held
        change entry.returnPoint.rip = target at pos
        exact (nonSys site regs.site (ret.symm.trans pos)).elim

theorem visibleHistory_of_runs {target : BitVec 64} (obs : List Edge → KernelState → Machine.ThreadContext → Prop)
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s) (handlers : Pid1HandlerPremises)
    (nonEntry : target ≠ 0x400000) (nonSys : ∀ site ∈ syscallPCs, BitVec.add site 2 ≠ target)
    (idle : ∀ {h s d u es ctx}, Control.scrubContext s = some ctx → ctx.RIP = target →
      (∀ i, d = .run i → ¬ Control.selected s) → Engine.step P s d = .next u es →
      obs h s ctx → obs (h ++ [⟨s,d,u,es⟩]) u ctx)
    (ran : ∀ {h s w i u es v}, FramesAt (h ++ [⟨s,.run i,u,es⟩]) → Invariant installed h s w →
      Control.selected s → Engine.step P s (.run i) = .next u es →
      Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v →
      ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP = target → obs (h ++ [⟨s,.run i,u,es⟩]) u ctx)
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) :
    ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP = target → obs h s ctx := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    intro ctx found pos
    have entry := (boot_machine (img := Img.image) rfl loaded).entry
    exact (nonEntry (pos.symm.trans (Control.bootContext entry (boot_pid1_process loaded).2 ctx found))).elim
  | @snoc hist src d u es _ step ih =>
    intro ctx seen pos
    let e : Edge := ⟨src,d,u,es⟩
    obtain ⟨v,arch⟩ := inv.prefix hist.length e (by simp [e])
    have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
    by_cases own : ∃ i, d = .run i ∧ Control.selected src
    · obtain ⟨i,rfl,act⟩ := own
      exact ran frames prior act step inv ctx seen pos
    · have kept := (nonPid1Frame_step handlers prior (rmi prior) step (fun i eq sel => own ⟨i,eq,sel⟩)).1
      rcases kept.visible ctx seen with same | ⟨task,entry,val,found,held,rfl⟩
      · exact idle same pos (fun i eq active => own ⟨i,eq,active⟩) step (ih frames.prefix prior ctx same pos)
      · obtain ⟨site,ret,regs,_,_⟩ := Coverage.MeasuredEntry.of_carries ((rmi prior).pid1Ctx.2 task found) held
        change entry.returnPoint.rip = target at pos
        exact (nonSys site regs.site (ret.symm.trans pos)).elim

theorem visibleAt_of_runs {target : BitVec 64} (obs : Machine.ThreadContext → Prop)
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s) (handlers : Pid1HandlerPremises)
    (nonEntry : target ≠ 0x400000) (nonSys : ∀ site ∈ syscallPCs, BitVec.add site 2 ≠ target)
    (ran : ∀ {h s w i u es v}, FramesAt (h ++ [⟨s,.run i,u,es⟩]) → Invariant installed h s w →
      Control.selected s → Engine.step P s (.run i) = .next u es →
      Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v →
      ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP = target → obs ctx)
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) :
    ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP = target → obs ctx :=
  visibleHistory_of_runs (fun _ _ ctx => obs ctx) rmi handlers nonEntry nonSys
    (fun _ _ _ _ old => old) ran frames inv

/-- At a PC reached only by an external crypto return, every visible caller context
comes from the first hardware return or from a peer decision preserving that context. -/
theorem historyAtCryptoContinuation {target pc dst : BitVec 64} (obs : List Edge → KernelState → Machine.ThreadContext → Prop)
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s) (sb : SwitchBounds)
    (handlers : Pid1HandlerPremises)
    (noRow : ∀ row ∈ All.allEntries, target ∉ rowTargets row.1 row.2)
    (nonEntry : target ≠ 0x400000)
    (nonSys : ∀ site ∈ syscallPCs, BitVec.add site 2 ≠ target)
    (loc : previousStart target.toNat = some pc.toNat) (len : gateCallLength pc.toNat = some 5)
    (dest : relativeBranchAt pc.toNat = some dst) (outside : ReleasePC.reached dst.toNat = false)
    (noChild : ¬ ChildWindow pc.toNat)
    (idle : ∀ {h s d u es ctx}, Control.scrubContext s = some ctx → ctx.RIP = target →
      (∀ i, d = .run i → ¬ Control.selected s) → Engine.step P s d = .next u es →
      obs h s ctx → obs (h ++ [⟨s,d,u,es⟩]) u ctx)
    (returned : ∀ {h s i u es w}, Control.LiveCrypto h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w →
      u.RIP = target → obs (h ++ [⟨s,.run i,u,es⟩]) u (Machine.ThreadContext.capture u))
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) :
    ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP = target → obs h s ctx := by
  apply visibleHistory_of_runs obs rmi handlers nonEntry nonSys idle _ frames inv
  intro hist src w i u es v frames prior act step inv ctx seen pos
  have arrived : parentAt u target := ⟨ctx,seen,pos⟩
  rcases prior.endpoint.refined.machine.control act with gate | live
  · rcases gateSource_or_return sb (src := 0) prior gate act step arrived
        (fun row mem hit => (noRow row mem hit).elim) with zero | ⟨ret,_⟩
    · have yes := gate_reached_of_gateInstruction gate
      rw [zero] at yes
      exact Bool.noConfusion ((by decide +kernel : ReleasePC.reached (0 : BitVec 64).toNat = false).symm.trans yes)
    · obtain ⟨f,older,head,top,saved⟩ := frames (pre := hist) (e := ⟨src,.run i,u,es⟩)
          (tail := []) rfl act ret
      exact (gateRet_not_cryptoContinuation prior act ret step arrived head top saved loc len dest outside noChild).elim
  · have sel := (LiveCryptoDF.liveCrypto_step_stack prior live act step).2.2.1
    obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext sel.1 sel.2))
    exact returned live act step inv pos

theorem atCryptoContinuation {target pc dst : BitVec 64} (obs : Machine.ThreadContext → Prop)
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s) (sb : SwitchBounds)
    (handlers : Pid1HandlerPremises)
    (noRow : ∀ row ∈ All.allEntries, target ∉ rowTargets row.1 row.2)
    (nonEntry : target ≠ 0x400000)
    (nonSys : ∀ site ∈ syscallPCs, BitVec.add site 2 ≠ target)
    (loc : previousStart target.toNat = some pc.toNat) (len : gateCallLength pc.toNat = some 5)
    (dest : relativeBranchAt pc.toNat = some dst) (outside : ReleasePC.reached dst.toNat = false)
    (noChild : ¬ ChildWindow pc.toNat)
    (returned : ∀ {h s i u es w}, Control.LiveCrypto h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w →
      u.RIP = target → obs (Machine.ThreadContext.capture u))
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) :
    ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP = target → obs ctx :=
  historyAtCryptoContinuation (fun _ _ ctx => obs ctx) rmi sb handlers noRow nonEntry nonSys loc len dest outside noChild
    (fun _ _ _ _ old => old) returned frames inv

theorem historyAtCryptoContinuation_when {target pc dst : BitVec 64} (obs : List Edge → KernelState → Machine.ThreadContext → Prop)
    {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    (noRow : ∀ row ∈ All.allEntries, target ∉ rowTargets row.1 row.2)
    (nonEntry : target ≠ 0x400000)
    (nonSys : ∀ site ∈ syscallPCs, BitVec.add site 2 ≠ target)
    (loc : previousStart target.toNat = some pc.toNat) (len : gateCallLength pc.toNat = some 5)
    (dest : relativeBranchAt pc.toNat = some dst) (outside : ReleasePC.reached dst.toNat = false)
    (noChild : ¬ ChildWindow pc.toNat)
    (idle : ∀ {h s d u es ctx}, Control.scrubContext s = some ctx → ctx.RIP = target →
      (∀ i, d = .run i → ¬ Control.selected s) → Engine.step P s d = .next u es →
      obs h s ctx → obs (h ++ [⟨s,d,u,es⟩]) u ctx)
    (returned : ∀ {h s i u es w}, Q (h ++ [⟨s,.run i,u,es⟩]) → Control.LiveCrypto h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w →
      u.RIP = target → obs (h ++ [⟨s,.run i,u,es⟩]) u (Machine.ThreadContext.capture u))
    {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) :
    ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP = target → obs h s ctx := by
  apply visibleHistory_of_runs_when obs L handlers nonEntry nonSys idle _ q frames inv
  intro hist src w i u es v qs frames prior act step inv ctx seen pos
  have arrived : parentAt u target := ⟨ctx,seen,pos⟩
  rcases prior.endpoint.refined.machine.control act with gate | live
  · rcases gateSource_or_return_at (src := 0) (L.bound (L.trunc qs) prior act) prior gate act step arrived
        (fun row mem hit => (noRow row mem hit).elim) with zero | ⟨ret,_⟩
    · have yes := gate_reached_of_gateInstruction gate
      rw [zero] at yes
      exact Bool.noConfusion ((by decide +kernel : ReleasePC.reached (0 : BitVec 64).toNat = false).symm.trans yes)
    · obtain ⟨f,older,head,top,saved⟩ := frames (pre := hist) (e := ⟨src,.run i,u,es⟩)
          (tail := []) rfl act ret
      exact (gateRet_not_cryptoContinuation prior act ret step arrived head top saved loc len dest outside noChild).elim
  · have sel := (LiveCryptoDF.liveCrypto_step_stack prior live act step).2.2.1
    obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext sel.1 sel.2))
    exact returned qs live act step inv pos

theorem atCryptoContinuation_when {target pc dst : BitVec 64} (obs : Machine.ThreadContext → Prop)
    {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    (noRow : ∀ row ∈ All.allEntries, target ∉ rowTargets row.1 row.2)
    (nonEntry : target ≠ 0x400000)
    (nonSys : ∀ site ∈ syscallPCs, BitVec.add site 2 ≠ target)
    (loc : previousStart target.toNat = some pc.toNat) (len : gateCallLength pc.toNat = some 5)
    (dest : relativeBranchAt pc.toNat = some dst) (outside : ReleasePC.reached dst.toNat = false)
    (noChild : ¬ ChildWindow pc.toNat)
    (returned : ∀ {h s i u es w}, Q (h ++ [⟨s,.run i,u,es⟩]) → Control.LiveCrypto h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w →
      u.RIP = target → obs (Machine.ThreadContext.capture u))
    {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) :
    ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP = target → obs ctx :=
  historyAtCryptoContinuation_when (fun _ _ ctx => obs ctx) L handlers noRow nonEntry nonSys loc len dest outside
    noChild (fun _ _ _ _ old => old) returned q frames inv

end ProvableZdr.Gate.Proof.CallSetup
