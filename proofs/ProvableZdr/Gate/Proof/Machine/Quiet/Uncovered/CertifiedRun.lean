import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ReturnRows
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.RunLayout
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.RunProcessor
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.RunScrub
import ProvableZdr.Gate.Proof.Machine.Quiet.RestReturnPages
import ProvableZdr.Gate.Census.LiveCryptoDF

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate LinuxUser LinuxUserProofs

private def phaseBand (n : Nat) : Prop :=
  (0x4011b1 ≤ n ∧ n ≤ 0x4057e4) ∨ (0x4057f6 ≤ n ∧ n < 0x405e1f)

private def clockBand (n : Nat) : Prop :=
  (0x4036d3 ≤ n ∧ n ≤ 0x403761) ∨ n = 0x40398d

private instance (n : Nat) : Decidable (phaseBand n) := by unfold phaseBand; infer_instance
private instance (n : Nat) : Decidable (clockBand n) := by unfold clockBand; infer_instance

private def outsideCuts (n : Nat) : Prop :=
  n ∉ ReleasePC.stos ∧ n ∉ ReleasePC.pauseLoop ∧ ¬clockBand n ∧
    n ∉ [0x401547,0x401319,0x403af3,0x40659f]

private instance (n : Nat) : Decidable (outsideCuts n) := by unfold outsideCuts; infer_instance

private theorem calls_checked : ∀ a ∈ ReleasePC.cryptoCalls,
    outsideCuts a.2.2 ∧ a.2.2 < 2^64 ∧
    (a.1 = 0x40659f ∧ a.2.2 = 0x4065a4 ∧ ¬phaseBand a.2.2 ∨
      phaseBand a.1 ∧ a.2.2 ≠ 0x4065a4) := by decide +kernel

private theorem cuts_outside_text {pc : Nat} (outside : pc < 0x400000 ∨ 0x407000 ≤ pc) :
    outsideCuts pc ∧ ¬phaseBand pc := by
  simp only [outsideCuts,phaseBand,clockBand,ReleasePC.stos,ReleasePC.pauseLoop,
    List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem dispatcher_at {h s w i u es} (inv : Invariant installed h s w)
    (cut : CutArrival h s (.run i) u es w) (active : Control.selected u) (off : outsideCuts u.RIP.toNat)
    (sp : phaseBand u.RIP.toNat → (u.regValue .rsp).toNat = Control.phaseSP) : Control.DispatcherFrame u := by
  have ctx := Control.activeContext active.1 active.2
  constructor
  · intro c found
    cases Option.some.inj (ctx.symm.trans found)
    exact sp
  · intro c found band
    cases Option.some.inj (ctx.symm.trans found)
    apply False.elim (off.2.2.1 ?_)
    rcases band with range | eq
    · exact .inl range
    · exact .inr (congrArg BitVec.toNat eq)
  · exact fun _ _ _ _ _ a lo hi => (cut inv.endpoint.memory).lowPagesClear a lo hi
  all_goals intro c found eq
  all_goals cases Option.some.inj (ctx.symm.trans found)
  all_goals exact (off.2.2.2 (by change u.RIP = _ at eq; rw [eq]; decide)).elim

/-- Outside the gate text all dispatcher and wipe address tests are false.
The successor control is the certified invocation at that instruction. -/
theorem outside_run_machine {h s w i u} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (active : Control.selected s) (after : Control.selected u)
    (step : Engine.step P s (.run i) = .next u []) (cut : CutArrival h s (.run i) u [] w)
    (outside : u.RIP.toNat < 0x400000 ∨ 0x407000 ≤ u.RIP.toNat)
    (live : Control.LiveCrypto (h ++ [⟨s,.run i,u,[]⟩]) u) :
    Control.MachineControl (h ++ [⟨s,.run i,u,[]⟩]) u := by
  obtain ⟨off,away⟩ := cuts_outside_text outside
  obtain ⟨layout,anon⟩ := parent_run_layout inv src target active.1 step
  obtain ⟨pages,disjoint⟩ := return_pages inv src target step
  exact Successor.machine_of_layout layout (scrub_away inv src active after step off.1 off.2.1)
    (dispatcher_at inv cut after off (fun band => (away band).elim))
    ⟨anon,fun sp row a m pb mapped _ back => disjoint sp row a m pb mapped back⟩ pages
    (fun _ => (processor_after inv src step).2) (fun _ => .inr live)

/-- The successor of an instruction inside a certified call either continues the same
RAM path or returns to the measured continuation with its original caller stack pointer. -/
theorem certified_run_machine {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (active : Control.selected s) (live : Control.LiveCrypto h s)
    (step : Engine.step P s (.run i) = .next u es) (cut : CutArrival h s (.run i) u es w) :
    Control.MachineControl (h ++ [⟨s,.run i,u,es⟩]) u := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  have run := Census.LiveCryptoDF.liveCrypto_step_core inv live active step
  obtain ⟨_,rfl,tables,_,_,_⟩ := run
  have after : Control.selected u := by
    unfold Control.selected
    rw [show u.external = _ from tables]
    exact active
  obtain ⟨layout,anon⟩ := parent_run_layout inv src target active.1 step
  obtain ⟨pages,disjoint⟩ := return_pages inv src target step
  have priv : Control.PrivateWrites u.external := ⟨anon,fun sp row a m pb mapped _ back => disjoint sp row a m pb mapped back⟩
  have finish (off : outsideCuts u.RIP.toNat) (stack : phaseBand u.RIP.toNat → (u.regValue .rsp).toNat = Control.phaseSP)
      (control : Control.GateInstruction u ∨ Control.LiveCrypto (h ++ [⟨s,.run i,u,[]⟩]) u) :
      Control.MachineControl (h ++ [⟨s,.run i,u,[]⟩]) u :=
    Successor.machine_of_layout layout (scrub_away inv src active after step off.1 off.2.1)
      (dispatcher_at inv cut after off stack) priv pages (fun _ => (processor_after inv src step).2) (fun _ => control)
  obtain ⟨pre,call,suffix,im,ret,hist,issued,c,edges,clear,r,n,path,atRam⟩ := live
  have form := c.cert.covered atRam active.1
  cases path with
  | next ramStep tail =>
    obtain ⟨_,ord,next⟩ := c.cert.advance atRam active.1 form ramStep i
    obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans ord.step)
    obtain ⟨bytes,row,_⟩ := c.formBytes (c.cert.covered next after.1)
    have outside := Census.LiveCryptoDF.crypto_site_outside_gate im row
    rw [(c.active next after.1).1.rip] at outside
    apply outside_run_machine inv src target active after step cut outside
    refine ⟨pre,call,suffix ++ [⟨s,.run i,u,[]⟩],
      im,ret,by simp [hist,List.append_assoc],issued,c,acceptedEdges_snoc edges step,?_,_,_,tail,next⟩
    intro e mem selected
    rcases List.mem_append.mp mem with old | last
    · exact clear _ old selected
    · obtain rfl := List.mem_singleton.mp last
      exact c.inside next selected
  | last ramStep =>
    obtain ⟨_,ord,done⟩ := c.cert.finish atRam active.1 form ramStep i
    obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans ord.step)
    have ip : u.RIP.toNat = ret := (congrArg BitVec.toNat done.pc).trans c.returnPC
    have same : u.regValue .rsp = call.before.regValue .rsp := done.sp.trans c.returnSP
    obtain ⟨prior,saved⟩ := inv.prefix pre.length call (by simp [hist])
    have archive : Invariant installed pre call.before prior := by simpa only [hist,List.take_left] using saved
    have user := CallSetup.active issued
    have ctx := Control.activeContext user.1 user.2
    obtain ⟨off,small,source⟩ := calls_checked _ issued.call
    have pc : u.RIP = BitVec.ofNat 64 ret := BitVec.toNat_inj.mp (by simpa [Nat.mod_eq_of_lt small] using ip)
    have stack : u.regValue .rsp = Returns.callerSP (BitVec.ofNat 64 ret) ∧
        (phaseBand ret → (u.regValue .rsp).toNat = Control.phaseSP) := by
      rw [same]
      rcases source with ⟨here,rfl,away⟩ | ⟨band,ne⟩
      · have sp := archive.endpoint.refined.machine.dispatcher.replySeal _ ctx (BitVec.eq_of_toNat_eq here)
        exact ⟨BitVec.eq_of_toNat_eq sp.1,fun h => (away h).elim⟩
      · have sp := archive.endpoint.refined.machine.dispatcher.stack _ ctx band
        have different : BitVec.ofNat 64 ret ≠ 0x4065a4 := fun eq => ne (by simpa [Nat.mod_eq_of_lt small] using congrArg BitVec.toNat eq)
        exact ⟨by rw [Returns.callerSP,ite_eq_right different]; exact BitVec.eq_of_toNat_eq sp,fun _ => sp⟩
    exact finish (ip ▸ off) (ip ▸ stack.2) (.inl (Returns.return_row issued.call layout priv after pc stack.1 done.ready))

end ProvableZdr.Gate.Proof.QuietRest.Uncovered
