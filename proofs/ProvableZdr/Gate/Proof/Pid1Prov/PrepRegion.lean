import ProvableZdr.Gate.Proof.Pid1Prov.PrepStageMemory
import ProvableZdr.Gate.Census.Prov.PassiveArrival
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser CryptoBridge CallSetup Census Census.Prov Launch

/-- Between the request's pointer spill and its final clock arguments, PID 1
is in the release preparation body or has a live frame for one of its callees. -/
def AfterPrepSpill (h : List Edge) (s : KernelState) : Prop :=
  (∃ f ∈ callStack h, f.continuation.toNat ∈ Launch.prepContPCs) ∨
    ∃ pc, parentAt s pc ∧ pc.toNat ∈ prepPCs ∧ pc ≠ 0x402bdf

private theorem noFramePC {h s} (inside : AfterPrepSpill h s) (none : NoPrepFrames h) :
    ∃ pc, parentAt s pc ∧ pc.toNat ∈ prepPCs ∧ pc ≠ 0x402bdf :=
  inside.resolve_left (fun ⟨f,mem,prep⟩ => none f mem prep)

/-- The archived preparation invariant supplies the actual instruction or kernel
stage at every point in this region, including hidden pending calls. -/
theorem stage_afterPrepSpill {h s} (prep : PrepInv h s) (inside : AfterPrepSpill h s) : PrepStage h s := by
  cases prep with
  | inPrep stage => exact stage
  | outside _ nf absent | withChild _ _ nf absent =>
    obtain ⟨pc,⟨ctx,found,ip⟩,member,_⟩ := noFramePC inside nf
    exact (absent ctx found (ip ▸ (by decide +kernel : ∀ n ∈ prepPCs, n ∈ _) _ member)).elim
  | inRbxPre _ solo nf facts =>
    obtain ⟨pc,found,member,_⟩ := noFramePC inside nf
    have eq := parentAt_selected_eq (selected_of_solo_prep solo) found
    exact ((by decide +kernel : ∀ n ∈ rbxPrePCs, n ∉ prepPCs) s.RIP.toNat facts.1 (eq ▸ member)).elim
  | inRbxBody nf body =>
    obtain ⟨pc,found,member,_⟩ := noFramePC inside nf
    have eq := parentAt_selected_eq (selected_of_solo_prep body.solo) found
    exact ((by decide +kernel : ∀ n ∈ rbxBodyPCs, n ∉ prepPCs) _ body.inPCs (eq ▸ member)).elim
  | atClockEntry solo nf ip _ =>
    obtain ⟨pc,found,member,_⟩ := noFramePC inside nf
    have eq := (parentAt_selected_eq (selected_of_solo_prep solo) found).trans ip
    exact ((by decide +kernel : (0x4036db : Nat) ∉ prepPCs) (by rw [eq] at member; exact member)).elim

private def extJumps : List Nat := [0x40000f,0x4012a8,0x402bda,0x4032c2,0x4036a3]

set_option maxRecDepth 16384 in
private theorem incoming (n : Nat) (member : n ∈ prepPCs) (later : n ≠ 0x402bdf) :
    0x400000 < n ∧ n < 0x407000 ∧ n ∉ ReleasePC.repeatString ∧ n ∉ indirectTargets ∧
    (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ n) ∧ (∀ p ∈ syscallPCs.map BitVec.toNat, p+2 ≠ n) ∧
    (∀ p ∈ gateDirectSources n, p ∈ prepPCs) ∧
    (∀ p ∈ (previousStart n).toList, p ∈ prepPCs ∨ p ∈ extJumps) ∧
    (savedContinuation n = true → n ∈ Launch.prepContPCs) := by
  let rows := prepPCs.filter (· != 0x402bdf)
  have mem : n ∈ rows := List.mem_filter.mpr ⟨member,by simpa using later⟩
  have control : ∀ n ∈ rows, 0x400000 < n ∧ n < 0x407000 ∧ n ∉ ReleasePC.repeatString ∧ n ∉ indirectTargets := by decide +kernel
  have hidden : ∀ n ∈ rows, (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ n) ∧ (∀ p ∈ syscallPCs.map BitVec.toNat, p+2 ≠ n) := by decide +kernel
  have sources : ∀ n ∈ rows, (∀ p ∈ gateDirectSources n, p ∈ prepPCs) ∧
      (∀ p ∈ (previousStart n).toList, p ∈ prepPCs ∨ p ∈ extJumps) := by decide +kernel
  have saved : ∀ n ∈ rows, savedContinuation n = true → n ∈ Launch.prepContPCs := by decide +kernel
  obtain ⟨lo,hi,rep,ind⟩ := control _ mem
  exact ⟨lo,hi,rep,ind,(hidden _ mem).1,(hidden _ mem).2,(sources _ mem).1,(sources _ mem).2,saved _ mem⟩

/-- Inverting one actual edge inside preparation either stays inside, or finds
the selected 0x402bdf instruction which wrote this request's CONFIG pointer. -/
theorem beforePrepSpillRegion {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (inside : AfterPrepSpill (h ++ [⟨s,d,u,es⟩]) u) :
    AfterPrepSpill h s ∨ (∃ i, d = .run i ∧ Control.selected s ∧ s.RIP = 0x402bdf) := by
  let e : Edge := ⟨s,d,u,es⟩
  have fromUser (on : Control.selected s) (site : s.RIP.toNat ∈ prepPCs) (run : ∃ i, d = .run i) :
      AfterPrepSpill h s ∨ (∃ i, d = .run i ∧ Control.selected s ∧ s.RIP = 0x402bdf) := by
    by_cases first : s.RIP = 0x402bdf
    · obtain ⟨i,eq⟩ := run; exact .inr ⟨i,eq,on,first⟩
    · exact .inl (.inr ⟨_,⟨_,Control.activeContext on.1 on.2,rfl⟩,site,first⟩)
  rcases inside with frame | ⟨pc,dst,listed,later⟩
  · by_cases old : ∃ f ∈ callStack h, f.continuation.toNat ∈ Launch.prepContPCs
    · exact .inl (.inl old)
    have nf : NoPrepFrames h := fun f mem code => old ⟨f,mem,code⟩
    by_cases caller : Control.selected s ∧ s.RIP.toNat ∈ Launch.prepCallPCs
    · obtain ⟨site,after_⟩ := (by decide +kernel : ∀ n ∈ Launch.prepCallPCs, n ∈ prepPCs ∧ n ≠ 0x402bdf) _ caller.2
      exact .inl (.inr ⟨_,⟨_,Control.activeContext caller.1.1 caller.1.2,rfl⟩,site,fun eq => after_ (congrArg BitVec.toNat eq)⟩)
    · obtain ⟨f,mem,code⟩ := frame
      exact ((privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry ProvableZdr.Gate.Proof.Launch.noPrepFrames_of_not_prepCall)
        (e := e) nf (fun sel site => caller ⟨sel,site⟩) f mem code).elim
  · obtain ⟨lo,hi,rep,ind,crypto,noSys,direct,fall,returns⟩ := incoming _ listed (fun eq => later (BitVec.toNat_inj.mp eq))
    cases recorded : parentInstruction e with
    | none => exact .inl (.inr ⟨pc,passiveArrival noSys inv src.machine step recorded dst,listed,later⟩)
    | some pos =>
      obtain ⟨i,choice,on,_⟩ := parentInstruction_source recorded
      change Control.selected s at on
      change d = .run i at choice
      subst d
      cases strict_run_census_at inv on step (src.extra.stack.toSS.switch.bound on) with
      | syscall t entry found phase _ =>
        obtain ⟨ctx,vis,_⟩ := dst
        simp [Control.scrubContext,found,phase,bind,Option.bind] at vis
      | ordinary row cases_ =>
        have onU : Control.selected u := ⟨row.current.trans on.1,row.task ▸ on.2⟩
        have ip := (parentAt_selected_eq onU dst).symm
        rcases cases_ with live | static | ret
        · rcases live_gate_arrival live step dst (Nat.le_of_lt lo) hi with silent | ⟨_,_,_,_,_,call⟩
          · have impossible := silent.1; simp [parentInstruction,on.1,on.2] at impossible
          · exact (crypto _ call.call rfl).elim
        · rcases static with adj | ⟨low,high,br⟩ | repeated | indirect
          · rw [ip] at adj
            rcases fall s.RIP.toNat (by rw [adj]; exact List.mem_cons_self) with site | skip
            · exact fromUser on site ⟨i,rfl⟩
            · have excluded := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry ProvableZdr.Gate.Proof.Launch.ext_jmp_not_tracked)
                inv.endpoint.refined.machine on skip step
              exact (excluded (ip ▸ (by decide +kernel : ∀ n ∈ prepPCs, n ∈ allTrackedPCs) _ listed)).elim
          · exact fromUser on (direct _ (relative_source_listed low high (Nat.le_of_lt lo) hi (ip ▸ br))) ⟨i,rfl⟩
          · exact (rep (ip ▸ repeated)).elim
          · exact (ind (ip ▸ indirect)).elim
        · obtain ⟨f,older,stack,top⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
            ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) src.extra.stack.toSS inv on ret.1 ret.2.1 ret.2.2
          have mem : f ∈ callStack h := stack ▸ List.mem_cons_self
          have word := (gate_ret_step inv.endpoint.refined.machine on ret.1 ret.2.1 ret.2.2 step).1
          have cont := (src.extra.liveFrames f mem).stackTop_eq on top
          have eq : f.continuation = pc := cont.symm.trans (word.symm.trans ip)
          exact .inl (.inl ⟨f,mem,eq ▸ returns (eq ▸ live_frame_continuation mem)⟩)

end ProvableZdr.Gate.Proof.Pid1Prov
