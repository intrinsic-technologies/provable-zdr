import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentScrub
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailEntry

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs Pid1Entries CallSetup Census

private def allowed (n : Nat) : Bool :=
  !(ReleasePC.recordScrub ≤ n && n ≤ ReleasePC.recordBack) || scrubPCs.contains n

private def destinations (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .sys => true
  | .ord _ next => match next with
    | .fall n | .callDirect n | .callIndirect n | .branch n none => allowed n.toNat
    | .branch n (some f) => allowed n.toNat && allowed f.toNat
    | .rep f => allowed p.1.toNat && allowed f.toNat
    | .switch j => switchAll j allowed
    | .ret => true

private def continuation (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .ord (.callPush n) _ => allowed (p.1.toNat + n)
  | _ => true

set_option maxRecDepth 65536 in
private theorem no_next : All.allEntries.all destinations = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem no_call : All.allEntries.all continuation = true := by decide +kernel

private theorem no_hole {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (gate : Control.GateInstruction s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : allowed u.RIP.toNat = false) : False := by
  obtain ⟨kind,hmem,certificate⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
  have hok := List.all_eq_true.mp no_next _ hmem
  have hspec := certificate inv active rfl step
  dsimp only [destinations] at hok
  have miss {n : Nat} (ok : allowed n = true) (at_ : u.RIP.toNat = n) : False :=
    Bool.noConfusion (target.symm.trans (at_ ▸ ok))
  cases kind with
  | sys =>
    obtain ⟨task, entry, found, phase, _⟩ := hspec
    exact Sub.Pid1Stack.noCarries_of_selected selU found (Or.inl phase)
  | ord se np =>
    obtain ⟨row, hse, hnp⟩ := hspec
    cases np with
    | fall nxt => exact miss hok (congrArg BitVec.toNat hnp.1)
    | branch tgt fallOpt =>
      cases fallOpt with
      | none =>
        rcases hnp.2.2.2.2 with ht | ⟨_, hbad, _, _⟩
        · exact miss hok (congrArg BitVec.toNat ht)
        · cases hbad
      | some fl =>
        simp only [Bool.and_eq_true] at hok
        rcases hnp.2.2.2.2 with ht | ⟨f, hf, hrip, _⟩
        · exact miss hok.1 (congrArg BitVec.toNat ht)
        · cases Option.some.inj hf
          exact miss hok.2 (congrArg BitVec.toNat hrip)
    | callDirect tgt => exact miss hok (congrArg BitVec.toNat hnp.1)
    | callIndirect tgt => exact miss hok (congrArg BitVec.toNat hnp.1)
    | rep fl =>
      simp only [Bool.and_eq_true] at hok
      rcases hnp.2.2.2 with hsame | hf
      · exact miss hok.1 (congrArg BitVec.toNat hsame)
      · exact miss hok.2 (congrArg BitVec.toNat hf)
    | switch j =>
      obtain ⟨hrip, hbound⟩ := hnp
      have hlt := src.extra.stack.toSS.switch.bound active j hrip
      have one := List.all_eq_true.mp hok (j.index s).toNat (List.mem_range.mpr hlt)
      exact miss one (congrArg BitVec.toNat (hbound hlt).1)

    | ret =>
      obtain ⟨f,tail,head,top⟩ := Sub.Kept.PhaseLoops.ret_topS inv src active hnp.1
      have live : f ∈ callStack h := head ▸ List.mem_cons_self
      obtain ⟨rowOk,_⟩ := Sub.Pid1Stack.frame_callTop inv live
      obtain ⟨_,_,_,_,_,len⟩ := callStack_origin live
      obtain ⟨_,hiPC⟩ := LiveCryptoDF.reached_bounds (Sub.Pid1Stack.reached_of_call len)
      obtain ⟨np',found⟩ := Sub.Pid1Stack.frame_row inv live
      have keep := List.all_eq_true.mp no_call _ found
      have arrived := hnp.2.trans top
      exact miss keep (by rw [arrived,Sub.Pid1Stack.cont_toNat rowOk hiPC])

/-- A gate instruction that lands anywhere in the scrub byte interval lands on an instruction start. -/
theorem scrub_pc {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (gate : Control.GateInstruction s) (step : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (lo : ReleasePC.recordScrub ≤ u.RIP.toNat) (hi : u.RIP.toNat ≤ ReleasePC.recordBack) :
    u.RIP.toNat ∈ scrubPCs := by
  apply Classical.byContradiction
  intro no
  apply no_hole inv src sel gate step on
  simp [allowed,lo,hi,List.contains_eq_mem,no]

/-- Away from its first instruction, the scrub has no incoming edge from another region. -/
theorem scrub_source {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es) (on : Control.selected u)
    (target : u.RIP.toNat ∈ scrubPCs) (inner : u.RIP ≠ 0x40108a) : s.RIP.toNat ∈ scrubPCs := by
  let interior := scrubPCs.erase 0x40108a
  apply gate_sources scrubPCs interior (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) inv src sel step on
  exact (List.mem_erase_of_ne (fun eq => inner (BitVec.eq_of_toNat_eq eq))).mpr target

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
