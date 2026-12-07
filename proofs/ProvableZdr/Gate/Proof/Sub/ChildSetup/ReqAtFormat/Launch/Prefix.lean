import ProvableZdr.Gate.Proof.ReceivePhaseFrame
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.RecordHead
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepMach
import ProvableZdr.Gate.Proof.WriteCensus.All
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Entry

/-! # The record along the argument prelude of the GCM open

Source-local copy of `Request.prefixPath`, `Request.prefixBytes` and
`Request.prefixField` (`RequestPrefixPath.lean`, `RequestPrefixHistory.lean`, above the history
induction). The prelude is the straight path from `gate_phase`'s REQ/END handler `0x4011c7` to the
call at `0x401256`.

`prefixRecord` recovers, at every position of the prelude, one record with its bytes in memory and
the session's account of it (`Mat`), and a field `F` computed step by step from the record's kind
and length. It is an induction over the history of the state. Where the original excludes an
exceptional arrival with the global `NoExceptionalIncoming.of_rows`, this copy uses the archived
transfers of the source facts (`PriorTransfers.noExceptional`), and it takes the machine
invariant of an earlier state from the source facts of the prefix (`Sub.Kept.src_prefix`). -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census CryptoBridge Sub.Kept Sub.SealSite
open Pid1Entries.Request (chain inputBytes)

set_option maxRecDepth 100000

/-- The shared argument prelude, ending just before the AES call. -/
def prefixPath : InstructionPath :=
  ⟨fun j => (Receive.recordPhasePCs ++ [0x401256]).getD j 0, 29⟩

theorem prefixProtected : ProtectedInterior prefixPath := by
  unfold ProtectedInterior; decide +kernel

theorem prefixSingle : ∀ j : Fin prefixPath.steps,
    (prefixPath.pc (j.val+1)).toNat ∉ ReleasePC.repeatString := by decide +kernel

theorem prefixSites : ∀ j : Fin prefixPath.steps,
    prefixPath.pc j.val ∈ Receive.recordPhasePCs ∧
    gateKeepsFrames (prefixPath.pc j.val).toNat = true ∧
    ¬ ChildWindow (prefixPath.pc j.val).toNat ∧ prefixPath.pc (j.val+1) ≠ 0x400000 := by
  decide +kernel

/-- The record's keys, body and counter, as a row's kept bytes. -/
def inputRegion : Row where
  anchors := []
  live := []
  bytes := inputBytes

private theorem stores : WriteCensus.All.allEntries.all (fun row =>
    !Receive.recordPhasePCs.contains row.1 || writeOK inputRegion row.1.toNat row.2) = true := by
  decide +kernel

/-- An instruction of the prelude writes none of the record's bytes. -/
theorem prefixBytes {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pos : s.RIP ∈ Receive.recordPhasePCs)
    (st : Engine.step P s (.run i) = .next u es) :
    ∀ a, 0x451060 ≤ a → a < 0x5510d8 → Control.gateByte u a = Control.gateByte s a := by
  have marked : Receive.recordPhasePCs.all (fun p => ReleasePC.reached p.toNat) = true := by
    decide +kernel
  have keep := own_bytes_of_ok (r := inputRegion) inv (parts_of_src src) (past_of_src src) sel
    (List.all_eq_true.mp marked _ pos) (fun wk mem => by
      have ok := List.all_eq_true.mp stores (s.RIP, wk) mem
      simpa [pos] using ok) st
  exact fun a lo hi => keep a ⟨_, List.mem_singleton_self _, lo, hi⟩

/-- One instruction of the prelude carries the field `F`. -/
def PrefixStep (F : Nat → Input → KernelState → Prop) (j : Nat) : Prop :=
  ∀ {a h s w i u es v}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = prefixPath.pc j → Material a s → F j a s → Engine.step P s (.run i) = .next u es →
    Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v → Control.selected u →
    F (j+1) a u

/-- Copy of `Pid1Entries.Request.prefixField` for `Mat`, from the source facts: every step of the
prelude, PID 1's own or not, completes no PID-1 call, so the session's account of the record is
kept with its bytes. -/
theorem prefixRecord (F : Nat → Input → KernelState → Prop)
    (initial : ∀ {a s}, s.regValue .rdx = BitVec.ofNat 64 (Input.kind a).toNat →
      s.regValue .rcx = BitVec.ofNat 64 a.body.size → F 0 a s)
    (quiet : ∀ {j a s u}, SameProcessView s u → F j a s → F j a u)
    (advance : ∀ j : Fin prefixPath.steps, PrefixStep F j)
    {h s w k} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (ip : s.RIP = prefixPath.pc k) (bound : k ≤ prefixPath.steps) (ch : chain <+: callSites h) :
    ∃ a, Mat a h s ∧ F k a s := by
  have key {h s w k} (inv : Invariant installed h s w) (src : SourceFacts h s)
      (pos : parentAt s (prefixPath.pc k)) (positive : 0 < k) (bound : k ≤ prefixPath.steps) :
      Solo pid1 s ∧ (chain <+: callSites h → ∃ a, Mat a h s ∧ F k a s) := by
    have history := inv.reached
    induction history generalizing k w with
    | boot _ loaded =>
      obtain ⟨ctx, found, rip⟩ := pos
      have init := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry
        (boot_pid1_process loaded).2 ctx found
      cases k with
      | zero => omega
      | succ j => exact ((prefixSites ⟨j, by omega⟩).2.2.2 (rip.symm.trans init)).elim
    | @snoc pre s0 d dst es _ st ih =>
      cases k with
      | zero => omega
      | succ j =>
        let e : Edge := ⟨s0, d, dst, es⟩
        obtain ⟨v, prior'⟩ := inv.prefix pre.length e (by simp [e])
        have prior : Invariant installed pre s0 v := by simpa only [List.take_left] using prior'
        have srcPre : SourceFacts pre s0 := src_prefix src (pre := pre) (e := e) (tail := []) rfl
        let idx : Fin prefixPath.steps := ⟨j, by omega⟩
        have arrived : prefixPath.arrival e j := by
          apply Classical.byContradiction
          intro bad
          exact PriorTransfers.noExceptional src.extra.transfers inv prefixProtected prefixSingle
            ⟨pre, e, [], v, rfl, prior, idx, pos, bad⟩
        rcases arrived with ⟨idle,before⟩ | ⟨own,_⟩
        · obtain ⟨solo, old⟩ := ih prior srcPre before positive bound
          obtain ⟨t, found, user⟩ := solo.user
          have active : Control.selected s0 :=
            ⟨solo.current, by simp [found,user,Task.Phase.isUser]⟩
          have nonrun : ∀ i, d ≠ .run i := fun i eq => by
            simp [e,parentInstruction,eq,active.1,active.2] at idle
          obtain ⟨qv, noCall, keep⟩ := Launch.nonrun_solo_silent_prep srcPre.machine solo nonrun st
          refine ⟨qv.view.solo solo, fun chainU => ?_⟩
          have same : callSites (pre ++ [e]) = callSites pre := by
            simp [callSites,callStack_snoc, e,keep,adjustStack]
          obtain ⟨a, mat, f⟩ := old (same ▸ chainU)
          refine ⟨a, mat.keep [e] (fun y mem c call _ => ?_) (fun x _ _ => ?_), quiet qv.view f⟩
          · obtain rfl := List.mem_singleton.mp mem
            exact nomatch noCall.symm.trans call
          · simp only [Control.gateByte, KernelData.task?, KernelData.space?, qv.view.tasks,
              qv.view.spaces, qv.view.backing]
        · obtain ⟨⟨i,eq⟩,active,rip⟩ := Receive.parent_run own
          change d = .run i at eq
          subst d
          change s0.RIP = prefixPath.pc j at rip
          have mem := rip ▸ (prefixSites idx).1
          have tables :=
            (Receive.record_phase_run_frame prior.endpoint.refined.machine active st mem).1
          have activeU := Receive.selected_of_tables active tables
          refine ⟨(dispatcher_solo prior.endpoint active
            (rip ▸ (prefixSites idx).2.2.1)).of_tables tables, fun chU => ?_⟩
          have kept := stackChange_of_keepPC (e := ⟨s0,.run i,dst,es⟩)
            (rip ▸ (prefixSites idx).2.1)
          have same : callSites (pre ++ [⟨s0,.run i,dst,es⟩]) = callSites pre := by
            simp [callSites,callStack_snoc,kept,adjustStack]
          have old : ∃ a, Mat a pre s0 ∧ F j a s0 := by
            cases j with
            | zero =>
              obtain ⟨a,mat,kind,len⟩ := recordAtHead prior srcPre active rip (same ▸ chU)
              exact ⟨a, mat, initial kind len⟩
            | succ n =>
              exact (ih prior srcPre ⟨_,Control.activeContext active.1 active.2,rip⟩ (by omega)
                (by omega)).2 (same ▸ chU)
          obtain ⟨a, mat, f⟩ := old
          refine ⟨a, mat.keep [⟨s0,.run i,dst,es⟩] (fun y mem c call _ => ?_)
            (prefixBytes prior srcPre active mem st),
            advance idx prior srcPre active rip mat.mat f st inv activeU⟩
          obtain rfl := List.mem_singleton.mp mem
          exact (no_call_of_run rfl call).elim
  cases k with
  | zero =>
    obtain ⟨a, mat, kind, len⟩ := recordAtHead inv src sel ip ch
    exact ⟨a, mat, initial kind len⟩
  | succ j => exact (key inv src ⟨_,Control.activeContext sel.1 sel.2,ip⟩ (by omega) bound).2 ch

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
