import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Kept.PipeMemory

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CryptoBridge Census CallSetup Sub.Kept Launch

private theorem pendingNotUser {s : KernelState} (sel : Control.selected s)
    (c : KernelData.PendingSyscall s.external pid1) : False := by
  have task : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have user := sel.2
  rw [task] at user
  simp [Cleanup.phase_of_pending c,Task.Phase.isUser] at user

private theorem offEntry {s : KernelState} (ip : s.RIP = 0x402bdf) {pcs : List (BitVec 64)}
    (here : s.RIP ∈ pcs) (off : (0x402bdf : BitVec 64) ∉ pcs) : False := off (ip ▸ here)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem atPipeEntry {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x402bdf) : PipeStage h s := by
  have ctx := Control.activeContext sel.1 sel.2
  have ip : (ThreadContext.capture s).RIP.toNat = 0x402bdf := by change s.RIP.toNat = _; rw [pc]; rfl
  cases Pid1Prov.prepInv_of_source inv src with
  | withChild _ _ _ none =>
    exact (none _ ctx (by rw [ip]; decide +kernel)).elim
  | outside _ _ none =>
    exact (none _ ctx (by rw [ip]; decide +kernel)).elim
  | inRbxPre _ _ _ st => exact ((by decide +kernel : 0x402bdf ∉ rbxPrePCs) (ip ▸ st.1)).elim
  | inRbxBody _ st =>
    have pos := st.inPCs
    rw [pc] at pos
    exact ((by decide +kernel : 0x402bdf ∉ rbxBodyPCs) pos).elim
  | atClockEntry _ _ p _ => rw [p] at pc; contradiction
  | inPrep st =>
    cases st with
    | pipes p => exact p
    | format f => cases f with
      | f1 p | f2 p => exact (offEntry pc p.inPCs (by decide +kernel)).elim
    | writeSetup p | postWrite _ p | wipeClose _ p | toClock p =>
      exact (offEntry pc p.inPCs (by decide +kernel)).elim
    | inWritePre _ _ ex => obtain ⟨_,_,_,_,_,_,_,p,_⟩ := ex; exact (offEntry pc p.pc (by decide)).elim
    | inClosePre _ _ ex => obtain ⟨_,_,_,_,_,p,_⟩ := ex; exact (offEntry pc p.pc (by decide)).elim
    | inWritePending _ ex => obtain ⟨_,_,_,_,pend⟩ := ex; exact (pendingNotUser sel pend.call.choose).elim
    | inClosePending _ ex => obtain ⟨_,_,_,pend⟩ := ex; exact (pendingNotUser sel pend.call.choose).elim
    | inWriteRet _ _ _ p _ _ _ _ _ _ | inCloseRet _ _ p _ _ _ => rw [p] at pc; contradiction

def InPipeWindow (s : KernelState) : Prop :=
  Control.selected s → ReleasePC.reached s.RIP.toNat = true →
    (pipeRow.live ++ pipeRow.anchors).any (·.has s.RIP.toNat) = true

private theorem windowStart {a es s} (path : DispatcherPath a es s) (endAt : InPipeWindow s)
    (whole : ∀ e ∈ es, InPipeWindow e.before) : InPipeWindow a := by
  cases path with
  | nil => exact endAt
  | cons _ _ _ => exact whole _ List.mem_cons_self

private theorem excluded {s : KernelState} (window : InPipeWindow s) (solo : Solo pid1 s)
    {pc : BitVec 64} (ip : s.RIP = pc) (real : ReleasePC.reached pc.toNat = true)
    (off : (pipeRow.live ++ pipeRow.anchors).any (·.has pc.toNat) = false) : False := by
  have pos := window (selected_of_solo_prep solo) (ip ▸ real)
  rw [ip,off] at pos
  cases pos

/-- Replay the three pipe calls to formatter entry, keeping the source archive
for each intermediate state. Both exits from the pipe stages have measured PCs.
Only the successful exit can be in the recovered interval. -/
theorem walkPipes {pre body a s w} (path : DispatcherPath a body s)
    (inv : Invariant installed (pre ++ body) s w) (src : SourceFacts (pre ++ body) s)
    (window : ∀ e ∈ body, InPipeWindow e.before) (endAt : InPipeWindow s)
    (pos : PipeStage pre a ∨ Solo pid1 a ∧ a.RIP = 0x402c68)
    (prior : SinceLaunch pre a) : SinceLaunch (pre ++ body) s := by
  induction path generalizing pre with
  | nil => simpa using prior
  | @cons a d u es tail s run _ path ih =>
    let e : Edge := ⟨a,d,u,es⟩
    obtain ⟨_,old⟩ := Receive.inv_step_source inv (front := pre) (e := e) rfl
    have before := src_prefix src (pre := pre) (e := e) rfl
    obtain ⟨_,after⟩ := PhaseSrc.after_inv inv (pre := pre) (e := e) rfl
    have dst : Invariant installed ((pre ++ [e]) ++ tail) s w := by simpa [e] using inv
    have sf : SourceFacts ((pre ++ [e]) ++ tail) s := by simpa [e] using src
    have atU : MachineInv u := by
      cases tail with
      | nil => cases path; exact src.machine
      | cons x xs =>
        have matchU : x.before = u := by cases path; rfl
        exact matchU ▸ sf.prefixMachine x (List.mem_append_right _ List.mem_cons_self)
    have later : ∀ x ∈ tail, InPipeWindow x.before := fun x mem => window x (List.mem_cons_of_mem _ mem)
    have allowed := windowStart path endAt later
    have advance (posU : PipeStage (pre ++ [e]) u ∨ Solo pid1 u ∧ u.RIP = 0x402c68)
        (frame : (monAt installed (pre ++ [e])).active = (monAt installed pre).active ∧ RequestBytes u a) :
        SinceLaunch (pre ++ e :: tail) s := by
      simpa using ih dst sf later endAt posU (prior.extend rfl frame.1 frame.2)
    rcases pos with st | ⟨solo,pc⟩
    · have frame := pipeFrame old before after atU st run
      rcases pipeStage_step old before.machine after atU st run with next | done | failed
      · exact advance (.inl next) frame
      · exact advance (.inr ⟨done.1,done.2.2.1⟩) frame
      · exact (excluded allowed failed.1 failed.2.2.1 (by decide +kernel) (by decide)).elim
    · by_cases ran : ∃ i, d = .run i
      · obtain ⟨j,rfl⟩ := ran
        have eff := (F4011a0P06.row402c68.step old.endpoint.refined.machine (selected_of_solo_prep solo) pc run).1
        have uPC : u.RIP = 0x402c6f := eff.rip
        exact (excluded allowed (solo.of_tables (CryptoBridge.kernelTables_of_effect eff)) uPC (by decide +kernel) (by decide)).elim
      · obtain ⟨view,nc,_⟩ := nonrun_solo_silent_prep before.machine solo (fun i h => ran ⟨i,h⟩) run
        have ip : u.RIP = 0x402c68 := (congrArg (·.RIP) view.view.cpu).trans pc
        exact advance (.inr ⟨solo_of_quietView view solo,ip⟩)
          ⟨congrArg (·.active) (monAt_snoc_silent nc (nsm_silent view.nsm) after.endpoint.monitor),fun a _ _ => view.gateByte a⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
