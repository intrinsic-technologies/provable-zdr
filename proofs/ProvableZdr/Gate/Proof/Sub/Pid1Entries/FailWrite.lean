import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtFail
import ProvableZdr.Gate.Proof.WriteHistory
import ProvableZdr.Gate.Contracts.Reply.Classified
import ProvableZdr.Gate.Contracts.Wire.WriteFirstPost
import ProvableZdr.Gate.Contracts.Wire.WriteResumeAll
import ProvableZdr.Gate.Contracts.Wire.WriteResumePost

/-! # The edges under the FAIL write (`FailWriteFrame`)

While the FAIL write's call (`0x40107b`) is on top of the call stack and PID 1 is not visible,
PID 1's saved entry is the wrapper's `write` (`0x40016e`, number 1):

* the measured entry of a saved PID-1 call that returns to `0x400170` has number 1
  (`syscallRows`), so a `write` writes no PID-1 memory and `AvoidRel` keeps every BSS byte, with
  or without a child;
* with no child, an edge without a call is idle; an edge with a call is the reply or resume of
  that `write`. The site is FAIL (`fail_site`), so the wire invariant names the pending send and
  the send classifier gives `PacketKernelUpdate`: only sockets, the current task and PID 1's
  phase change. The model file is kept, and a `write` leaves the child alone.

The provenance of the wrapper under a pending send is the premise `PendingWriteHistory` (the main proof's
`pending_write_history`, which rests on `childStepParentFrame`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census

/-- `PendingWriteHistory` with source facts at the write's source (in place of `MachineInv s`). -/
def PendingWriteHistorySrc : Prop :=
  ∀ {h s w d u es c pre issued old ch f next b j}, Invariant installed h s w → SourceFacts h s →
    PendingSend installed h ⟨s,d,u,es⟩ c w pre issued old ch f next b j →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 1 →
    match d with
    | .reply _ => Nonempty (Contracts.Wire.ReadyWritePath h pre issued)
    | .resume _ _ => ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true
    | _ => False

/-! ### Site markers -/

/-- The site after an edge. -/
theorem siteAt_snoc (h : List Edge) (s : KernelState) (d : Decision) (u : KernelState)
    (es : List Event) :
    siteAt (h ++ [⟨s, d, u, es⟩]) u = (enterSite u).getD (siteAt h s) := by
  simp [siteAt, List.foldl_append]

/-- The PCs of the arm after its entry and of the write wrapper: none is a site marker. -/
def quietPCs : List Nat :=
  [0x401061, 0x401068, 0x40106f, 0x401074, 0x40107b, 0x401080, 0x401084,
   0x400160, 0x400163, 0x400166, 0x400169, 0x40016e, 0x400170]

theorem enterSite_quiet {u : KernelState} (mem : u.RIP.toNat ∈ quietPCs) : enterSite u = none := by
  simp only [quietPCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  unfold enterSite
  rcases mem with a | a | a | a | a | a | a | a | a | a | a | a | a <;> (rw [a]; split <;> rfl)

theorem enterSite_entry {u : KernelState} (sel : Control.selected u)
    (pc : u.RIP.toNat = 0x40105c) : enterSite u = some .fail := by
  unfold enterSite
  simp [sel.1, sel.2, pc, ReleasePC.failHeaders]

theorem selected_of_enterSite {u : KernelState} {x : Site} (mark : enterSite u = some x) :
    Control.selected u := by
  apply Classical.byContradiction
  intro no
  unfold enterSite at mark
  have hcond : (u.external.current != some pid1 ||
      !(u.external.task? pid1).any (fun t => t.phase.isUser)) = true := by
    by_cases hc : u.external.current = some pid1
    · have hu : (u.external.task? pid1).any (fun t => t.phase.isUser) = false := by
        cases h1 : (u.external.task? pid1).any (fun t => t.phase.isUser) with
        | false => rfl
        | true => exact (no ⟨hc, h1⟩).elim
      simp [hc, hu]
    · simp [hc]
  simp [hcond] at mark

private theorem tail_quiet {n : Nat} (mem : n ∈ failMain.tail) : n ∈ quietPCs := by
  simp only [failMain, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with a | a | a | a | a | a | a <;> (rw [a]; decide)

private theorem wrapper_quiet {n : Nat} (mem : n ∈ failWrite.pcs) : n ∈ quietPCs := by
  simp only [Wrapper.pcs, failWrite, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  rcases mem with (a | a | a | a) | a | a <;> (rw [a]; decide)

set_option maxRecDepth 32768 in
private theorem sweep_tail : All.allEntries.all (intoOk failMain failMain.tail) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cont_tail : All.allEntries.all (contOk 0x40107b failMain.tail) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem lists_checked :
    (failMain.all fun n => ReleasePC.reached n) = true ∧
    (syscallPCs.all fun pc => !failMain.contains (BitVec.add pc 2).toNat) = true ∧
    failMain.contains 0x400000 = false ∧
    (syscallPCs.all fun pc => (BitVec.add pc 2).toNat != 0x400170 ||
      Coverage.syscallRows.all fun r => r.1 != pc.toNat || r.2 == 1) = true := by
  decide +kernel

/-! ### The site under the FAIL write -/

/-- PID 1 in the arm, or under the write's call, is in the FAIL site. -/
def FailSite (h : List Edge) (s : KernelState) : Prop :=
  (∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ failMain → siteAt h s = .fail) ∧
  (Caller h 0x40107b → siteAt h s = .fail)

/-- The site after an edge that enters no other site. -/
private theorem keep_site {h s d u es} (old : siteAt h s = .fail)
    (ok : Control.selected u → u.RIP.toNat ∈ quietPCs ∨ u.RIP.toNat = 0x40105c) :
    siteAt (h ++ [⟨s, d, u, es⟩]) u = .fail := by
  rw [siteAt_snoc]
  cases mark : enterSite u with
  | none => exact old
  | some x =>
    have sel := selected_of_enterSite mark
    rcases ok sel with q | e
    · rw [enterSite_quiet q] at mark
      cases mark
    · rw [enterSite_entry sel e] at mark
      cases mark
      rfl

/-- `FailSite` at every reached state. -/
theorem fail_site {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    FailSite h s := by
  refine srcAlong (A := FailSite) ?_ ?_ inv src
  · intro b s _ loaded
    refine ⟨?_, ?_⟩
    · intro ctx vis zone
      obtain ⟨_, t, found, user⟩ := boot_pid1_process loaded
      have entry := (boot_machine (img := Img.image) rfl loaded).entry
      rw [Control.bootContext entry ⟨t, found, user⟩ ctx vis] at zone
      have out := lists_checked.2.2.1
      have mem : failMain.contains 0x400000 = true := List.contains_iff_mem.mpr zone
      rw [mem] at out
      cases out
    · rintro ⟨f, head, _⟩
      simp [callStack] at head
  · intro h s w d u es v invS srcS invU srcU step ih
    have held : FailSite h s := ih invS srcS (Nat.le_refl _)
    have sk := skel failWrite_ok invS srcS
    have skU := skel failWrite_ok invU srcU
    have underCall (old : siteAt h s = .fail) (c : Caller (h ++ [⟨s, d, u, es⟩]) 0x40107b) :
        siteAt (h ++ [⟨s, d, u, es⟩]) u = .fail :=
      keep_site old fun selU => .inl (wrapper_quiet (skU.inside c _ (selected_visible selU)))
    have inMain (old : siteAt h s = .fail) (zone : u.RIP.toNat ∈ failMain) :
        siteAt (h ++ [⟨s, d, u, es⟩]) u = .fail := by
      refine keep_site old fun _ => ?_
      rcases List.mem_cons.mp zone with first | tail
      · exact .inr first
      · exact .inl (tail_quiet tail)
    by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i, rfl, active⟩ := own
      have here := selected_visible active
      refine ⟨fun ctx vis zone => ?_, fun c => ?_⟩
      · rcases pid1_run_row_or_syscall invS active step with row | ⟨task, entry, found, phase, _⟩
        · have selU := selected_of_row row active
          cases visible_selected selU vis
          change u.RIP.toNat ∈ failMain at zone
          rcases List.mem_cons.mp zone with first | tail
          · rw [siteAt_snoc, enterSite_entry selU first]
            rfl
          · refine inMain ?_ zone
            rcases into_call failMain failMain.tail 0x40107b sweep_tail cont_tail
                (fun n mem => List.all_eq_true.mp lists_checked.1 n (List.mem_cons_of_mem _ mem))
                invS srcS active step selU tail with inside | c
            · exact held.1 _ here inside
            · exact held.2 c
        · rw [hidden_of_carries found (.inl phase)] at vis
          cases vis
      · refine underCall ?_ c
        rcases caller_snoc sk.below c with ⟨_, old⟩ | ⟨f, _, pc⟩
        · exact held.2 old
        · exact held.1 _ here (by change s.RIP.toNat ∈ failMain; rw [pc]; decide)
    · have notOwn : ∀ i, d = .run i → ¬ Control.selected s := fun i eq sel => own ⟨i, eq, sel⟩
      obtain ⟨nonPid1, keep⟩ :=
        nonPid1Frame_step Sub.Pid1Stack.handlers invS srcS.machine step notOwn
      refine ⟨fun ctx vis zone => ?_, fun c => underCall (held.2 ((caller_keep keep _).mp c)) c⟩
      rcases nonPid1.visible ctx vis with seen | ⟨task, entry, value, found, carries, rfl⟩
      · refine keep_site (held.1 ctx seen zone) fun selU => ?_
        have eq := visible_selected selU vis
        subst eq
        change u.RIP.toNat ∈ failMain at zone
        rcases List.mem_cons.mp zone with first | tail
        · exact .inr first
        · exact .inl (tail_quiet tail)
      · obtain ⟨pc, site, rip⟩ := completed_rip srcS.machine found carries value
        have ok := List.all_eq_true.mp lists_checked.2.1 pc site
        rw [rip] at zone
        rw [List.contains_iff_mem.mpr zone] at ok
        cases ok

/-! ### The model file across a packet update -/

theorem ready_packet {h s u w off} (ep : Endpoint installed h s w)
    (kernel : Contracts.Wire.PacketKernelUpdate s u) (ready : Receive.ModelFileReady s off) :
    Receive.ModelFileReady u off := by
  have facts := Contracts.Wire.packet_kernel_facts ep kernel
  obtain ⟨⟨task, phase, current, sockets, found, _, update⟩⟩ := kernel
  obtain ⟨r⟩ := ready
  refine ⟨⟨r.fd, r.opened, r.md, r.sz, r.ps, r.fdSmall, ?_, ?_, r.target, r.writable, r.offset,
    ?_, ?_, ?_⟩⟩
  · exact Receive.bytesAt_of_gateByte_eq r.fdBytes (by rw [Receive.littleBytes4_size]; decide)
      (fun i _ => facts.gateByte _)
  · have lookup := r.lookup
    have found' : s.external.tasks.get? pid1 = some task := found
    simp only [descriptorFile?, KernelData.task?, KernelData.fileTable?] at lookup ⊢
    rw [found'] at lookup
    rw [update]
    simpa [KernelData.setTask] using lookup
  · rw [update]
    exact r.meta7
  · exact r.vm.congr (by rw [update]; rfl) (by rw [update]; rfl) (by rw [update]; rfl)
  · exact ⟨by rw [update]; exact r.storage.cursor, by rw [update]; exact r.storage.contents⟩

/-! ### The frame -/

/-- A saved PID-1 call under the FAIL write is a `write`. -/
private theorem saved_write {h s w task entry}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (mi : MachineInv s) (caller : Caller h 0x40107b)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    (Engine.syscallNumber entry.context).toNat = 1 := by
  have ret := (skel failWrite_ok inv src).saved caller task entry found carries
  change entry.returnPoint.rip.toNat = 0x400170 at ret
  obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  rw [rip] at ret
  have ok := List.all_eq_true.mp lists_checked.2.2.2 pc regs.site
  rw [ret] at ok
  simp only [bne_self_eq_false, Bool.false_or] at ok
  have rows := List.all_eq_true.mp ok _ regs.row
  simpa using rows

/-- `FailWriteFrameSrc`. -/
theorem failWriteFrame (history : PendingWriteHistorySrc) : FailWriteFrameSrc := by
  intro h s w d u es inv src step caller hidden
  have mi := src.machine
  have notOwn : ∀ i, d = .run i → ¬ Control.selected s := fun i _ sel => by
    rw [selected_visible sel] at hidden
    cases hidden
  have written {task entry} (found : s.external.task? pid1 = some task)
      (carries : Coverage.Carries task.phase entry) :
      AvoidRel.SyscallWriteDisjoint (fun _ => True) s.external
        (Engine.syscallNumber entry.context) (Engine.syscallArguments entry.context) := by
    unfold AvoidRel.SyscallWriteDisjoint
    rw [saved_write inv src mi caller found carries]
    trivial
  refine ⟨fun a range => ?_, fun noChild => ?_⟩
  · have x := src.extra
    have pk := x.prefixData mi
    obtain ⟨rel, _⟩ := avoidRel_nonPid1Run (Q := fun _ => True) pk x.noKvmDevice mi notOwn
      (fun answers call _ _ _ => by
        obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task call
        exact written found (.inl phase))
      (fun answers task entry wait _ found phase =>
        x.stop.pid1_blocked_write_disjoint found phase (written found (.inr (.inl ⟨wait, phase⟩))))
      step
    exact rel.bytes pk a range trivial
  · cases cl : (Edge.mk s d u es).call with
    | none =>
      have idle := idleFrame inv mi noChild step notOwn cl
      exact ⟨idle.files, idle.child⟩
    | some c =>
      have dom : ProcessDomain s.external none := noChild ▸ inv.endpoint.refined.lifetime.domain
      have who : c.tid = pid1 ∧ c.nr = 1 := by
        rcases Contracts.Attempt.call_cases cl with ⟨a, reply, _⟩ | ⟨a, resume⟩
        · obtain ⟨ref, _, nrEq, _, _⟩ := Contracts.Attempt.call_reply reply cl
          have pid : c.tid = pid1 := dom.onlyTask _ _ (Contracts.Attempt.ref_task ref).1
          have key : ∀ t (r : KernelData.PendingSyscall s.external t), t = pid1 →
              c.nr = (Engine.syscallNumber r.entry.context).toNat → c.nr = 1 := by
            intro t r eq nrR
            subst eq
            obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task r
            rw [nrR, saved_write inv src mi caller found (.inl phase)]
          exact ⟨pid, key _ ref pid nrEq⟩
        · obtain ⟨_, task, entry, wait, found, phase, nrEq, _⟩ :=
            Contracts.Attempt.call_resume resume cl
          have pid : c.tid = pid1 := dom.onlyTask _ _ found
          rw [pid] at found
          exact ⟨pid, by rw [nrEq, saved_write inv src mi caller found (.inr (.inl ⟨wait, phase⟩))]⟩
      obtain ⟨pid, nr⟩ := who
      have site := (fail_site inv src).2 caller
      have hist := Contracts.Wire.nonempty_at_wire_site inv (by rw [site]; decide)
      obtain ⟨pre, issued, old, ch, f, next, b, j, pend⟩ :=
        (inv.endpoint.refined.wire hist).sending d u es c (by simp [site, Site.writes]) cl pid nr
      have outcome : Contracts.Wire.WriteOutcome h pre issued ⟨s, d, u, es⟩ c ch f := by
        have record := history inv src pend step cl pid nr
        cases d with
        | reply answers =>
          obtain ⟨path⟩ := record
          exact Contracts.Wire.first_write_reply_outcome inv mi pend path step cl pid nr
        | resume tid answers =>
          obtain ⟨tidEq, _⟩ := Contracts.Attempt.call_resume rfl cl
          cases tidEq.symm.trans pid
          exact Contracts.Wire.resumed_write_call_outcome inv mi pend step cl nr record
            Contracts.Wire.writeWaitDescriptorRetained_of_fds
        | _ => exact record.elim
      obtain ⟨_, kernel, _⟩ := Contracts.Reply.classified_outcome inv pend.pc step outcome
      refine ⟨fun off ready => ready_packet inv.endpoint kernel ready, ?_⟩
      rw [outstandingChild_snoc, noChild]
      unfold childAfter
      rw [cl]
      simp [pid, nr]

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
