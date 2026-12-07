import ProvableZdr.Gate.Proof.Machine.Quiet.RestSwitchMemory

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.ParkedPid1

/-- The one-byte reporter retry changes the child's task and pipe. PID 1 keeps
its address space, its saved context and the backing bytes read by its instruction. -/
theorem machine_marker_retry {h s w tid answers u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (safe : Llama2c.PrefixConfined engineElf) (child : tid ≠ pid1)
    (step : Engine.step P s (.resume tid answers) = .next u es)
    (quiet : NoEmission h s (.resume tid answers) u es) (marker : MarkerRetry s tid) :
    Control.MachineControl (h ++ [⟨s, .resume tid answers, u, es⟩]) u := by
  obtain ⟨t, en, found, rows⟩ := marker_retry_rows inv src safe child step marker
  have mi := src.machine
  have pk := src.extra.prefixData mi
  have physical := ParentGuardMemory.peerResume mi pk child step
    (rows.peers ⟨0⟩ (mi.peerPages.2.peers tid t child found).1.symm) src.extra.parentIsolation
  have row := rows.others pid1 child.symm
  have task := congrArg (Option.map Task.space) row
  have read (space : AddressSpace) (vm : s.external.space? ⟨0⟩ = some space) (a : Nat) :=
    ((privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.PeerBytes
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.reads_at) space a (physical.bytes space vm a)).2
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨avoid, _, _⟩ := AvoidRel.resume_with_parent_reads (Q := fun _ => True) pk ready
    (fun _ eq => (child eq).elim) (fun _ _ _ _ _ => Or.inl child) step
  have frame : ParentMemory s u := by
    refine ⟨physical.space, task, (avoid.bssAll (fun _ => trivial) pk mi.peerPages.2).cursor,
      read, ?_, physical.memory_eq inv mi task, fun _ mem => .inl (rows.fs ▸ mem),
      congrArg (fun fs : FileSystem => fs.contents.get? 7) rows.fs⟩
    intro a
    obtain ⟨parent, was, _⟩ := mi.pid1.pid1Process.task
    have sid := inv.endpoint.refined.machine.images.taskSpace parent was
    simp only [Control.gateByte, row, was, Option.bind_eq_bind, Option.bind_some, sid, physical.space]
    cases vm : s.external.space? ⟨0⟩ with
    | none => rfl
    | some space => simp only [Option.bind_some, read space vm a]
  obtain ⟨r, _, target⟩ := Resume.resume_cases step
  have context : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := by rw [target]; rfl
  have idle : CallSetup.parentInstruction ⟨s, .resume tid answers, u, es⟩ = none := rfl
  have kept : Control.scrubContext u = Control.scrubContext s := by
    cases previous : Control.scrubContext s with
    | some ctx => exact Census.idle_keeps_scrub Receive.pid1VisibleKept_closed inv mi step idle previous
    | none =>
      cases current : Control.scrubContext u with
      | none => rfl
      | some ctx =>
        exfalso
        obtain ⟨parent, was, _⟩ := mi.pid1.pid1Process.task
        have now := row.trans was
        cases ph : parent.phase <;>
          simp [Control.scrubContext, now, was, ph, bind, Option.bind, guard] at current previous
        by_cases selected : u.external.current = some pid1
        · simp [rows.current pid1 selected] at previous
        · simp [selected] at current
  have old := inv.endpoint.refined.machine
  refine machine_kept frame kept (fun _ impossible => nomatch impossible) ?_ old ?_
  · apply pause_kept frame.inode quiet _ old.scrub
    rintro (⟨ctx, shown, pc⟩ | ⟨task, entry, was, carries, number⟩)
    · exact .inl ⟨ctx, kept ▸ shown, pc⟩
    · exact .inr ⟨task, entry, row ▸ was, carries, number⟩
  · intro sel
    have on : Control.selected s := ⟨rows.current pid1 sel.1, row ▸ sel.2⟩
    have gate := (old.control on).resolve_right (fun live => child ((Sub.ChildExecPath.crypto_solo inv live).only _ _ found))
    have layout := frame.image (d := .resume tid answers) (es := es) old.images
    have guard := guard_of_pages context (selected_space on old.images.taskSpace)
      (selected_space sel layout.taskSpace) physical
    have setup := old.syscall on
    refine ⟨?_, .inl ⟨gate.location_of_frame guard, ?_, ?_⟩⟩
    · rw [target]
      exact ⟨setup.lstar, setup.sce⟩
    · intro i
      rw [target]
      exact EngineProjection.ready_replaceKernel {s with Repeat_String_Operation := false}
        r.kernel i.tsc i.pageFaultPresent (gate.mid i)
    · intro flag
      have sameFlag : u.Repeat_String_Operation = s.Repeat_String_Operation :=
        congrArg Machine.ThreadContext.Repeat_String_Operation context
      have samePC : u.RIP = s.RIP := congrArg Machine.ThreadContext.RIP context
      have restored : u.RIP.toNat ∈ ReleasePC.repeatString := samePC ▸ (gate.repeated (sameFlag ▸ flag)).1
      exact ⟨restored, repeat_of_image layout sel restored⟩

end ProvableZdr.Gate.Proof.QuietRest
