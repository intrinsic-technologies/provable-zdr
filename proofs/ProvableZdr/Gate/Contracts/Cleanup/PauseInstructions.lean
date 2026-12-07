import ProvableZdr.Gate.Contracts.Cleanup.PauseEntry
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Contracts.Wire.EntryEffect

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.UserProcess X86Proofs Control

private noncomputable def pauseLocation : Control.Location :=
  ⟨⟨Img.Fn.f_400083.fn,Img.place_f_400083⟩,5,9,Img.Fn.f_400083.b5 Img.place_f_400083⟩

private theorem syscall_location : Control.locate 0x4000ae = some pauseLocation := by kernel_rfl

/-- The MOV at the head of the pause loop carries the completed wipe into the
following SYSCALL instruction. Its successor also preserves the same cursor. -/
theorem pause_number_effect {h s w} (inv : Invariant installed h s w) (active : selected s)
    (pc : s.RIP = 0x4000a9) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x4000ae ∧ u.regValue .rax = 34 ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  obtain ⟨u,run,ip,nr,ext,fixed,ready⟩ := pause_number_step inv active pc i
  refine ⟨u,run,ip,nr,?_⟩
  let e := Edge.mk s (.run i) u []
  let old := inv.endpoint.refined
  have nonempty := history_nonempty_of_pc inv (by rw [pc]; decide)
  have user : selected u := by simpa only [selected,ext] using active
  have ctx := Control.activeContext user.1 user.2
  have atSource : AtPause s := ⟨_,Control.activeContext active.1 active.2,by change s.RIP.toNat ∈ _; rw [pc]; decide⟩
  have data := old.machine.scrub.pauseGuard (.inl ⟨_,atSource.choose_spec.1,.inr atSource.choose_spec.2⟩)
  have guard := data.silent (e := e) (by change u.external.fileSystem.contents.get? 7 = _; rw [ext])
    (by change u.external.drivers.nsmRequests = _; rw [ext]) rfl rfl
  have scrub : ScrubProgress (h ++ [e]) u := by
    apply Successor.scrub_run old.machine.scrub active.1
    · intro c found atStos
      cases Option.some.inj (ctx.symm.trans found)
      change u.RIP.toNat ∈ ReleasePC.stos at atStos
      rw [ip] at atStos
      exact (of_decide_eq_false (by decide) atStos).elim
    · exact fun _ => .inl atSource
    · simpa only [filled,gateByte,ext] using id
    · exact fun _ => guard
  have gate : GateInstruction u := ⟨⟨pauseLocation,ip ▸ syscall_location,fun _ _ _ => True.intro⟩,
    fun _ => ready.readyMidRepAt.of_inputs,fun rep => by rw [ready.repeatClear] at rep; contradiction⟩
  have machine := Successor.machine_of_layout (Successor.image_no_store (e := e) old.machine.images ext)
    scrub (Successor.dispatcher_main user (ip ▸ (by decide))) (ext ▸ old.machine.privateWrites)
    (old.machine.backingPages.of_frame (by rw [ext]) (by rw [ext]; exact Nat.le_refl _))
    (fun _ => (old.machine.syscall active).of_fixedPart fixed) (fun _ => Or.inl gate)
  have log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [ext]
  obtain ⟨rx,mon⟩ := Successor.run_observations (h := h) (i := i) active.1 log
  have enter : enterSite u = none := by simp only [enterSite,user.1,user.2,ip]; rfl
  have owner : siteAt (h ++ [e]) u = siteAt h s := by
    simp only [e,siteAt,enter,Option.getD_none,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have wire : WireRefinement installed (h ++ [e]) u w := by
    apply Successor.wire_away (e := e) (v := w) (old.wire nonempty) user
    · change u.RIP.toNat ∉ _; rw [ip]; decide
    · change ¬(_ ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ _); rw [ip]; decide
    · rw [owner]; exact id
    · rw [mon]
    · exact rx
    · simp only [e,memory,ext]
  have life : ChildLifetime (h ++ [e]) u := by
    apply old.lifetime.advance (e := e) rfl
    · intro t ht; simpa only [e,ext] using ht
    · intro t ht; simpa only [e,ext] using ht
    · intro _ _ _ _; change ChildWindow u.RIP.toNat; rw [ip]; decide
  have refined : Refinement installed (h ++ [e]) u w :=
    ⟨fun _ => wire,Successor.attempts_run_backing (i := i) inv active.1 (backing := s.external.backing) ext,
      machine,Successor.kill_away user (ip ▸ (by decide)) (ip ▸ (by decide)),life⟩
  have cuts : MachineCuts installed (h ++ [e]) u w := by
    constructor
    · intro rec; have hit := rec.2.2; rw [ip] at hit; contradiction
    case terminalPause => exact fun _ => guard
    case sendPending => exact SendPendingCut.frame inv.endpoint.memory.sendPending (by rw [mon])
    case lowPagesClear => simpa only [gateByte,ext] using inv.endpoint.memory.lowPagesClear
    all_goals intro _ hit; rw [ip] at hit; exact (of_decide_eq_false (by decide) hit).elim
  have overflow : OverflowCleanup installed (h ++ [e]) u := by
    intro seen
    obtain ⟨x,mem,late⟩ := seen
    rcases List.mem_append.mp mem with prev | last
    · obtain ⟨phase,attempt,pipes⟩ := inv.endpoint.overflow ⟨x,prev,late⟩
      rw [mon]; refine ⟨phase,attempt,?_⟩
      rintro (⟨_,here⟩ | opened)
      · rw [ip] at here; exact (of_decide_eq_false (by decide) here).elim
      · simpa only [NoGatePipes,descriptorFile?,ext] using pipes (.inr opened)
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨_,_,call,_⟩ := late
      contradiction
  apply Contracts.Wire.ordinary_effect inv nonempty _ _ _ log _ _ _ _ _ _ cuts overflow refined
  · exact ⟨by rw [ext],fun _ _ _ _ => by rw [ext]⟩
  · simpa only [EngineSocketFree,descriptorFile?,ext] using inv.endpoint.sockets
  · intro t; simp only [ttyWritten,ext]; cases s.external.tty? t <;> simp
  all_goals rw [ext]

/-- Entering the measured pause syscall from user space is itself an accepted
release edge, with 34 in the saved syscall entry. -/
theorem pause_syscall_effect {h s w} (inv : Invariant installed h s w) (active : selected s)
    (pc : s.RIP = 0x4000ae) (rax : s.regValue .rax = 34) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  obtain ⟨hist,t,found,step,nr,guard,_⟩ := pause_syscall_cut inv active pc rax i
  let entry := Syscall.entryOf (attemptState s i.bits)
  have n : (Engine.syscallNumber entry.context).toNat = 34 := congrArg BitVec.toNat nr
  have ref := Successor.syscall_entry_guarded (entry := entry) inv hist active found step rfl
    (fun _ => guard) (by rw [n]; decide)
    (fun _ _ _ _ _ _ read eq _ => by omega)
    (fun _ _ _ _ _ _ write eq _ => by omega)
  exact ⟨_,step,Contracts.Wire.pending_entry_effect inv hist active found i ref.2⟩

end ProvableZdr.Gate.Proof.Cleanup
