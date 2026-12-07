import ProvableZdr.Gate.Contracts.Boot.Startup
import ProvableZdr.Gate.Contracts.Boot.FileShape
import ProvableZdr.Gate.Contracts.Wire.Decision

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.UserProcess X86Proofs
open ProvableZdr.Gate.Contracts.Wire

private noncomputable def pivotLocation : Control.Location :=
  ⟨⟨Img.Fn.f_400000.fn, Img.place_f_400000⟩, 0, 1, Img.Fn.f_400000.b0 Img.place_f_400000⟩

theorem pivot_gate {u : KernelState} {i : StepInputs} (pc : u.RIP = 0x400003)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent u) : Control.GateInstruction u := by
  refine ⟨⟨pivotLocation, by rw [pc]; kernel_rfl, ?_⟩,
    fun j => (ready.of_inputs (tsc' := j.tsc) (pageFaultPresent' := j.pageFaultPresent)).readyMidRepAt,
    fun flag => by rw [ready.repeatClear] at flag; contradiction⟩
  intro t view j
  have ip : t.RIP = 0x400003 := view.rip.trans pc
  have a : Img.place_f_400000.pc Img.Fn.f_400000.code 0 = 0x400000 := rfl
  have b : Img.place_f_400000.pc Img.Fn.f_400000.code 1 = 0x400003 := rfl
  have c : Img.place_f_400000.pc Img.Fn.f_400000.code 2 = 0x40000a := rfl
  simp [pivotLocation, Img.Fn.f_400000.b0, Control.guards, Lift.Guard, a, b, c, attemptState, ip]
  apply Lift.WriteGuard.writesOk_of_noMem
  intro comp mem addr
  change comp ∈ [Component.reg 4, Component.rip] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact fun h => h

theorem entry_wire {h u w} (pc : u.RIP = 0x400000 ∨ u.RIP = 0x400003)
    (site : siteAt h u = .boot) : WireRefinement installed h u w := by
  constructor
  · intro header active hit
    rcases pc with pc | pc <;> rw [pc] at hit <;> cases header <;> exact (of_decide_eq_false (by decide) hit).elim
  · intro d v es c e owner
    simp [site] at owner
  · intro active hit
    rcases pc with pc | pc <;> rw [pc] at hit <;> exact (of_decide_eq_false (by decide) hit).elim
  · intro d v es c e owner
    simp [site, Site.writes] at owner
  · intro _ owner; simp [site] at owner
  · intro _ owner
    simp [site, Site.writes] at owner
  · intro _ owner; simp [site] at owner
  · intro _ owner
    simp [site, Site.writes] at owner
  · intro _ lo; rcases pc with pc | pc <;> rw [pc] at lo <;> contradiction
  · intro key owner; rw [site] at owner; simp at owner

theorem initial_load {h s} (reached : Reached installed h s) (empty : h = []) :
    ∃ b, BootOk installed gateElf b ∧ sBoot installed gateElf b = some s := by
  cases reached with
  | boot ok loaded => exact ⟨_, ok, loaded⟩
  | snoc => simp at empty

/-- The first run extends the empty prefix, including the first nonempty
wire refinement, the boot filesystem invariant and the guard of the LEA. -/
theorem first_run_quiet {s w} (inv : Invariant installed [] s w) (i : StepInputs) :
    GateCase.Quiet [] s w (.run i) := by
  obtain ⟨b, _, loaded⟩ := initial_load inv.reached rfl
  let img : X86Proofs.VM.Image KernelData := ⟨fun _ => none, fun _ => none, Img.code⟩
  have boot := boot_machine (img := img) rfl loaded
  obtain ⟨ref, _, _⟩ := boot.user
  have user : gateUser s :=
    ⟨ref.selected, by rw [TaskAt.lookup ref.toTaskAt]; exact ref.user⟩
  obtain ⟨u, step, pc, _, ext, ready, fixed⟩ := startup_move_frame loaded i
  let e := Edge.mk s (.run i) u []
  have user' : gateUser u := by simpa only [gateUser, ext] using user
  have log := congrArg (fun k : KernelData => k.drivers.nsmRequests) ext
  have mon := (Successor.run_observations (h := []) (i := i) user.1 log).2
  change monAt installed [e] = _ at mon
  have entry : siteAt [e] u = .boot := by
    simp only [siteAt, enterSite, e, user'.1, user'.2, user.1, user.2, pc, boot.entry,
      List.foldl_cons, List.foldl_nil]
    rfl
  have interior : Successor.MainInterior u.RIP.toNat := by rw [pc]; decide
  have refined := (Successor.backing_with_wire (backing := s.external.backing)
    inv user step ext (by rw [ext]; exact Nat.le_refl _)
    (Successor.image_no_store inv.endpoint.refined.machine.images ext)
    (fun _ fill => by simpa only [Control.filled, Control.gateByte, ext] using fill)
    fixed (pivot_gate pc ready) interior.2.2.1 interior.2.2.2.1 interior.2.2.2.2.1
    interior.2.2.2.2.2.1 (Successor.dispatcher_main user' (by rw [pc]; decide))
    (by intro tid old; contradiction) (entry_wire (.inr pc) entry)).2
  have off : OutsideCuts u.RIP.toNat := by rw [pc]; decide
  have cuts : MachineCuts installed [e] u w := by
    refine ⟨fun r => (off.1 (congrArg BitVec.toNat r.2.2)).elim,
      fun _ hit => (off.2.1 hit).elim, fun _ hit => (off.2.2.1 hit).elim,
      fun _ hit => (off.2.2.2.1 hit).elim,
      fun ctx => (user_away_pause user' off.2.2.2.2.1 ctx).elim,
      CreateOpenCut.away (by rw [pc]; decide), ?_, ?_⟩
    · exact SendPendingCut.frame inv.endpoint.memory.sendPending (by rw [mon])
    · simpa only [Control.gateByte, ext] using inv.endpoint.memory.lowPagesClear
  have facts : EdgeFacts installed e := by
    refine ⟨onlyModelFile_of_frame (loaded_file_shape loaded)
      ⟨ext ▸ rfl, fun _ _ _ _ => ext ▸ rfl⟩, inv.endpoint.sockets, ?_, ?_, ?_, ?_⟩
    · simpa only [EngineSocketFree, descriptorFile?, ext, e] using inv.endpoint.sockets
    · intro id
      change ttyWritten s u id = []
      unfold ttyWritten
      rw [ext]
      cases s.external.tty? id <;> simp
    · intro c called; contradiction
    · intro tid ran; contradiction
  have empty : e.call = none := rfl
  have overflow : OverflowCleanup installed [e] u := by
    rintro ⟨z, member, c, _, called, _⟩
    obtain rfl := List.mem_singleton.mp member
    rw [empty] at called; contradiction
  have effect := child_effect inv (show ChildFacts [] w e from
    ⟨.other rfl log, by simp [empty], facts, (congrArg Monitor.valid mon).trans inv.endpoint.monitor,
      cuts, overflow, refined, ext ▸ inv.endpoint.pid1Quiet, ext ▸ inv.endpoint.pid1Process,
      ext ▸ inv.endpoint.noKvm⟩)
  unfold GateCase.Quiet
  rw [step]
  exact ⟨effect, by simp [planned, framesAt, sessionFrames, vsockOut], congrArg Prod.fst (nsm_silent log)⟩

end ProvableZdr.Gate.Proof.Boot
