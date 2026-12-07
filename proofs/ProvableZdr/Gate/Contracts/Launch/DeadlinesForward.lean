import ProvableZdr.Gate.Contracts.Launch.DeadlinesSite
import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
import ProvableZdr.Gate.Contracts.Launch.ClockRun
import ProvableZdr.Gate.Contracts.CallSetup.CallRows
import ProvableZdr.Gate.Contracts.CallSetup.DirectCallArrival
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Contracts.CallSetup.SyscallSave
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.CryptoBridge.Interleaving
import LinuxUserProofs.VM.Run
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Imul.Generated.R.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sar.Generated.R.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import ProvableZdr.Gate.LinuxLemmas.Fvpl
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Forward execution inside the `.deadlines` site

Starting from the `.deadlines` entry cut at `ReleasePC.clock = 0x4036db` (`call 0x400310` for
`clock_gettime(CLOCK_MONOTONIC, phaseSP + 0x1e0)`), this module tracks PID 1 forward through all
accepted engine transitions until an exit marker (`enterSite ≠ none`) is reached:

* Stage 0 (`atCall`): `0x4036db` (`call 0x400310`), `rdi = 0x447bb0`, `rsp = phaseSP`,
  `phase = .starting keys i`, `noNotify`.
* Stage 1 (`inWrapper`): `0x400310..0x400328` (7 register-only setup instructions + `syscall`),
  preserving `SlotSaved` at `phaseSP - 8` (`0x4036e0`) and `monAt`.
* Stage 2 (`pendingClock`): pending `clock_gettime(1, 0x447bb0)` syscall, preserving all 19 fields
  of `DeadlinesClockCut` across non-reply interleavings, and transitioning via `.reply` to Stage 3.
* Stage 3 (`atRet`): `0x40032a` (`ret`), popping `0x4036e0` to Stage 4.
* Stage 4 (`postClock`): `Solo pid1 s` on the 38 instructions `0x4036e0..0x40379f`; every branch
  leaving the block lands at `0x40398d` (`.cleanup`), `0x403a61` (`.launch`), or `0x4037a5`
  (`.launch`), each of which has `enterSite ≠ none`.

Consequently, any emitting turn inside `.deadlines` (where `deadlines_emitting_reply_or_resume`
requires a PID-1 `.reply` or `.resume`) cannot occur in Stages 0, 1, 3, or 4 (all have PID 1 in
`.user` phase), nor via `.resume` in Stage 2 (PID 1 is in `.syscall`, not `.blocked`), and must
therefore be the `.reply` in Stage 2 carrying a complete `DeadlinesClockCut`. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.UserProcess X86.Helpers X86Proofs CryptoBridge CallSetup

/-! ## Entry cut at `ReleasePC.clock = 0x4036db` -/

/-- State of PID 1 upon entering `.deadlines` at `ReleasePC.clock = 0x4036db`. -/
structure DeadlinesEntryCut (h : List Edge) (s : KernelState) : Prop where
  rdi : s.regValue .rdi = 0x447bb0
  noNotify : ∀ t, s.external.task? pid1 = some t → t.rseqNotify = false
  starting : ∃ keys i, (monAt installed h).session.phase = .starting keys i ∧
    ∀ q, (monAt installed h).attempts[i]? = some q →
      q.setupFailed = false → q.pipes.size = 3 ∧ q.inputClosed = true

/-! ## Common helpers -/

private theorem selected_of_solo {s : KernelState} (solo : Solo pid1 s) : Control.selected s := by
  obtain ⟨t, ht, hp⟩ := solo.user
  exact ⟨solo.current, by rw [ht]; simp [hp, Task.Phase.isUser]⟩

private theorem solo_of_clock_entry {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (rip : s.RIP = 0x4036db) : Solo pid1 s := by
  have noWin : ¬ ChildWindow s.RIP.toNat := by rw [rip]; decide
  have dom : ProcessDomain s.external none := by
    cases hch : outstandingChild h with
    | none => exact hch ▸ inv.endpoint.refined.lifetime.domain
    | some tid =>
      exact (noWin (inv.endpoint.refined.lifetime.parent tid hch sel.1 sel.2)).elim
  obtain ⟨t, ht, huser⟩ : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user := by
    cases hlook : s.external.task? pid1 with
    | none => have h2 := sel.2; rw [hlook] at h2; cases h2
    | some t =>
      have h2 := sel.2; rw [hlook] at h2
      cases hp : t.phase <;> simp [hp, Task.Phase.isUser] at h2
      exact ⟨t, rfl, hp⟩
  exact ⟨sel.1, ⟨t, ht, huser⟩, dom.onlyTask, dom.noExternalZombie inv.endpoint.pid1Process⟩

private theorem nonrun_solo_silent {s d u es} (solo : Solo pid1 s)
    (nonrun : ∀ i, d ≠ .run i) (step : Engine.step P s d = .next u es) :
    SameProcessView s u ∧ (Edge.mk s d u es).call = none ∧
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  obtain ⟨task, found, user⟩ := solo.user
  cases d with
  | run i => exact (nonrun i rfl).elim
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst tid
      rw [VM.engine_schedule_current solo.current found (.inl user)] at step
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
      exact ⟨.refl _, rfl, rfl⟩
    · have miss : s.external.task? tid = none := by
        cases h : s.external.task? tid with
        | none => rfl
        | some v => exact (eq (solo.only tid v h)).elim
      rw [VM.engine_schedule_absent miss] at step; contradiction
  | reply answers =>
    rw [VM.engine_reply_user answers solo.current found user] at step; contradiction
  | resume tid answers =>
    have clear : ∀ v, s.external.task? tid = some v → ∀ entry wait, v.phase ≠ .blocked entry wait := by
      intro v hv entry wait
      obtain rfl := solo.only _ _ hv
      obtain rfl := Option.some.inj (hv.symm.trans found)
      rw [user]; intro h; cases h
    rw [VM.engine_resume_notBlocked tid answers clear] at step; contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [VM.engine_reap_noExternalZombie pid solo.zombies] at step; contradiction
  | trigger file answers =>
    rcases VM.engine_trigger_every P s file answers with reject | ⟨_, _, _, _, _, _, _, next, _⟩
    · rw [reject] at step; contradiction
    · obtain ⟨rfl, _⟩ := Step.Result.next.inj (step.symm.trans next)
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | network id event =>
    obtain ⟨sock, hsock, henab⟩ := EngineProjection.network_enabled_of_step step
    obtain ⟨rfl, _⟩ := EngineProjection.network_step hsock henab step
    have view : SameProcessView s {s with external := EngineProjection.networkResult s.external id event} := by
      apply LinuxLemmas.Fvpl.networkResult_preserves
        (P := fun k => SameProcessView s {s with external := k}) _ _ _ (.refl s)
      intro k sid next prior
      rw [LinuxLemmas.Fvpl.network_frame]
      exact ⟨rfl, prior.current, prior.tasks, prior.processes, prior.spaces, prior.backing⟩
    have nsmEq : (EngineProjection.networkResult s.external id event).drivers.nsmRequests = s.external.drivers.nsmRequests := by
      apply LinuxLemmas.Fvpl.networkResult_preserves
        (P := fun k => k.drivers.nsmRequests = s.external.drivers.nsmRequests) _ _ _ rfl
      intro k sid next prior
      rw [LinuxLemmas.Fvpl.network_frame]; exact prior
    exact ⟨view, rfl, nsmEq⟩

private theorem pending_nonreply_silent {s d u es task entry}
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (zombies : VM.NoExternalZombie s.external)
    (other : ∀ answers, d ≠ .reply answers) (step : Engine.step P s d = .next u es) :
    SameProcessView s u ∧ (Edge.mk s d u es).call = none ∧
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  cases d with
  | reply answers => exact (other answers rfl).elim
  | run i => rw [VM.engine_run_pending i cur found phase] at step; contradiction
  | resume tid answers => rw [VM.engine_resume_pending tid answers cur found phase] at step; contradiction
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst tid
      rw [VM.engine_schedule_current cur found (.inr ⟨entry, phase⟩)] at step
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
      exact ⟨.refl _, rfl, rfl⟩
    · rw [VM.engine_schedule_other_pending cur found phase eq] at step; contradiction
  | trigger file answers =>
    rcases VM.engine_trigger_every P s file answers with reject | ⟨_, _, _, _, _, _, _, next, _⟩
    · rw [reject] at step; contradiction
    · obtain ⟨rfl, _⟩ := Step.Result.next.inj (step.symm.trans next)
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | network id event =>
    obtain ⟨sock, hsock, henab⟩ := EngineProjection.network_enabled_of_step step
    obtain ⟨rfl, _⟩ := EngineProjection.network_step hsock henab step
    have view : SameProcessView s {s with external := EngineProjection.networkResult s.external id event} := by
      apply LinuxLemmas.Fvpl.networkResult_preserves
        (P := fun k => SameProcessView s {s with external := k}) _ _ _ (.refl s)
      intro k sid next prior
      rw [LinuxLemmas.Fvpl.network_frame]
      exact ⟨rfl, prior.current, prior.tasks, prior.processes, prior.spaces, prior.backing⟩
    have nsmEq : (EngineProjection.networkResult s.external id event).drivers.nsmRequests = s.external.drivers.nsmRequests := by
      apply LinuxLemmas.Fvpl.networkResult_preserves
        (P := fun k => k.drivers.nsmRequests = s.external.drivers.nsmRequests) _ _ _ rfl
      intro k sid next prior
      rw [LinuxLemmas.Fvpl.network_frame]; exact prior
    exact ⟨view, rfl, nsmEq⟩
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [VM.engine_reap_noExternalZombie pid zombies] at step; contradiction

private theorem slotSaved_of_sameView {s u f} (view : SameProcessView s u) (h : SlotSaved s f) :
    SlotSaved u f := by
  intro j hj
  simpa only [Control.gateByte, KernelData.task?, KernelData.space?, view.tasks, view.spaces, view.backing] using h j hj

private theorem slotSaved_of_external_eq {s u f} (ext : u.external = s.external) (h : SlotSaved s f) :
    SlotSaved u f := by
  intro j hj
  simpa only [Control.gateByte, ext] using h j hj

private theorem notPaused_of_slotSaved {h s w f} (inv : Invariant installed h s w)
    (hslot : f.slot = BitVec.ofNat 64 (Control.phaseSP - 8))
    (hcont : f.continuation = 0x4036e0) (saved : SlotSaved s f) :
    ∀ z ∈ h, ¬ Control.AtPause z.before := by
  intro z hz hp
  have hfill := inv.endpoint.refined.machine.scrub.terminal (.inr ⟨z, hz, hp⟩)
  have h0 := saved 0 (by decide)
  rw [hslot, hcont] at h0
  have addrEq : (BitVec.ofNat 64 (Control.phaseSP - 8) + BitVec.ofNat 64 0).toNat = 0x4479c8 := by decide
  rw [addrEq] at h0
  have hlo : ByteScrub.terminal.dst.toNat ≤ 0x4479c8 := by
    simp [ByteScrub.dst]
  have hhi : 0x4479c8 < ByteScrub.terminal.dst.toNat + ByteScrub.terminal.count := by
    simp [ByteScrub.dst, ByteScrub.count]
  have hzero := hfill 0x4479c8 hlo hhi
  rw [hzero] at h0
  have hne : (0 : UInt8) ≠ UInt8.ofNat ((0x4036e0 : BitVec 64).toNat >>> (8 * 0)) := by decide
  exact hne (Option.some.inj h0)

private theorem memLoad_of_slotSaved {s : KernelState} {f : CallFrame}
    (cur : s.external.current = some pid1) (hslot : f.slot = BitVec.ofNat 64 (Control.phaseSP - 8))
    (hcont : f.continuation = 0x4036e0) (saved : SlotSaved s f) :
    (memLoad s.external (BitVec.ofNat 64 (Control.phaseSP - 8)) 64).toNat < LinuxUserProofs.Memory.userLimit := by
  have eq : memLoad s.external (BitVec.ofNat 64 (Control.phaseSP - 8)) 64 = 0x4036e0 := by
    rw [← hslot, ← hcont]
    apply memLoad_eq_of_memByte (by decide)
    intro j hj
    have read := saved j hj
    let addr : Nat := (f.slot + BitVec.ofNat 64 j).toNat
    change Control.gateByte s addr = _ at read
    unfold Control.gateByte at read
    cases task : s.external.task? pid1 with
    | none => simp [task] at read
    | some t =>
      cases vm : s.external.space? t.space with
      | none => simp [task, vm] at read
      | some sp =>
        have chosen : LinuxUserProofs.Memory.space s.external = sp := by
          simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, cur, task, vm]
        simp only [task, vm, Option.bind_eq_bind, Option.bind_some] at read
        cases user : AddressSpace.isUserAddress addr with
        | false => simp [user] at read
        | true =>
          have bound : addr < 2 ^ 47 - BackingStore.pageSize := of_decide_eq_true user
          rw [memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; change addr < _; omega), chosen]
          simp only [user, ↓reduceIte] at read
          unfold AddressSpace.readByte? at read
          unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location
          change (match (sp.resolve addr).map (fun x => (x.2.1, x.2.2)) with
            | some (page, offset) => s.external.backing.read page offset
            | none => 0) = _
          cases res : sp.resolve addr with
          | none => simp [res] at read
          | some loc =>
            rcases loc with ⟨m, p, o⟩
            simp only [res, bind, Option.bind] at read
            split at read
            · exact Option.some.inj read
            · cases read
  rw [eq]; decide

/-! ## Generic x86 step helpers for Stage 1 and Stage 4 -/

private theorem code_in_text (pc : BitVec 64) (bytes : List UInt8)
    (hbytes : chunkedRead Img.textSection.bytes (pc.toNat - 0x400000) bytes.length = bytes)
    (hlen : bytes.length ≤ Img.textSection.bytes.chunkSize)
    (hbounds : (pc.toNat - 0x400000) + bytes.length ≤ Img.textSection.bytes.size)
    (hplace : Img.textSection.address + BitVec.ofNat 64 (pc.toNat - 0x400000) = pc) :
    ∀ x ∈ codeRange pc bytes, x ∈ Img.code :=
  Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) (pc.toNat - 0x400000) bytes.length hbytes hlen hbounds hplace

private theorem reg_step_exact {h s w i u es} (inv : Invariant installed h s w)
    (solo : Solo pid1 s) (pc : BitVec 64) (bytes : List UInt8)
    {eff : KernelState → X86Proofs.Effect}
    (atPC : s.RIP = pc)
    (hlo : 0x400000 ≤ pc.toNat) (hhi : pc.toNat < 0x407000)
    (hsingle : pc.toNat ∉ ReleasePC.repeatString)
    (hbytes : chunkedRead Img.textSection.bytes (pc.toNat - 0x400000) bytes.length = bytes)
    (hlen : bytes.length ≤ Img.textSection.bytes.chunkSize) (hshort : bytes.length < 2 ^ 32)
    (hbounds : (pc.toNat - 0x400000) + bytes.length ≤ Img.textSection.bytes.size)
    (hplace : Img.textSection.address + BitVec.ofNat 64 (pc.toNat - 0x400000) = pc)
    (hfree : refusalFree bytes = true)
    (hstep : ∀ [X86.Machine.Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData],
      StepEffect (σ := KernelData) (fun st => st.RIP = pc) (codeRange pc bytes) eff)
    (hexact : ∀ [X86.Machine.Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData],
      StepExact (σ := KernelData) (fun st => st.RIP = pc) (codeRange pc bytes) eff)
    (hnoMem : ∀ st, (applyWrites s (eff st).writes).external = s.external)
    (run : Engine.step P s (.run i) = .next u es) :
    (eff (attemptState s i.bits)).Holds s u ∧ u.external = s.external ∧ es = [] := by
  have active := selected_of_solo solo
  let m := inv.endpoint.refined.machine
  obtain ⟨task, live, _⟩ := m.user active
  have gate := m.gateAt active (atPC ▸ hlo) (atPC ▸ hhi)
  have code := m.fetch active (code_in_text pc bytes hbytes hlen hbounds hplace)
  obtain ⟨codeAt, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from atPC ▸ code)
    (refusalFree_ne_nil hfree) hshort
  have notRef := refusal_of_codeAt s bytes hfree codeAt low
  obtain ⟨v, ran, _, holds, ext⟩ := engineStep_of_stepExact s pid1 task i live
    (gate.ready (atPC ▸ hsingle) i)
    (StepEffectAt.of_model hstep i.tsc i.pageFaultPresent)
    (StepExactAt.of_model hexact i.tsc i.pageFaultPresent)
    code atPC notRef
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (run.symm.trans ran)
  exact ⟨holds, ext.trans (hnoMem _), rfl⟩

private theorem reg_step_solo {h s w i u es} (inv : Invariant installed h s w)
    (solo : Solo pid1 s) (pc nextPC : BitVec 64) (bytes : List UInt8)
    {eff : KernelState → X86Proofs.Effect}
    (atPC : s.RIP = pc)
    (hlo : 0x400000 ≤ pc.toNat) (hhi : pc.toNat < 0x407000)
    (hsingle : pc.toNat ∉ ReleasePC.repeatString)
    (hbytes : chunkedRead Img.textSection.bytes (pc.toNat - 0x400000) bytes.length = bytes)
    (hlen : bytes.length ≤ Img.textSection.bytes.chunkSize) (hshort : bytes.length < 2 ^ 32)
    (hbounds : (pc.toNat - 0x400000) + bytes.length ≤ Img.textSection.bytes.size)
    (hplace : Img.textSection.address + BitVec.ofNat 64 (pc.toNat - 0x400000) = pc)
    (hfree : refusalFree bytes = true)
    (hstep : ∀ [X86.Machine.Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData],
      StepEffect (σ := KernelData) (fun st => st.RIP = pc) (codeRange pc bytes) eff)
    (hrip : ∀ st, (eff st).rip = nextPC)
    (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ u.RIP = nextPC := by
  have active := selected_of_solo solo
  let m := inv.endpoint.refined.machine
  obtain ⟨task, live, _⟩ := m.user active
  have gate := m.gateAt active (atPC ▸ hlo) (atPC ▸ hhi)
  have code := m.fetch active (code_in_text pc bytes hbytes hlen hbounds hplace)
  obtain ⟨codeAt, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from atPC ▸ code)
    (refusalFree_ne_nil hfree) hshort
  have notRef := refusal_of_codeAt s bytes hfree codeAt low
  obtain ⟨v, ran, _, holds⟩ := engineStep_of_stepEffect s pid1 task i live
    (gate.ready (atPC ▸ hsingle) i)
    (StepEffectAt.of_model hstep i.tsc i.pageFaultPresent)
    code atPC notRef
  obtain ⟨rfl, _⟩ := Step.Result.next.inj (run.symm.trans ran)
  exact ⟨solo.of_tables (kernelTables_of_effect holds), holds.rip.trans (hrip _)⟩

private theorem mem_step_solo {h s w i u es} (inv : Invariant installed h s w)
    (solo : Solo pid1 s) (pc nextPC : BitVec 64) (bytes : List UInt8)
    {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect}
    (atPC : s.RIP = pc)
    (hlo : 0x400000 ≤ pc.toNat) (hhi : pc.toNat < 0x407000)
    (hsingle : pc.toNat ∉ ReleasePC.repeatString)
    (hbytes : chunkedRead Img.textSection.bytes (pc.toNat - 0x400000) bytes.length = bytes)
    (hlen : bytes.length ≤ Img.textSection.bytes.chunkSize) (hshort : bytes.length < 2 ^ 32)
    (hbounds : (pc.toNat - 0x400000) + bytes.length ≤ Img.textSection.bytes.size)
    (hplace : Img.textSection.address + BitVec.ofNat 64 (pc.toNat - 0x400000) = pc)
    (hfree : refusalFree bytes = true)
    (hstep : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (hpre : Control.GateInstruction s → pre (attemptState s i.bits))
    (hrip : ∀ st, (eff st).rip = nextPC)
    (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ u.RIP = nextPC := by
  have active := selected_of_solo solo
  let m := inv.endpoint.refined.machine
  obtain ⟨task, live, _⟩ := m.user active
  have gate := m.gateAt active (atPC ▸ hlo) (atPC ▸ hhi)
  have code := m.fetch active (code_in_text pc bytes hbytes hlen hbounds hplace)
  obtain ⟨codeAt, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from atPC ▸ code)
    (refusalFree_ne_nil hfree) hshort
  have notRef := refusal_of_codeAt s bytes hfree codeAt low
  obtain ⟨v, ran, _, holds⟩ := engineStep_of_stepEffect s pid1 task i live
    (gate.ready (atPC ▸ hsingle) i) hstep code (hpre gate) notRef
  obtain ⟨rfl, _⟩ := Step.Result.next.inj (run.symm.trans ran)
  exact ⟨solo.of_tables (kernelTables_of_effect holds), holds.rip.trans (hrip _)⟩

/-! ## Stage 1: `clock_gettime` wrapper (`0x400310..0x400328`) -/

private structure WrapperArgs (s : KernelState) : Prop where
  atPC : s.RIP ∈ ([0x400310, 0x400313, 0x400318, 0x40031a, 0x40031d, 0x400320, 0x400323, 0x400328] : List (BitVec 64))
  rdi0 : s.RIP = 0x400310 → s.regValue .rdi = 0x447bb0
  rsi : s.RIP ≠ 0x400310 → s.regValue .rsi = 0x447bb0
  rdi1 : s.RIP ∈ ([0x400318, 0x40031a, 0x40031d, 0x400320, 0x400323, 0x400328] : List (BitVec 64)) →
    s.regValue .rdi = 1
  rax : s.RIP = 0x400328 → s.regValue .rax = 228

private theorem wrapper_args_of_sameView {s u} (view : SameProcessView s u) (h : WrapperArgs s) :
    WrapperArgs u := by
  have rip : u.RIP = s.RIP := congrArg (·.RIP) view.cpu
  have reg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (·.regValue r) view.cpu
  exact ⟨rip ▸ h.atPC, fun eq => (reg .rdi).trans (h.rdi0 (rip.symm.trans eq)),
    fun ne => (reg .rsi).trans (h.rsi (fun eq => ne (rip.trans eq))),
    fun mem => (reg .rdi).trans (h.rdi1 (rip ▸ mem)),
    fun eq => (reg .rax).trans (h.rax (rip.symm.trans eq))⟩

private theorem wrapper_step_non_syscall {h s w i u es} (inv : Invariant installed h s w)
    (solo : Solo pid1 s) (args : WrapperArgs s) (notSys : s.RIP ≠ 0x400328)
    (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ WrapperArgs u ∧ stackPtr u = stackPtr s ∧ u.external = s.external ∧ es = [] := by
  have hmem := args.atPC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x400310: 48 89 fe (mov %rdi, %rsi)
    obtain ⟨holds, ext, rfl⟩ := reg_step_exact inv solo 0x400310 [0x48, 0x89, 0xfe] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact mov_r64_r64_effect_step 0x400310 0x48 0xfe (by decide) (by decide))
      (by intros; exact mov_r64_r64_effect_exact 0x400310 0x48 0xfe (by decide) (by decide))
      (fun _ => rfl) run
    have urip : u.RIP = 0x400313 := holds.rip
    have ursi : u.regValue .rsi = 0x447bb0 := by
      have hw : u.GPR[gprIndex 6] = s.GPR[gprIndex 7] := holds.writes
      exact hw.trans (args.rdi0 hpc)
    have ursp : stackPtr u = stackPtr s :=
      holds.agrees.agree (.reg 4) (by simp [movR64R64Effect, Effect.components]; decide) rfl
    refine ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [urip]; decide, fun h => (by rw [urip] at h; cases h), fun _ => ursi,
       fun h => (by rw [urip] at h; simp at h), fun h => (by rw [urip] at h; cases h)⟩,
      ursp, ext, rfl⟩
  · -- 0x400313: bf 01 00 00 00 (mov $1, %edi)
    obtain ⟨holds, ext, rfl⟩ := reg_step_exact inv solo 0x400313 [0xbf, 0x01, 0x00, 0x00, 0x00] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact mov_r32_imm32_effect_step 0x400313 0xbf (by decide) 1)
      (by intros; exact mov_r32_imm32_effect_exact 0x400313 0xbf (by decide) 1)
      (fun _ => rfl) run
    have urip : u.RIP = 0x400318 := holds.rip
    have urdi : u.regValue .rdi = 1 := holds.writes
    have ursi : u.regValue .rsi = 0x447bb0 :=
      Eq.trans (holds.agrees.agree (.reg 6) (by simp [movR32Imm32Effect, Effect.components]; decide) rfl)
        (args.rsi (by rw [hpc]; decide))
    have ursp : stackPtr u = stackPtr s :=
      holds.agrees.agree (.reg 4) (by simp [movR32Imm32Effect, Effect.components]; decide) rfl
    refine ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [urip]; decide, fun h => (by rw [urip] at h; cases h), fun _ => ursi,
       fun _ => urdi, fun h => (by rw [urip] at h; cases h)⟩,
      ursp, ext, rfl⟩
  · -- 0x400318: 31 d2 (xor %edx, %edx)
    obtain ⟨holds, ext, rfl⟩ := reg_step_exact inv solo 0x400318 [0x31, 0xd2] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact xor_r32_r32_effect_step 0x400318 0xd2 (by decide))
      (by intros; exact xor_r32_r32_effect_exact 0x400318 0xd2 (by decide))
      (fun _ => rfl) run
    have urip : u.RIP = 0x40031a := holds.rip
    have ursi : u.regValue .rsi = 0x447bb0 :=
      Eq.trans (holds.agrees.agree (.reg 6) (by simp [xorR32R32Effect, Effect.components]; decide) rfl)
        (args.rsi (by rw [hpc]; decide))
    have urdi : u.regValue .rdi = 1 :=
      Eq.trans (holds.agrees.agree (.reg 7) (by simp [xorR32R32Effect, Effect.components]; decide) rfl)
        (args.rdi1 (by rw [hpc]; decide))
    have ursp : stackPtr u = stackPtr s :=
      holds.agrees.agree (.reg 4) (by simp [xorR32R32Effect, Effect.components]; decide) rfl
    refine ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [urip]; decide, fun h => (by rw [urip] at h; cases h), fun _ => ursi,
       fun _ => urdi, fun h => (by rw [urip] at h; cases h)⟩,
      ursp, ext, rfl⟩
  · -- 0x40031a: 45 31 d2 (xor %r10d, %r10d)
    obtain ⟨holds, ext, rfl⟩ := reg_step_exact inv solo 0x40031a [0x45, 0x31, 0xd2] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact xor_r32_r32_rex_effect_step 0x40031a 0x45 0xd2 (by decide) (by decide))
      (by intros; exact xor_r32_r32_rex_effect_exact 0x40031a 0x45 0xd2 (by decide) (by decide))
      (fun _ => rfl) run
    have urip : u.RIP = 0x40031d := holds.rip
    have ursi : u.regValue .rsi = 0x447bb0 :=
      Eq.trans (holds.agrees.agree (.reg 6) (by simp [xorR32R32Effect, Effect.components]; decide) rfl)
        (args.rsi (by rw [hpc]; decide))
    have urdi : u.regValue .rdi = 1 :=
      Eq.trans (holds.agrees.agree (.reg 7) (by simp [xorR32R32Effect, Effect.components]; decide) rfl)
        (args.rdi1 (by rw [hpc]; decide))
    have ursp : stackPtr u = stackPtr s :=
      holds.agrees.agree (.reg 4) (by simp [xorR32R32Effect, Effect.components]; decide) rfl
    refine ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [urip]; decide, fun h => (by rw [urip] at h; cases h), fun _ => ursi,
       fun _ => urdi, fun h => (by rw [urip] at h; cases h)⟩,
      ursp, ext, rfl⟩
  · -- 0x40031d: 45 31 c0 (xor %r8d, %r8d)
    obtain ⟨holds, ext, rfl⟩ := reg_step_exact inv solo 0x40031d [0x45, 0x31, 0xc0] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact xor_r32_r32_rex_effect_step 0x40031d 0x45 0xc0 (by decide) (by decide))
      (by intros; exact xor_r32_r32_rex_effect_exact 0x40031d 0x45 0xc0 (by decide) (by decide))
      (fun _ => rfl) run
    have urip : u.RIP = 0x400320 := holds.rip
    have ursi : u.regValue .rsi = 0x447bb0 :=
      Eq.trans (holds.agrees.agree (.reg 6) (by simp [xorR32R32Effect, Effect.components]; decide) rfl)
        (args.rsi (by rw [hpc]; decide))
    have urdi : u.regValue .rdi = 1 :=
      Eq.trans (holds.agrees.agree (.reg 7) (by simp [xorR32R32Effect, Effect.components]; decide) rfl)
        (args.rdi1 (by rw [hpc]; decide))
    have ursp : stackPtr u = stackPtr s :=
      holds.agrees.agree (.reg 4) (by simp [xorR32R32Effect, Effect.components]; decide) rfl
    refine ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [urip]; decide, fun h => (by rw [urip] at h; cases h), fun _ => ursi,
       fun _ => urdi, fun h => (by rw [urip] at h; cases h)⟩,
      ursp, ext, rfl⟩
  · -- 0x400320: 45 31 c9 (xor %r9d, %r9d)
    obtain ⟨holds, ext, rfl⟩ := reg_step_exact inv solo 0x400320 [0x45, 0x31, 0xc9] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact xor_r32_r32_rex_effect_step 0x400320 0x45 0xc9 (by decide) (by decide))
      (by intros; exact xor_r32_r32_rex_effect_exact 0x400320 0x45 0xc9 (by decide) (by decide))
      (fun _ => rfl) run
    have urip : u.RIP = 0x400323 := holds.rip
    have ursi : u.regValue .rsi = 0x447bb0 :=
      Eq.trans (holds.agrees.agree (.reg 6) (by simp [xorR32R32Effect, Effect.components]; decide) rfl)
        (args.rsi (by rw [hpc]; decide))
    have urdi : u.regValue .rdi = 1 :=
      Eq.trans (holds.agrees.agree (.reg 7) (by simp [xorR32R32Effect, Effect.components]; decide) rfl)
        (args.rdi1 (by rw [hpc]; decide))
    have ursp : stackPtr u = stackPtr s :=
      holds.agrees.agree (.reg 4) (by simp [xorR32R32Effect, Effect.components]; decide) rfl
    refine ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [urip]; decide, fun h => (by rw [urip] at h; cases h), fun _ => ursi,
       fun _ => urdi, fun h => (by rw [urip] at h; cases h)⟩,
      ursp, ext, rfl⟩
  · -- 0x400323: b8 e4 00 00 00 (mov $0xe4, %eax)
    obtain ⟨holds, ext, rfl⟩ := reg_step_exact inv solo 0x400323 [0xb8, 0xe4, 0x00, 0x00, 0x00] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact mov_r32_imm32_effect_step 0x400323 0xb8 (by decide) 0xe4)
      (by intros; exact mov_r32_imm32_effect_exact 0x400323 0xb8 (by decide) 0xe4)
      (fun _ => rfl) run
    have urip : u.RIP = 0x400328 := holds.rip
    have urax : u.regValue .rax = 228 := holds.writes
    have ursi : u.regValue .rsi = 0x447bb0 :=
      Eq.trans (holds.agrees.agree (.reg 6) (by simp [movR32Imm32Effect, Effect.components]; decide) rfl)
        (args.rsi (by rw [hpc]; decide))
    have urdi : u.regValue .rdi = 1 :=
      Eq.trans (holds.agrees.agree (.reg 7) (by simp [movR32Imm32Effect, Effect.components]; decide) rfl)
        (args.rdi1 (by rw [hpc]; decide))
    have ursp : stackPtr u = stackPtr s :=
      holds.agrees.agree (.reg 4) (by simp [movR32Imm32Effect, Effect.components]; decide) rfl
    refine ⟨solo.of_tables (by unfold KernelTables; rw [ext]),
      ⟨by rw [urip]; decide, fun h => (by rw [urip] at h; cases h), fun _ => ursi,
       fun _ => urdi, fun _ => urax⟩,
      ursp, ext, rfl⟩
  · exact (notSys hpc).elim

/-! ## Stage 4: post-clock instructions (`0x4036e0..0x40379f`) -/

private def postClockPCs : List (BitVec 64) :=
  [0x4036e0, 0x4036e3, 0x4036e9, 0x4036f1, 0x4036f4, 0x4036fa, 0x403702, 0x403709,
   0x40370f, 0x403716, 0x40371c, 0x40371f, 0x403725, 0x40372c, 0x403732, 0x403735,
   0x40373b, 0x403745, 0x403748, 0x40374b, 0x403752, 0x403758, 0x40375b, 0x403761,
   0x403764, 0x40376b, 0x40376e, 0x403772, 0x403776, 0x403779, 0x403780, 0x403783,
   0x403786, 0x403789, 0x40378c, 0x403794, 0x40379c, 0x40379f]

private theorem enterSite_cleanup {u : KernelState} (sel : Control.selected u) (rip : u.RIP = 0x40398d) :
    enterSite u = some .cleanup := by
  simp [enterSite, sel.1, sel.2, rip]

private theorem enterSite_noChild {u : KernelState} (sel : Control.selected u) (rip : u.RIP = 0x403a61) :
    enterSite u = some .launch := by
  simp [enterSite, sel.1, sel.2, rip]

private theorem enterSite_fork {u : KernelState} (sel : Control.selected u) (rip : u.RIP = 0x4037a5) :
    enterSite u = some .launch := by
  simp [enterSite, sel.1, sel.2, rip]

private theorem postClock_jump_step {h s w i u es} (inv : Invariant installed h s w)
    (solo : Solo pid1 s) (j : Fin 9) (pc : s.RIP = clockJump j)
    (run : Engine.step P s (.run i) = .next u es) (noMark : enterSite u = none) :
    Solo pid1 u ∧ u.RIP ∈ postClockPCs := by
  obtain ⟨v, ran, ext, rip⟩ := clock_jump_frame inv (selected_of_solo solo) j pc i
  obtain ⟨rfl, _⟩ := Step.Result.next.inj (run.symm.trans ran)
  have su : Solo pid1 u := solo.of_tables (by unfold KernelTables; rw [ext])
  by_cases cond : condHolds (clockCC j) (StatusFlags.ofRFLAGS s.RFLAGS) = true
  · simp only [cond, ite_true] at rip
    have hmark := enterSite_cleanup (selected_of_solo su) rip
    rw [noMark] at hmark; cases hmark
  · simp only [cond, Bool.false_eq_true, ite_false] at rip
    have hmem : ∀ k : Fin 9, clockJump k + 6 ∈ postClockPCs := by decide +kernel
    exact ⟨su, rip ▸ hmem j⟩

private theorem postClock_run_step {h s w i u es} (inv : Invariant installed h s w)
    (solo : Solo pid1 s) (atPost : s.RIP ∈ postClockPCs)
    (run : Engine.step P s (.run i) = .next u es) (noMark : enterSite u = none) :
    Solo pid1 u ∧ u.RIP ∈ postClockPCs := by
  simp only [postClockPCs, List.mem_cons, List.not_mem_nil, or_false] at atPost
  rcases atPost with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc |
    hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc |
    hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc |
    hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x4036e0: 48 85 c0 (test %rax, %rax)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x4036e0 0x4036e3 [0x48, 0x85, 0xc0] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact test_r64_r64_effect_step 0x4036e0 0x48 0xc0 (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · exact postClock_jump_step inv solo ⟨0, by decide⟩ hpc run noMark
  · -- 0x4036e9: 48 8b 84 24 e0 01 00 00 (mov 0x1e0(%rsp), %rax)
    obtain ⟨su, rip⟩ := mem_step_solo inv solo 0x4036e9 0x4036f1
      [0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (StepEffectAt.of_models (fun _ => mov_r64_m64_effect_step_data 0x4036e9 0x48 (by decide) 0
        (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) i.tsc i.pageFaultPresent)
      (fun _ tsc pf => by
        letI : X86.Machine.Bindings := Platform.Profile.bindings tsc
        letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
        letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
        letI := memoryModel tsc pf
        letI := dataModel tsc pf
        have active := selected_of_solo solo
        have hsp := (inv.endpoint.refined.machine.dispatcher.clockRegisters
          (Control.activeContext active.1 active.2)
          (.inl (by change 0x4036d3 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x403761; rw [hpc]; decide))).2
        have rspEq : s.regValue .rsp = 0x4479d0 := BitVec.eq_of_toNat_eq hsp
        have addrEq : AddrMode.addr (.sib 4 none 0 (.d32 0x1e0)) (attemptState s i.bits)
            (0x4036e9 + BitVec.ofNat 64 (movLoadLen (.sib 4 none 0 (.d32 0x1e0)))) = 0x447bb0 := by
          change s.regValue .rsp + BitVec.signExtend 64 (0x1e0 : BitVec 32) = 0x447bb0
          rw [rspEq]; decide
        have hread := bss_readable inv active.1 0x447bb0 8 (by decide) (by decide)
        exact ⟨hpc, ⟨by rw [addrEq, memoryLimit_memoryModel]; decide, by rw [addrEq]; exact hread.2⟩⟩)
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x4036f1: 48 85 c0 (test %rax, %rax)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x4036f1 0x4036f4 [0x48, 0x85, 0xc0] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact test_r64_r64_effect_step 0x4036f1 0x48 0xc0 (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · exact postClock_jump_step inv solo ⟨1, by decide⟩ hpc run noMark
  · -- 0x4036fa: 48 8b 8c 24 e8 01 00 00 (mov 0x1e8(%rsp), %rcx)
    obtain ⟨su, rip⟩ := mem_step_solo inv solo 0x4036fa 0x403702
      [0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x01, 0x00, 0x00] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (StepEffectAt.of_models (fun _ => mov_r64_m64_effect_step_data 0x4036fa 0x48 (by decide) 1
        (.sib 4 none 0 (.d32 0x1e8)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) i.tsc i.pageFaultPresent)
      (fun _ tsc pf => by
        letI : X86.Machine.Bindings := Platform.Profile.bindings tsc
        letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
        letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
        letI := memoryModel tsc pf
        letI := dataModel tsc pf
        have active := selected_of_solo solo
        have hsp := (inv.endpoint.refined.machine.dispatcher.clockRegisters
          (Control.activeContext active.1 active.2)
          (.inl (by change 0x4036d3 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x403761; rw [hpc]; decide))).2
        have rspEq : s.regValue .rsp = 0x4479d0 := BitVec.eq_of_toNat_eq hsp
        have addrEq : AddrMode.addr (.sib 4 none 0 (.d32 0x1e8)) (attemptState s i.bits)
            (0x4036fa + BitVec.ofNat 64 (movLoadLen (.sib 4 none 0 (.d32 0x1e8)))) = 0x447bb8 := by
          change s.regValue .rsp + BitVec.signExtend 64 (0x1e8 : BitVec 32) = 0x447bb8
          rw [rspEq]; decide
        have hread := bss_readable inv active.1 0x447bb8 8 (by decide) (by decide)
        exact ⟨hpc, ⟨by rw [addrEq, memoryLimit_memoryModel]; decide, by rw [addrEq]; exact hread.2⟩⟩)
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x403702: 48 81 f9 ff c9 9a 3b (cmp $0x3b9ac9ff, %rcx)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403702 0x403709
      [0x48, 0x81, 0xf9, 0xff, 0xc9, 0x9a, 0x3b] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact cmp_r64_imm32_effect_step 0x403702 0x48 0xf9 0x3b9ac9ff (by decide) (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · exact postClock_jump_step inv solo ⟨2, by decide⟩ hpc run noMark
  · -- 0x40370f: 4c 69 e0 00 ca 9a 3b (imul $0x3b9aca00, %rax, %r12)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x40370f 0x403716
      [0x4c, 0x69, 0xe0, 0x00, 0xca, 0x9a, 0x3b] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact imul_r64_r64_imm32_effect_step 0x40370f 0x4c (by decide) 0xe0 (by decide) 0x3b9aca00)
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · exact postClock_jump_step inv solo ⟨3, by decide⟩ hpc run noMark
  · -- 0x40371c: 49 01 cc (add %rcx, %r12)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x40371c 0x40371f [0x49, 0x01, 0xcc] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact add_r64_r64_effect_step 0x40371c 0x49 0xcc (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · exact postClock_jump_step inv solo ⟨4, by decide⟩ hpc run noMark
  · -- 0x403725: 49 69 cf 40 42 0f 00 (imul $0xf4240, %r15, %rcx)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403725 0x40372c
      [0x49, 0x69, 0xcf, 0x40, 0x42, 0x0f, 0x00] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact imul_r64_r64_imm32_effect_step 0x403725 0x49 (by decide) 0xcf (by decide) 0xf4240)
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · exact postClock_jump_step inv solo ⟨5, by decide⟩ hpc run noMark
  · -- 0x403732: 4c 01 e1 (add %r12, %rcx)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403732 0x403735 [0x4c, 0x01, 0xe1] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact add_r64_r64_effect_step 0x403732 0x4c 0xe1 (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · exact postClock_jump_step inv solo ⟨6, by decide⟩ hpc run noMark
  · -- 0x40373b: 48 bf b3 94 d6 26 e8 0b 2e 11 (movabs $0x112e0be826d694b3, %rdi)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x40373b 0x403745
      [0x48, 0xbf, 0xb3, 0x94, 0xd6, 0x26, 0xe8, 0x0b, 0x2e, 0x11] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact mov_r64_imm64_effect_step 0x40373b 0x48 0xbf (by decide) (by decide) 0x112e0be826d694b3)
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x403745: 48 89 c8 (mov %rcx, %rax)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403745 0x403748 [0x48, 0x89, 0xc8] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact mov_r64_r64_effect_step 0x403745 0x48 0xc8 (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x403748: 48 f7 ef (imul %rdi)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403748 0x40374b [0x48, 0xf7, 0xef] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact imul_r64_effect_step 0x403748 0x48 0xef (by decide) (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x40374b: 48 69 c5 40 42 0f 00 (imul $0xf4240, %rbp, %rax)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x40374b 0x403752
      [0x48, 0x69, 0xc5, 0x40, 0x42, 0x0f, 0x00] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact imul_r64_r64_imm32_effect_step 0x40374b 0x48 (by decide) 0xc5 (by decide) 0xf4240)
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · exact postClock_jump_step inv solo ⟨7, by decide⟩ hpc run noMark
  · -- 0x403758: 49 01 c4 (add %rax, %r12)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403758 0x40375b [0x49, 0x01, 0xc4] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact add_r64_r64_effect_step 0x403758 0x49 0xc4 (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · exact postClock_jump_step inv solo ⟨8, by decide⟩ hpc run noMark
  · -- 0x403761: 48 89 d6 (mov %rdx, %rsi)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403761 0x403764 [0x48, 0x89, 0xd6] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact mov_r64_r64_effect_step 0x403761 0x48 0xd6 (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x403764: 4c 8d bb b1 30 10 00 (lea 0x1030b1(%rbx), %r15)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403764 0x40376b
      [0x4c, 0x8d, 0xbb, 0xb1, 0x30, 0x10, 0x00] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact lea_r64_effect_step 0x403764 0x4c (by decide) 7 (.base 3 (.d32 0x1030b1)) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x40376b: 48 89 d0 (mov %rdx, %rax)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x40376b 0x40376e [0x48, 0x89, 0xd0] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact mov_r64_r64_effect_step 0x40376b 0x48 0xd0 (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x40376e: 48 c1 e8 3f (shr $0x3f, %rax)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x40376e 0x403772 [0x48, 0xc1, 0xe8, 0x3f] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact shr_r64_imm8_effect_step 0x40376e 0x48 0xe8 0x3f (by decide) (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x403772: 48 c1 fe 1a (sar $0x1a, %rsi)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403772 0x403776 [0x48, 0xc1, 0xfe, 0x1a] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact sar_r64_imm8_effect_step 0x403772 0x48 0xfe 0x1a (by decide) (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x403776: 48 01 c6 (add %rax, %rsi)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403776 0x403779 [0x48, 0x01, 0xc6] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact add_r64_r64_effect_step 0x403776 0x48 0xc6 (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x403779: 48 69 c6 00 ca 9a 3b (imul $0x3b9aca00, %rsi, %rax)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403779 0x403780
      [0x48, 0x69, 0xc6, 0x00, 0xca, 0x9a, 0x3b] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact imul_r64_r64_imm32_effect_step 0x403779 0x48 (by decide) 0xc6 (by decide) 0x3b9aca00)
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x403780: 48 29 c1 (sub %rax, %rcx)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403780 0x403783 [0x48, 0x29, 0xc1] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact sub_r64_r64_effect_step 0x403780 0x48 0xc1 (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x403783: 4c 89 e0 (mov %r12, %rax)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403783 0x403786 [0x4c, 0x89, 0xe0] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact mov_r64_r64_effect_step 0x403783 0x4c 0xe0 (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x403786: 48 f7 ef (imul %rdi)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403786 0x403789 [0x48, 0xf7, 0xef] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact imul_r64_effect_step 0x403786 0x48 0xef (by decide) (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x403789: 48 89 d5 (mov %rdx, %rbp)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x403789 0x40378c [0x48, 0x89, 0xd5] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact mov_r64_r64_effect_step 0x403789 0x48 0xd5 (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x40378c: 48 89 b4 24 60 01 00 00 (mov %rsi, 0x160(%rsp))
    obtain ⟨su, rip⟩ := mem_step_solo inv solo 0x40378c 0x403794
      [0x48, 0x89, 0xb4, 0x24, 0x60, 0x01, 0x00, 0x00] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (StepEffectAt.of_models (fun _ => mov_m64_r64_effect_step_data 0x40378c 0x48 (by decide) 6
        (.sib 4 none 0 (.d32 0x160)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) i.tsc i.pageFaultPresent)
      (fun gate => by
        have hloc : Control.locate 0x40378c = some ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 172, 1458, Img.Fn.f_4011a0.b172 Img.place_f_4011a0⟩ := by kernel_rfl
        have hg := gate.pre (hpc.symm ▸ hloc) i
        rw [hpc] at hg
        exact (hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1)
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x403794: 48 89 8c 24 68 01 00 00 (mov %rcx, 0x168(%rsp))
    obtain ⟨su, rip⟩ := mem_step_solo inv solo 0x403794 0x40379c
      [0x48, 0x89, 0x8c, 0x24, 0x68, 0x01, 0x00, 0x00] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (StepEffectAt.of_models (fun _ => mov_m64_r64_effect_step_data 0x403794 0x48 (by decide) 1
        (.sib 4 none 0 (.d32 0x168)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) i.tsc i.pageFaultPresent)
      (fun gate => by
        have hloc : Control.locate 0x403794 = some ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 172, 1459, Img.Fn.f_4011a0.b172 Img.place_f_4011a0⟩ := by kernel_rfl
        have hg := gate.pre (hpc.symm ▸ hloc) i
        rw [hpc] at hg
        exact (hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1)
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x40379c: 45 84 ed (test %r13b, %r13b)
    obtain ⟨su, rip⟩ := reg_step_solo inv solo 0x40379c 0x40379f [0x45, 0x84, 0xed] hpc
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by intros; exact test_r8_r8_rex_effect_step 0x40379c 0x45 0xed (by decide) (by decide))
      (fun _ => rfl) run
    exact ⟨su, rip ▸ by decide⟩
  · -- 0x40379f: 0f 85 bc 02 00 00 (jne 0x403a61 / fallthrough 0x4037a5)
    have active := selected_of_solo solo
    let m := inv.endpoint.refined.machine
    obtain ⟨task, live, _⟩ := m.user active
    have gate := m.gateAt active (hpc ▸ by decide) (hpc ▸ by decide)
    have code := m.fetch active (code_in_text 0x40379f [0x0f, 0x85, 0xbc, 0x02, 0x00, 0x00]
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel))
    obtain ⟨codeAt, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP [0x0f, 0x85, 0xbc, 0x02, 0x00, 0x00]) s from hpc ▸ code)
      (by decide) (by decide)
    have notRef := refusal_of_codeAt s [0x0f, 0x85, 0xbc, 0x02, 0x00, 0x00] (by decide +kernel) codeAt low
    letI : X86.Machine.Bindings := Platform.Profile.bindings i.tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel i.tsc i.pageFaultPresent
    letI := dataModel i.tsc i.pageFaultPresent
    have targetBound : (branchTarget 0x40379f 6 ((0x2bc : BitVec 32).signExtend 64)).toNat < memoryLimit KernelData := by
      decide +kernel
    obtain ⟨v, ran, _, holds⟩ := engineStep_of_stepEffect s pid1 task i live
      (gate.ready (hpc ▸ by decide) i)
      (jcc_rel32_effect_step (σ := KernelData) 0x40379f 5 0x2bc)
      code ⟨hpc, fun _ => targetBound⟩ notRef
    obtain ⟨rfl, _⟩ := Step.Result.next.inj (run.symm.trans ran)
    have su : Solo pid1 u := solo.of_tables (kernelTables_of_effect holds)
    have hrip : u.RIP = if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then 0x403a61 else 0x4037a5 := by
      simpa [jccEffect, branchEffect, branchTarget, attemptState] using holds.rip
    by_cases cond : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true
    · simp only [cond, ite_true] at hrip
      have hmark := enterSite_noChild (selected_of_solo su) hrip
      rw [noMark] at hmark; cases hmark
    · simp only [cond, Bool.false_eq_true, ite_false] at hrip
      have hmark := enterSite_fork (selected_of_solo su) hrip
      rw [noMark] at hmark; cases hmark

/-! ## Five-stage forward state machine inside `.deadlines` -/

private structure MonStarting (h : List Edge) (keys : Keys) (i : Nat) (q : Attempt) : Prop where
  phase : (monAt installed h).session.phase = .starting keys i
  active : (monAt installed h).active = some i
  attemptAt : (monAt installed h).attempts[i]? = some q
  pipesReady : q.setupFailed = false → q.pipes.size = 3 ∧ q.inputClosed = true
  noChild : q.child = none
  noReply : q.emittedReply = none
  notTruncated : (monAt installed h).truncateAttempted = false

private theorem monStarting_snoc_silent {h e keys i q}
    (st : MonStarting h keys i q) (noCall : e.call = none)
    (ns : installed.nsm.observe e = ([], []))
    (hv : (monAt installed (h ++ [e])).valid = true) :
    MonStarting (h ++ [e]) keys i q := by
  have heq := monAt_snoc_silent noCall ns hv
  exact ⟨by rw [heq]; exact st.phase, by rw [heq]; exact st.active,
    by rw [heq]; exact st.attemptAt, st.pipesReady, st.noChild, st.noReply,
    by rw [heq]; exact st.notTruncated⟩

private theorem pendingSyscall_of_parts {k : KernelData} {tid : Tid} {task : Task} {ent : SyscallEntry}
    (cur : k.current = some tid) (found : k.task? tid = some task) (phase : task.phase = .syscall ent) :
    ∃ call : KernelData.PendingSyscall k tid,
      k.pendingSyscall? tid = some call ∧ call.task = task ∧ call.entry = ent := by
  have hp : (k.task? tid).isSome = true := by rw [found]; rfl
  let ref : KernelData.TaskAt k tid := ⟨hp⟩
  have hrt : ref.task = task := Option.some.inj ((Option.get_mem hp).symm.trans found)
  have hpend : ref.task.phase.syscallEntry?.isSome = true := by rw [hrt, phase]; rfl
  let call : KernelData.PendingSyscall k tid := ⟨ref, cur, hpend⟩
  have hph : call.task.phase = .syscall ent := by
    change ref.task.phase = _; rw [hrt]; exact phase
  have hent : call.entry = ent := Task.Phase.syscall.inj
    ((Cleanup.phase_of_pending call).symm.trans hph)
  refine ⟨call, ?_, hrt, hent⟩
  simp only [KernelData.pendingSyscall?, KernelData.taskAt?, hp, ↓reduceDIte,
    Option.bind_eq_bind, Option.bind_some, cur, hpend, pure]

private theorem completed_ready {s r : KernelState} (src : ReadyToStepAt 0 true s)
    (cpu : VM.ProcessorReady r) (value : BitVec 64) (k : KernelData) :
    ReadyToStepAt 0 true (VM.returned r (Syscall.entryOf s) value k) := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := true)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel 0 true
  let ctx := (Syscall.entryOf s).complete value
  have flags : ctx.RFLAGS = BitVec.and s.RFLAGS (~~~(0x10000 : BitVec 64)) := by
    change (Syscall.entryOf s).returnPoint.rflags &&& _ = _
    rw [Syscall.entryOf_returnPoint]; rfl
  have valid : Machine.Profile.validSegments ctx = true := by
    have seg : Machine.Profile.validSegments (Machine.ThreadContext.capture s) = true := src.model.valid
    simp only [Machine.Profile.validSegments, Bool.and_eq_true, and_assoc] at seg ⊢
    obtain ⟨_, _, data, bases, _⟩ := seg
    rw [show ctx.CS = Machine.userCodeSegment from rfl, show ctx.SS = Machine.userStackSegment from rfl]
    exact ⟨by decide, by decide, data, bases, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  have tf : Prelude.RFLAGS.TrapFlagClear ctx.RFLAGS := by
    constructor; rw [flags, Syscall.tf_and_not_rf]; exact src.ready.tf.tf
  have rf : Prelude.RFLAGS.ResumeFlagClear ctx.RFLAGS := by
    constructor; rw [flags]; exact Syscall.rf_clear _
  have ac : ctx.RFLAGS.AC = 0 := by
    rw [flags, Syscall.ac_and_not_rf]; exact src.model.ac
  exact ⟨⟨flatCode64_of_validSegments _ valid, cpu.efer, cpu.cr4, cpu.debug, cpu.aet⟩,
    ⟨cpu.event, cpu.active, src.ready.sti, src.ready.movss, src.ready.singleStep,
      src.ready.taskSwitch, src.ready.breakpoint, src.ready.busLock, tf, rf, rfl, cpu.msr⟩,
    @DecoderFeatures.of_sameControls (Platform.Profile.bindings 0) KernelData r _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ cpu.features,
    ⟨valid, cpu.efer.lma, cpu.efer.lme, ac, cpu.cr0Value, cpu.cr4Value, rfl, cpu.debug.value, cpu.supported⟩⟩

private inductive DeadlinesStage (h : List Edge) (s : KernelState) : Prop where
  | atCall (keys i q)
      (solo : Solo pid1 s) (rip : s.RIP = 0x4036db) (rdi : s.regValue .rdi = 0x447bb0)
      (noNotify : ∀ t, s.external.task? pid1 = some t → t.rseqNotify = false)
      (mon : MonStarting h keys i q)
  | inWrapper (f : CallFrame) (keys i q)
      (solo : Solo pid1 s) (args : WrapperArgs s)
      (rsp : stackPtr s = BitVec.ofNat 64 (Control.phaseSP - 8))
      (fslot : f.slot = BitVec.ofNat 64 (Control.phaseSP - 8))
      (fcont : f.continuation = 0x4036e0) (saved : SlotSaved s f)
      (noNotify : ∀ t, s.external.task? pid1 = some t → t.rseqNotify = false)
      (mon : MonStarting h keys i q)
  | pendingClock (call : KernelData.PendingSyscall s.external pid1) (f : CallFrame) (keys i q)
      (pending : s.external.pendingSyscall? pid1 = some call)
      (nr : Engine.syscallNumber call.entry.context = 228)
      (arg1 : (Engine.syscallArguments call.entry.context).arg1 = 1)
      (arg2 : (Engine.syscallArguments call.entry.context).arg2 = 0x447bb0)
      (rip : call.entry.returnPoint.rip = 0x40032a)
      (rsp : (call.entry.context.get .rsp).toNat = Control.phaseSP - 8)
      (noNotify : call.task.rseqNotify = false)
      (setup : VM.SyscallSetup s)
      (ready : ∀ v k, ReadyToStepAt 0 true (VM.returned s call.entry v k))
      (fslot : f.slot = BitVec.ofNat 64 (Control.phaseSP - 8))
      (fcont : f.continuation = 0x4036e0) (saved : SlotSaved s f)
      (only : VM.OnlyTask s pid1) (zombies : VM.NoExternalZombie s.external)
      (mon : MonStarting h keys i q)
  | atRet (f : CallFrame)
      (solo : Solo pid1 s) (rip : s.RIP = 0x40032a)
      (rsp : stackPtr s = BitVec.ofNat 64 (Control.phaseSP - 8))
      (fslot : f.slot = BitVec.ofNat 64 (Control.phaseSP - 8))
      (fcont : f.continuation = 0x4036e0) (saved : SlotSaved s f)
  | postClock (solo : Solo pid1 s) (atPost : s.RIP ∈ postClockPCs)

private theorem deadlinesStage_step {h s w d u es}
    (inv : Invariant installed h s w) (stage : DeadlinesStage h s)
    (step : Engine.step P s d = .next u es)
    (hvNext : (monAt installed (h ++ [⟨s, d, u, es⟩])).valid = true)
    (noMark : enterSite u = none) :
    DeadlinesStage (h ++ [⟨s, d, u, es⟩]) u := by
  let e : Edge := ⟨s, d, u, es⟩
  cases stage with
  | atCall keys i q solo rip rdi noNotify mon =>
    by_cases hrun : ∃ j, d = .run j
    · obtain ⟨j, rfl⟩ := hrun
      have active := selected_of_solo solo
      have direct : gateCallLength s.RIP.toNat = some 5 := by rw [rip]; decide +kernel
      obtain ⟨row, listed, atPC, hlen⟩ := gateCallSite_of_length direct
      obtain ⟨urip, ursp, word, tables, stored⟩ := row.enter inv.endpoint.refined.machine active atPC step
      have su : Solo pid1 u := solo.of_tables tables
      have selU := selected_of_solo su
      have targetEq : u.RIP = 0x400310 := by
        have got := (direct_call_target inv.endpoint.refined.machine active direct step
          (target := u.RIP) ⟨_, Control.activeContext selU.1 selU.2, rfl⟩).2.2
        rw [rip] at got
        have enc : relativeBranchAt (0x4036db : BitVec 64).toNat = some 0x400310 := by decide +kernel
        exact Option.some.inj (got.symm.trans enc)
      have rdiU : u.regValue .rdi = 0x447bb0 :=
        (row.register inv.endpoint.refined.machine active atPC step 7 (by decide)).trans rdi
      have rspBefore : (s.regValue .rsp).toNat = Control.phaseSP := by
        have hreg := inv.endpoint.refined.machine.dispatcher.clockRegisters
          (Control.activeContext active.1 active.2)
          (.inl (by change 0x4036d3 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x403761; rw [rip]; decide))
        exact hreg.2
      have spBefore : stackPtr s = BitVec.ofNat 64 Control.phaseSP := BitVec.eq_of_toNat_eq rspBefore
      have pushEq : pushAddr s = BitVec.ofNat 64 (Control.phaseSP - 8) := by
        unfold pushAddr; rw [spBefore]; decide
      have lo : 0x408000 ≤ (pushAddr s).toNat := by rw [pushEq]; decide
      have hi : (pushAddr s).toNat + 8 ≤ 0x554728 := by rw [pushEq]; decide
      have savedU : SlotSaved u ⟨⟨s, .run j, u, []⟩, row.form.length⟩ :=
        pushed_slot_saved inv.endpoint.refined.machine active tables word lo hi
      have noNotifyU : ∀ t, u.external.task? pid1 = some t → t.rseqNotify = false := by
        intro t ht
        have ht' : s.external.task? pid1 = some t :=
          (tables.project (fun k => k.task? pid1) (fun _ _ => rfl)).symm.trans ht
        exact noNotify t ht'
      have nsmEq : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests :=
        tables.project (fun k : KernelData => k.drivers.nsmRequests) (fun _ _ => rfl)
      have monU := monStarting_snoc_silent mon rfl (nsm_silent nsmEq) hvNext
      exact .inWrapper ⟨⟨s, .run j, u, []⟩, row.form.length⟩ keys i q su
        ⟨by rw [targetEq]; decide, fun _ => rdiU, fun h => (h targetEq).elim,
         fun h => (by rw [targetEq] at h; simp at h), fun h => by rw [targetEq] at h; cases h⟩
        (ursp.trans pushEq) pushEq (by simp [CallFrame.continuation, rip, hlen]) savedU noNotifyU monU
    · obtain ⟨view, noCall, nsmEq⟩ := nonrun_solo_silent solo (fun j eq => hrun ⟨j, eq⟩) step
      have urip : u.RIP = 0x4036db := (congrArg (·.RIP) view.cpu).trans rip
      have urdi : u.regValue .rdi = 0x447bb0 := (congrArg (·.regValue .rdi) view.cpu).trans rdi
      have noNotifyU : ∀ t, u.external.task? pid1 = some t → t.rseqNotify = false := by
        intro t ht; exact noNotify t (by simpa only [KernelData.task?, view.tasks] using ht)
      exact .atCall keys i q (view.solo solo) urip urdi noNotifyU
        (monStarting_snoc_silent mon noCall (nsm_silent nsmEq) hvNext)
  | inWrapper f keys i q solo args rsp fslot fcont saved noNotify mon =>
    by_cases hrun : ∃ j, d = .run j
    · obtain ⟨j, rfl⟩ := hrun
      by_cases hsys : s.RIP = 0x400328
      · -- Issue SYSCALL at 0x400328
        have active := selected_of_solo solo
        let m := inv.endpoint.refined.machine
        obtain ⟨caller, _, _⟩ := m.user active
        have htask : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
        have huser : caller.task.phase = .user := by
          have hu : caller.task.phase.isUser = true := caller.user
          cases hp : caller.task.phase <;> simp [hp, Task.Phase.isUser] at hu ⊢
        have hsetup := m.syscall active
        have hgate := m.gateAt active (hsys ▸ by decide) (hsys ▸ by decide)
        have hready := hgate.ready (hsys ▸ by decide) j
        have hready0 : ReadyToStepAt 0 true s := hgate.ready (hsys ▸ by decide) ({} : StepInputs)
        have hcode := m.fetch active (code_in_text 0x400328 [0x0f, 0x05]
          (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel))
        obtain ⟨bytes, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP [0x0f, 0x05]) s from hsys ▸ hcode)
          (by decide) (by decide)
        have ran := Syscall.engineStep_syscall s pid1 caller.task j active.1 htask huser
          caller.spacePresent hready hsetup.lstar hsetup.sce bytes low
        obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
        let ent := Syscall.entryOf (attemptState s j.bits)
        let waiting : Task := {caller.task with phase := .syscall ent}
        let u' := Syscall.pending s pid1 caller.task j.bits
        have uCur : u'.external.current = some pid1 := active.1
        have uTask : u'.external.task? pid1 = some waiting := by
          simp [u', Syscall.pending, waiting, ent, Syscall.entryOf, task?_setTask]
        obtain ⟨call', uPend, hcallTask, hcallEnt⟩ := pendingSyscall_of_parts uCur uTask rfl
        have hnr : Engine.syscallNumber call'.entry.context = 228 := by
          rw [hcallEnt]
          change (((Syscall.afterSyscall (attemptState s j.bits)).GPR[0]).setWidth 32).setWidth 64 = 228
          have hrax := Syscall.afterSyscall_rax (attemptState s j.bits)
          have h228 : s.regValue .rax = 228 := args.rax hsys
          change (Syscall.afterSyscall (attemptState s j.bits)).GPR[0] = (attemptState s j.bits).GPR[0] at hrax
          rw [hrax]; change ((s.regValue .rax).setWidth 32).setWidth 64 = 228; rw [h228]; decide
        have hgpr : ∀ (n : Nat) (hn : n < Int.toNat 32), n ≠ 1 → n ≠ 11 →
            (Syscall.afterSyscall (attemptState s j.bits)).GPR[n]'hn = s.GPR[n]'hn := by
          intro n hn h1 h11
          rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
        have harg1 : (Engine.syscallArguments call'.entry.context).arg1 = 1 := by
          rw [hcallEnt]
          change (Syscall.afterSyscall (attemptState s j.bits)).GPR[7] = 1
          rw [hgpr 7 (by decide) (by decide) (by decide)]
          exact args.rdi1 (by rw [hsys]; decide)
        have harg2 : (Engine.syscallArguments call'.entry.context).arg2 = 0x447bb0 := by
          rw [hcallEnt]
          change (Syscall.afterSyscall (attemptState s j.bits)).GPR[6] = 0x447bb0
          rw [hgpr 6 (by decide) (by decide) (by decide)]
          exact args.rsi (by rw [hsys]; decide)
        have hret : call'.entry.returnPoint.rip = 0x40032a := by
          rw [hcallEnt]
          change (Syscall.entryOf (attemptState s j.bits)).returnPoint.rip = 0x40032a
          rw [Syscall.entryOf_returnPoint]; change s.RIP + 2 = 0x40032a; rw [hsys]; rfl
        have hrsp : (call'.entry.context.get .rsp).toNat = Control.phaseSP - 8 := by
          rw [hcallEnt]
          change ((Syscall.afterSyscall (attemptState s j.bits)).GPR[4]).toNat = Control.phaseSP - 8
          rw [hgpr 4 (by decide) (by decide) (by decide)]
          change (stackPtr s).toNat = Control.phaseSP - 8; rw [rsp]; decide
        have hnoNot : call'.task.rseqNotify = false := by
          rw [hcallTask]; exact noNotify caller.task htask
        have hsetupU : VM.SyscallSetup u' := ⟨hsetup.lstar, hsetup.sce⟩
        have hprocU : VM.ProcessorReady u' :=
          (VM.processorReady_afterSyscall (VM.ReadyToStepAt.processor hready0) j.bits).external _
        have hreadyU : ∀ v k, ReadyToStepAt 0 true (VM.returned u' call'.entry v k) := by
          intro v k
          rw [hcallEnt]
          exact completed_ready (hready0.attemptState j.bits) hprocU v k
        have hsavedU : SlotSaved u' f := by
          intro k hk
          have old := saved k hk
          unfold Control.gateByte at old ⊢
          simp only [htask, uTask, Option.bind_eq_bind, Option.bind_some] at old ⊢
          exact old
        have honlyU : VM.OnlyTask u' pid1 := by
          intro tid t ht
          by_cases eq : tid = pid1
          · exact eq
          · have ht' : s.external.task? tid = some t := by
              simpa [u', Syscall.pending, task?_setTask, Ne.symm eq] using ht
            exact solo.only tid t ht'
        have hzombU : VM.NoExternalZombie u'.external := solo.zombies
        have hmonU := monStarting_snoc_silent mon rfl (nsm_silent rfl) hvNext
        exact .pendingClock call' f keys i q uPend hnr harg1 harg2 hret hrsp hnoNot
          hsetupU hreadyU fslot fcont hsavedU honlyU hzombU hmonU
      · -- Register-only step in 0x400310..0x400323
        obtain ⟨su, argsU, rspU, ext, rfl⟩ := wrapper_step_non_syscall inv solo args hsys step
        have noNotifyU : ∀ t, u.external.task? pid1 = some t → t.rseqNotify = false := by
          intro t ht; exact noNotify t (ext ▸ ht)
        have hmonU := monStarting_snoc_silent mon rfl (nsm_silent (congrArg (fun k : KernelData => k.drivers.nsmRequests) ext)) hvNext
        exact .inWrapper f keys i q su argsU (rspU.trans rsp) fslot fcont
          (slotSaved_of_external_eq ext saved) noNotifyU hmonU
    · obtain ⟨view, noCall, nsmEq⟩ := nonrun_solo_silent solo (fun j eq => hrun ⟨j, eq⟩) step
      have rspU : stackPtr u = BitVec.ofNat 64 (Control.phaseSP - 8) :=
        (congrArg stackPtr view.cpu).trans rsp
      have noNotifyU : ∀ t, u.external.task? pid1 = some t → t.rseqNotify = false := by
        intro t ht; exact noNotify t (by simpa only [KernelData.task?, view.tasks] using ht)
      exact .inWrapper f keys i q (view.solo solo) (wrapper_args_of_sameView view args) rspU
        fslot fcont (slotSaved_of_sameView view saved) noNotifyU
        (monStarting_snoc_silent mon noCall (nsm_silent nsmEq) hvNext)
  | pendingClock call f keys i q pending nr arg1 arg2 rip rsp noNotify setup ready fslot fcont saved only zombies mon =>
    by_cases hrep : ∃ answers, d = .reply answers
    · obtain ⟨answers, rfl⟩ := hrep
      obtain ⟨space, v, t', bytes, b', vm, hv, lenLe, stored, uEq, rfl, _⟩ :=
        clock_reply_dispatch inv pending nr arg1 arg2 noNotify step
      have hExt : u.external = ({s.external with time := t', backing := b'} : KernelData).setTask pid1 {call.task with phase := .user} := by
        rw [uEq]; rfl
      have oldTask : s.external.task? pid1 = some call.task := Option.get_mem call.present
      have newTask : u.external.task? pid1 = some {call.task with phase := .user} := by
        rw [hExt, task?_setTask]; simp
      have uCur : u.external.current = some pid1 := by rw [hExt]; exact call.selected
      have honlyU : VM.OnlyTask u pid1 := by
        intro tid t ht
        by_cases eq : tid = pid1
        · exact eq
        · have ht' : s.external.task? tid = some t := by
            rw [hExt, task?_setTask, ite_eq_right (Ne.symm eq)] at ht
            exact ht
          exact only tid t ht'
      have hzombU : VM.NoExternalZombie u.external := zombies.of_processes (by rw [hExt]; rfl)
      have su : Solo pid1 u := ⟨uCur, ⟨{call.task with phase := .user}, newTask, rfl⟩, honlyU, hzombU⟩
      have uRip : u.RIP = 0x40032a := by
        rw [uEq]; change (call.entry.complete v).RIP = 0x40032a; exact rip
      have uRsp : stackPtr u = BitVec.ofNat 64 (Control.phaseSP - 8) := by
        apply BitVec.eq_of_toNat_eq
        rw [uEq]
        change ((call.entry.complete v).get .rsp).toNat = (BitVec.ofNat 64 (Control.phaseSP - 8)).toNat
        have eq : (call.entry.complete v).get .rsp = call.entry.context.get .rsp := by
          simp only [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set]
          rw [Vector.getElem_set_ne]; decide
        rw [eq, rsp]; decide
      have sep := inv.endpoint.refined.machine.separateBacking space vm
      have taskSp : call.task.space = ⟨0⟩ := inv.endpoint.refined.machine.images.taskSpace call.task oldTask
      have uSpace0 : u.external.space? ⟨0⟩ = some space := by
        simpa only [KernelData.space?, hExt, KernelData.setTask] using vm
      have savedU : SlotSaved u f := by
        intro k hk
        have old := saved k hk
        have addrEq : (f.slot + BitVec.ofNat 64 k).toNat = 0x4479c8 + k := by
          rw [fslot, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          unfold Control.phaseSP
          omega
        have huser : AddressSpace.isUserAddress (f.slot + BitVec.ofNat 64 k).toNat = true := by
          rw [addrEq]
          have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
          rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have away : ∀ j < bytes.length, (f.slot + BitVec.ofNat 64 k).toNat ≠ 0x447bb0 + j := by
          intro j hj; rw [addrEq]; omega
        have readEq := (writeBytes_frame_addr sep stored away).1
        have hBack : u.external.backing = b' := by rw [hExt]; rfl
        unfold Control.gateByte at old ⊢
        simp only [oldTask, newTask, taskSp, vm, uSpace0, Option.bind_eq_bind, Option.bind_some,
          huser, ↓reduceIte] at old ⊢
        rw [hBack]
        exact readEq.trans old
      exact .atRet f su uRip uRsp fslot fcont savedU
    · have oldTask : s.external.task? pid1 = some call.task := Option.get_mem call.present
      have oldPh : call.task.phase = .syscall call.entry := Cleanup.phase_of_pending call
      obtain ⟨view, noCall, nsmEq⟩ :=
        pending_nonreply_silent call.selected oldTask oldPh zombies (fun a eq => hrep ⟨a, eq⟩) step
      have uCur : u.external.current = some pid1 := view.current.trans call.selected
      have uTask : u.external.task? pid1 = some call.task := by
        simpa only [KernelData.task?, view.tasks] using oldTask
      obtain ⟨callU, uPend, hcallTask, hcallEnt⟩ := pendingSyscall_of_parts uCur uTask oldPh
      have setupU : VM.SyscallSetup u :=
        ⟨(congrArg (·.IA32_LSTAR) view.cpu).trans setup.lstar,
         (congrArg (·.IA32_EFER.SCE) view.cpu).trans setup.sce⟩
      have readyU : ∀ v k, ReadyToStepAt 0 true (VM.returned u callU.entry v k) := by
        intro v k
        rw [hcallEnt]
        have hu : u = {s with external := u.external} := by
          have hcpu := view.cpu; cases s; cases u; cases hcpu; rfl
        have hret : VM.returned u call.entry v k = VM.returned s call.entry v k := by
          rw [hu]; rfl
        rw [hret]; exact ready v k
      have onlyU : VM.OnlyTask u pid1 := fun tid t ht =>
        only tid t (by simpa only [KernelData.task?, view.tasks] using ht)
      have zombU : VM.NoExternalZombie u.external := zombies.of_processes view.processes
      have monU := monStarting_snoc_silent mon noCall (nsm_silent nsmEq) hvNext
      exact .pendingClock callU f keys i q uPend
        (by rw [hcallEnt]; exact nr) (by rw [hcallEnt]; exact arg1)
        (by rw [hcallEnt]; exact arg2) (by rw [hcallEnt]; exact rip)
        (by rw [hcallEnt]; exact rsp) (by rw [hcallTask]; exact noNotify)
        setupU readyU fslot fcont (slotSaved_of_sameView view saved) onlyU zombU monU
  | atRet f solo rip rsp fslot fcont saved =>
    by_cases hrun : ∃ j, d = .run j
    · obtain ⟨j, rfl⟩ := hrun
      have active := selected_of_solo solo
      obtain ⟨urip, _, ext⟩ := gate_ret_step inv.endpoint.refined.machine active
        (rip ▸ by decide) (rip ▸ by decide) (rip ▸ by decide) step
      have topEq : stackTop s = 0x4036e0 :=
        (saved.stackTop_eq active (rsp.trans fslot.symm)).trans fcont
      exact .postClock (solo.of_tables (by unfold KernelTables; rw [ext]))
        (by rw [urip, topEq]; decide)
    · obtain ⟨view, _, _⟩ := nonrun_solo_silent solo (fun j eq => hrun ⟨j, eq⟩) step
      exact .atRet f (view.solo solo) ((congrArg (·.RIP) view.cpu).trans rip)
        ((congrArg stackPtr view.cpu).trans rsp) fslot fcont (slotSaved_of_sameView view saved)
  | postClock solo atPost =>
    by_cases hrun : ∃ j, d = .run j
    · obtain ⟨j, rfl⟩ := hrun
      obtain ⟨su, nextPost⟩ := postClock_run_step inv solo atPost step noMark
      exact .postClock su nextPost
    · obtain ⟨view, _, _⟩ := nonrun_solo_silent solo (fun j eq => hrun ⟨j, eq⟩) step
      exact .postClock (view.solo solo) ((congrArg (·.RIP) view.cpu).symm ▸ atPost)

private theorem deadlinesStage_along {pre e0 after s w}
    (inv : Invariant installed (pre ++ e0 :: after) s w)
    (init : DeadlinesStage pre e0.before)
    (noAfter : ∀ q ∈ after, enterSite q.before = none)
    (noEnd : enterSite s = none) :
    DeadlinesStage (pre ++ e0 :: after) s := by
  have hvalidAll : (monAt installed (pre ++ e0 :: after)).valid = true := inv.endpoint.monitor
  have hstep0 : Engine.step P e0.before e0.decision = .next e0.after e0.events :=
    (last_segment (pre := pre) (e := e0) inv.reached).1
  obtain ⟨v0, src0⟩ := inv.prefix pre.length e0 (by simp)
  have inv0 : Invariant installed pre e0.before v0 := by simpa using src0
  have hv1 : (monAt installed (pre ++ [e0])).valid = true := by
    apply monAt_valid_prefix installed (pre ++ [e0]) after
    simpa [List.append_assoc] using hvalidAll
  have noMark1 : enterSite e0.after = none := by
    cases after with
    | nil =>
      have hpath := (last_segment (pre := pre) (e := e0) inv.reached).2
      cases hpath
      exact noEnd
    | cons q rest =>
      have hpath := (last_segment (pre := pre) (e := e0) inv.reached).2
      cases hpath with
      | cons _ _ _ => exact noAfter _ List.mem_cons_self
  have stage1 : DeadlinesStage (pre ++ [e0]) e0.after :=
    deadlinesStage_step inv0 init hstep0 hv1 noMark1
  have walk : ∀ (pfx tail : List Edge) (cur : KernelState),
      DispatcherPath cur tail s →
      pre ++ e0 :: after = pfx ++ tail →
      DeadlinesStage pfx cur →
      (∀ q ∈ tail, enterSite q.before = none) →
      DeadlinesStage (pfx ++ tail) s := by
    intro pfx tail
    induction tail generalizing pfx with
    | nil =>
      intro cur path _ st _
      cases path
      simpa using st
    | cons _ rest ih =>
      intro cur path hsplit st hno
      cases path with
      | @cons _ d u es _ _ hstep _ hrest =>
        let q : Edge := ⟨cur, d, u, es⟩
        have hidx : (pre ++ e0 :: after)[pfx.length]? = some q := by rw [hsplit]; simp [q]
        obtain ⟨vq, srcq⟩ := inv.prefix pfx.length q hidx
        have invq : Invariant installed pfx cur vq := by
          have htake : (pre ++ e0 :: after).take pfx.length = pfx := by rw [hsplit]; simp
          simpa [htake] using srcq
        have hvq : (monAt installed (pfx ++ [q])).valid = true := by
          apply monAt_valid_prefix installed (pfx ++ [q]) rest
          have heq : (pfx ++ [q]) ++ rest = pre ++ e0 :: after := by simp [q, hsplit]
          rw [heq]; exact hvalidAll
        have hnoNext : enterSite u = none := by
          cases rest with
          | nil => cases hrest; exact noEnd
          | cons _ _ => cases hrest with
            | cons _ _ _ => exact hno _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have stNext : DeadlinesStage (pfx ++ [q]) u :=
          deadlinesStage_step invq st hstep hvq hnoNext
        have hsplit' : pre ++ e0 :: after = (pfx ++ [q]) ++ rest := by simp [q, hsplit]
        simpa [List.append_assoc] using ih (pfx ++ [q]) u hrest hsplit' stNext
          (fun x hx => hno x (List.mem_cons_of_mem _ hx))
  have hres := walk (pre ++ [e0]) after e0.after
    (last_segment (pre := pre) (e := e0) inv.reached).2 (by simp) stage1 noAfter
  simpa [List.append_assoc] using hres

/-! ## Assembly into `DeadlinesEmittingArrival` -/

/-- Any proof of `DeadlinesEntryCut` at `0x4036db` closes `DeadlinesEmittingArrival`. -/
theorem deadlines_arrival_of_entry
    (entryCut : ∀ pre s v, Invariant installed pre s v → Control.selected s →
      s.RIP = 0x4036db → DeadlinesEntryCut pre s) :
    DeadlinesEmittingArrival := by
  intro h s w d u es inv mi net turn atSite step emitting
  obtain ⟨site, hclass⟩ := deadlines_emitting_reply_or_resume inv mi net atSite step emitting
  -- Helper: any `Solo pid1 s` state contradicts `hclass` because PID 1 is in `.user` phase.
  have notSolo : ¬ Solo pid1 s := by
    intro solo
    obtain ⟨t, ht, hp⟩ := solo.user
    rcases hclass with ⟨answers, rfl, _, _⟩ | ⟨answers, _, rfl, _, _⟩
    · rw [VM.engine_reply_user answers solo.current ht hp] at step; contradiction
    · have clear : ∀ v, s.external.task? pid1 = some v → ∀ entry wait, v.phase ≠ .blocked entry wait := by
        intro v hv entry wait
        obtain rfl := Option.some.inj (hv.symm.trans ht)
        rw [hp]; intro bad; cases bad
      rw [VM.engine_resume_notBlocked pid1 answers clear] at step; contradiction
  rcases reached_deadlines_site inv site with ⟨sel, rip⟩ | ⟨pre, e0, after, v0, rfl, inv0, sel0, rip0, noAfter, noEnd⟩
  · exact (notSolo (solo_of_clock_entry inv sel rip)).elim
  · have cut0 := entryCut pre e0.before v0 inv0 sel0 rip0
    obtain ⟨keys, i, hphase0, hpipes0⟩ := cut0.starting
    obtain ⟨htrunc0, hact0, q, hq0, hchild0, hrep0, _, _⟩ :=
      monAt_starting_invariants inv0.endpoint.monitor hphase0
    have initStage : DeadlinesStage pre e0.before :=
      .atCall keys i q (solo_of_clock_entry inv0 sel0 rip0) rip0 cut0.rdi cut0.noNotify
        ⟨hphase0, hact0, hq0, hpipes0 q hq0, hchild0, hrep0, htrunc0⟩
    have stageEnd := deadlinesStage_along inv initStage noAfter noEnd
    cases stageEnd with
    | atCall _ _ _ solo _ _ _ _ => exact (notSolo solo).elim
    | inWrapper _ _ _ _ solo _ _ _ _ _ _ _ => exact (notSolo solo).elim
    | atRet _ solo _ _ _ _ _ => exact (notSolo solo).elim
    | postClock solo _ => exact (notSolo solo).elim
    | pendingClock call f keys i q pending nr arg1 arg2 rip rsp noNotify setup ready fslot fcont saved _ _ mon =>
      have htask : s.external.task? pid1 = some call.task := Option.get_mem call.present
      have hph : call.task.phase = .syscall call.entry := Cleanup.phase_of_pending call
      rcases hclass with ⟨answers, rfl, _, _⟩ | ⟨answers, _, rfl, _, _⟩
      · refine ⟨answers, call, keys, i, q, rfl,
          ⟨pending, nr, arg1, arg2, rip, rsp,
           memLoad_of_slotSaved call.selected fslot fcont saved,
           noNotify, setup, ready,
           mon.phase, mon.active, mon.attemptAt, mon.pipesReady,
           mon.noChild, mon.noReply, mon.notTruncated,
           notPaused_of_slotSaved inv fslot fcont saved⟩⟩
      · rw [VM.engine_resume_pending pid1 answers call.selected htask hph] at step; contradiction

end ProvableZdr.Gate.Proof.Launch
