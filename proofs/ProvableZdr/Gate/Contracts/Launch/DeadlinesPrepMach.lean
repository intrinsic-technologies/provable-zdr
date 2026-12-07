import ProvableZdr.Gate.Contracts.Launch.DeadlinesForward
import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Contracts.CallSetup.SlotStores
import ProvableZdr.Gate.Contracts.CallSetup.LivePush
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Img.Fn.f_4066d0
import LinuxUserProofs.Lift.Engine
import X86Proofs.Instructions.Stos.Generated.Rep.Triple
import ProvableZdr.Gate.LinuxLemmas.Fvpl
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Core machine primitives, input-pipe slot, and `memset` (`f_4066d0`) for request prep

Provides the shared stepping machinery for the request-preparation region before `.deadlines`:
* `DeadlinesGateSite` (located gate instruction stepping via `Control.locate` + `gate.pre`),
  giving exact effects, `Cleanup.applyByteStores`, `Ordinary`, and `stackChange`.
* `noNotify_of_machineInv`: `task.rseqNotify = false` for every task directly from `MachineInv`.
* `PrepQuietView`: `SameProcessView` + preserved `fileTables`, `pipes`, and non-epoll open files.
* `SlotWord`: 64-bit return address stored in PID 1's BSS stack slot (`0x4479c8 = phaseSP - 8`).
* `Pipe0Slot` / `Pipe0CloseSlot`: tracks `fd0 < 8`, its 4-byte BSS slot `0x451084..0x451088`,
  its writable open-file description on `id0`, its readable open-file description (`rdOid`),
  and `pipe? id0 = some {}`.
* `MemsetStage` and `memset_run_step`: complete forward simulation of `f_4066d0`
  (`0x4066d0..0x406714`) for any BSS range `[dst .. dst + count)` disjoint from
  `[0x4479c8 .. 0x4479d0)`. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.Lift CryptoBridge CallSetup

/-! ## Generic gate effect sites and common helpers -/

/-- Located release instruction with its x86 model and ordered byte-store agreement. -/
structure DeadlinesGateSite where
  pc : BitVec 64
  bytes : List UInt8
  effect : KernelState → X86Proofs.Effect
  pre : KernelState → Prop
  loc : Control.Location
  placed : Control.locate pc = some loc
  text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code
  short : bytes.length < 2^32
  free : refusalFree bytes = true
  range : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString
  guard : ∀ s, Control.guards pc s loc.body → pre s
  emits : ∀ s, writesAt pc s loc.body = (effect s).writes
  model : ∀ tsc pf, StepEffectAt tsc pf pre (codeRange pc bytes) effect
  exactModel : ∀ tsc pf, StepExactAt tsc pf pre (codeRange pc bytes) effect

def DeadlinesGateSite.ofModels (pc : BitVec 64) (bytes : List UInt8) (loc : Control.Location)
    {pre : KernelState → Prop} {effect : KernelState → X86Proofs.Effect}
    (step : ∀ t p, StepEffectAt t p pre (codeRange pc bytes) effect)
    (exactModel : ∀ t p, StepExactAt t p pre (codeRange pc bytes) effect)
    (placed : Control.locate pc = some loc) (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (short : bytes.length < 2^32) (free : refusalFree bytes = true)
    (range : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (guard : ∀ s, Control.guards pc s loc.body → pre s)
    (emits : ∀ s, writesAt pc s loc.body = (effect s).writes) : DeadlinesGateSite :=
  ⟨pc, bytes, effect, pre, loc, placed, text, short, free, range, guard, emits, step, exactModel⟩

macro "dl_lifted_pre " h:term "," depth:num : term => do
  let mut g := h
  for _ in [:depth.getNat] do g ← `(($g).2)
  `((($g).1 rfl).1)

theorem DeadlinesGateSite.step {h s i u es} (row : DeadlinesGateSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) :
    (row.effect (attemptState s i.bits)).Holds s u ∧
      u.external = {s.external with backing := (Cleanup.applyByteStores
        (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i))} ∧
      Ordinary pid1 s i u ∧ es = [] := by
  obtain ⟨ref, existsRef, _⟩ := m.user active
  have region := row.range
  rw [← atPC] at region
  have gate := m.gateAt active region.1 region.2.1
  have guards := gate.pre (atPC.symm ▸ row.placed) i
  rw [atPC] at guards
  have text := m.fetch active row.text
  have ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP row.bytes) s from atPC ▸ text)
    (refusalFree_ne_nil row.free) row.short
  have good := refusal_of_codeAt s row.bytes row.free encoded low
  have ready := gate.ready region.2.2 i
  have ord := ordinary_of_accepted_effect ref existsRef ready (row.model _ _) text
    (row.guard _ guards) good run
  obtain ⟨v, one, _, holds, mem⟩ := engineStep_of_stepExact s pid1 ref i existsRef ready
    (row.model _ _) (row.exactModel _ _) text (row.guard _ guards) good
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (one.symm.trans run)
  refine ⟨holds, ?_, ord, rfl⟩
  rw [mem, applyWrites_byteStores]
  unfold pid1Stores
  rw [atPC, row.placed]
  simp only [row.emits]

theorem DeadlinesGateSite.stores_eq {s i} (row : DeadlinesGateSite) (atPC : s.RIP = row.pc) :
    pid1Stores s i = ((row.effect (attemptState s i.bits)).writes).flatMap writeBytes := by
  unfold pid1Stores
  rw [atPC, row.placed]
  simp only [row.emits]

theorem DeadlinesGateSite.no_mem_writes_ext {h s i u es} (row : DeadlinesGateSite)
    (m : Control.MachineControl h s) (active : Control.selected s) (atPC : s.RIP = row.pc)
    (nowr : ((row.effect (attemptState s i.bits)).writes).flatMap writeBytes = [])
    (run : Engine.step P s (.run i) = .next u es) :
    (row.effect (attemptState s i.bits)).Holds s u ∧ u.external = s.external ∧
      Ordinary pid1 s i u ∧ es = [] := by
  obtain ⟨holds, ext, ord, rfl⟩ := row.step m active atPC run
  rw [row.stores_eq atPC, nowr] at ext
  exact ⟨holds, ext, ord, rfl⟩

theorem bytes_in_range {n m : Nat} {address : BitVec 64} {v : BitVec n} (eq : address.toNat = m)
    (room : m + n / 8 ≤ 2^64) (x : Nat × UInt8) (member : x ∈ writeBytes ⟨.mem address, v⟩) :
    m ≤ x.1 ∧ x.1 < m + n / 8 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
  have bound : j < n / 8 := List.mem_range.mp hj
  change m ≤ (address + BitVec.ofNat 64 j).toNat ∧ (address + BitVec.ofNat 64 j).toNat < _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega), eq,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Every reached state satisfying `MachineInv` has `rseqNotify = false` on every task. -/
theorem noNotify_of_machineInv {s : KernelState} (mi : MachineInv s) {tid : Tid} {task : Task}
    (found : s.external.task? tid = some task) : task.rseqNotify = false := by
  obtain ⟨_, facts⟩ := mi.procs
  exact mi.childCalls.refresh facts.tasks found

/-- `Solo pid1 s` implies `Control.selected s`. -/
theorem selected_of_solo_prep {s : KernelState} (solo : Solo pid1 s) : Control.selected s := by
  obtain ⟨t, ht, hp⟩ := solo.user
  exact ⟨solo.current, by rw [ht]; simp [hp, Task.Phase.isUser]⟩

/-- Process view plus file-table, pipe-table, and pipe open-file preservation across quiet
interleavings (including `.network`). -/
structure PrepQuietView (s u : KernelState) : Prop where
  view : SameProcessView s u
  fileTables : u.external.fileTables = s.external.fileTables
  pipes : u.external.pipes = s.external.pipes
  pipeFiles : ∀ oid f, s.external.openFiles.openFiles.get? oid = some f →
    (∃ id, f.target = .pipe id) → u.external.openFiles.openFiles.get? oid = some f
  nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests

theorem PrepQuietView.refl (s : KernelState) : PrepQuietView s s :=
  ⟨.refl s, rfl, rfl, fun _ _ h _ => h, rfl⟩

theorem PrepQuietView.gateByte {s u : KernelState} (qv : PrepQuietView s u) (addr : Nat) :
    Control.gateByte u addr = Control.gateByte s addr := by
  simp only [Control.gateByte, KernelData.task?, KernelData.space?,
    qv.view.tasks, qv.view.spaces, qv.view.backing]

theorem PrepQuietView.descriptorFile_pipe {s u : KernelState} (qv : PrepQuietView s u)
    {fd : DescriptorNumber} {f : OpenFile} {id : PipeId}
    (hfd : descriptorFile? s pid1 fd = some f) (ht : f.target = .pipe id) :
    descriptorFile? u pid1 fd = some f := by
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfd ⊢
  obtain ⟨t, h1, tbl, h2, ent, h3, h4⟩ := hfd
  refine ⟨t, by simpa only [KernelData.task?, qv.view.tasks] using h1,
    tbl, by simpa only [KernelData.fileTable?, qv.fileTables] using h2,
    ent, h3, qv.pipeFiles ent.openFileId f h4 ⟨id, ht⟩⟩

/-- Any non-`.run` accepted step from `Solo pid1 s` (with `MachineInv s`) preserves `PrepQuietView`
and is silent. -/
theorem nonrun_solo_silent_prep {s d u es} (mi : MachineInv s) (solo : Solo pid1 s)
    (nonrun : ∀ i, d ≠ .run i) (step : Engine.step P s d = .next u es) :
    PrepQuietView s u ∧ (Edge.mk s d u es).call = none ∧ stackChange ⟨s, d, u, es⟩ = .keep := by
  have keep : stackChange ⟨s, d, u, es⟩ = .keep := stackChange_of_nonrun nonrun
  obtain ⟨task, found, user⟩ := solo.user
  cases d with
  | run i => exact (nonrun i rfl).elim
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst tid
      rw [VM.engine_schedule_current solo.current found (.inl user)] at step
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
      exact ⟨.refl _, rfl, keep⟩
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
    rw [VM.engine_trigger_unarmed file answers mi.timers.unarmed] at step; contradiction
  | network id event =>
    obtain ⟨sock, hsock, henab⟩ := EngineProjection.network_enabled_of_step step
    obtain ⟨rfl, _⟩ := EngineProjection.network_step hsock henab step
    have pres : PrepQuietView s {s with external := EngineProjection.networkResult s.external id event} := by
      apply LinuxLemmas.Fvpl.networkResult_preserves
        (P := fun k => PrepQuietView s {s with external := k}) _ _ _ (.refl s)
      intro k sid next prior
      have hf : ∀ oid f, k.openFiles.openFiles.get? oid = some f → (∃ pid, f.target = .pipe pid) →
          (LinuxLemmas.Fvpl.networkUpdate k sid next).openFiles.openFiles.get? oid = some f := by
        intro oid f hf ⟨pid, hp⟩
        exact LinuxLemmas.Fvpl.network_file k sid next hf (fun st => by simp [hp, OpenTarget.testEpoll])
      rw [LinuxLemmas.Fvpl.network_frame]
      refine ⟨⟨rfl, prior.view.current, prior.view.tasks, prior.view.processes,
        prior.view.spaces, prior.view.backing⟩, prior.fileTables, prior.pipes, ?_, prior.nsm⟩
      intro oid f hold hp
      rw [← LinuxLemmas.Fvpl.network_frame]
      exact hf oid f (prior.pipeFiles oid f hold hp) hp
    exact ⟨pres, rfl, keep⟩

/-- Any non-`.reply` accepted step while PID 1 has a pending syscall preserves `PrepQuietView`
and is silent. -/
theorem pending_nonreply_silent_prep {s d u es task entry} (mi : MachineInv s)
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (zombies : VM.NoExternalZombie s.external)
    (other : ∀ answers, d ≠ .reply answers) (step : Engine.step P s d = .next u es) :
    PrepQuietView s u ∧ (Edge.mk s d u es).call = none ∧ stackChange ⟨s, d, u, es⟩ = .keep := by
  cases d with
  | reply answers => exact (other answers rfl).elim
  | run i => rw [VM.engine_run_pending i cur found phase] at step; contradiction
  | resume tid answers => rw [VM.engine_resume_pending tid answers cur found phase] at step; contradiction
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst tid
      rw [VM.engine_schedule_current cur found (.inr ⟨entry, phase⟩)] at step
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
      exact ⟨.refl _, rfl, stackChange_of_nonrun (fun _ h => by cases h)⟩
    · rw [VM.engine_schedule_other_pending cur found phase eq] at step; contradiction
  | trigger file answers =>
    rw [VM.engine_trigger_unarmed file answers mi.timers.unarmed] at step; contradiction
  | network id event =>
    obtain ⟨sock, hsock, henab⟩ := EngineProjection.network_enabled_of_step step
    obtain ⟨rfl, _⟩ := EngineProjection.network_step hsock henab step
    have pres : PrepQuietView s {s with external := EngineProjection.networkResult s.external id event} := by
      apply LinuxLemmas.Fvpl.networkResult_preserves
        (P := fun k => PrepQuietView s {s with external := k}) _ _ _ (.refl s)
      intro k sid next prior
      have hf : ∀ oid f, k.openFiles.openFiles.get? oid = some f → (∃ pid, f.target = .pipe pid) →
          (LinuxLemmas.Fvpl.networkUpdate k sid next).openFiles.openFiles.get? oid = some f := by
        intro oid f hf ⟨pid, hp⟩
        exact LinuxLemmas.Fvpl.network_file k sid next hf (fun st => by simp [hp, OpenTarget.testEpoll])
      rw [LinuxLemmas.Fvpl.network_frame]
      refine ⟨⟨rfl, prior.view.current, prior.view.tasks, prior.view.processes,
        prior.view.spaces, prior.view.backing⟩, prior.fileTables, prior.pipes, ?_, prior.nsm⟩
      intro oid f hold hp
      rw [← LinuxLemmas.Fvpl.network_frame]
      exact hf oid f (prior.pipeFiles oid f hold hp) hp
    exact ⟨pres, rfl, stackChange_of_nonrun (fun _ h => by cases h)⟩
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [VM.engine_reap_noExternalZombie pid zombies] at step; contradiction

/-! ## Return-slot word (`0x4479c8`) and `memLoad` bridge -/

/-- A 64-bit return address stored in PID 1's BSS stack slot `0x4479c8 = phaseSP - 8`. -/
def SlotWord (s : KernelState) (val : BitVec 64) : Prop :=
  ∀ j < 8, Control.gateByte s (0x4479c8 + j) = some (UInt8.ofNat (val.toNat >>> (8 * j)))

theorem SlotWord.of_quietView {s u val} (qv : PrepQuietView s u) (h : SlotWord s val) :
    SlotWord u val := fun j hj => (qv.gateByte _).trans (h j hj)

theorem SlotWord.of_external_eq {s u val} (ext : u.external = s.external) (h : SlotWord s val) :
    SlotWord u val := fun j hj => by simpa only [Control.gateByte, ext] using h j hj

theorem SlotWord.of_store_list {h s u xs val} (m : Control.MachineControl h s)
    (active : Control.selected s) (old : SlotWord s val)
    (store : u.external = {s.external with backing := (Cleanup.applyByteStores
      (LinuxUserProofs.Memory.space s.external) s.external.backing xs)})
    (away : ∀ j < 8, ∀ x ∈ xs, x.1 ≠ 0x4479c8 + j) : SlotWord u val :=
  fun j hj => (gateByte_of_store_list m active store (away j hj)).trans (old j hj)

private theorem bv64_add_small {a j : Nat} (ha : a + j < 2^64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 j).toNat = a + j := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem selected_gateByte_memByte {s : KernelState} {a : BitVec 64} {v : UInt8}
    (active : Control.selected s) (read : Control.gateByte s a.toNat = some v) :
    memByte s.external a = v := by
  unfold Control.gateByte at read
  cases task : s.external.task? pid1 with
  | none => simp [task] at read
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [task, vm] at read
    | some sp =>
      have chosen : LinuxUserProofs.Memory.space s.external = sp := by
        simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, active.1, task, vm]
      cases user : AddressSpace.isUserAddress a.toNat with
      | false => simp [task, user] at read
      | true =>
        have bound : a.toNat < 2^47 - BackingStore.pageSize := of_decide_eq_true user
        rw [memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega), chosen]
        simp only [task, bind, Option.bind, vm, user, ↓reduceIte] at read
        unfold AddressSpace.readByte? at read
        unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location
        cases res : sp.resolve a.toNat with
        | none => simp [res] at read
        | some loc =>
          rcases loc with ⟨m, p, o⟩
          simp only [Option.map_some]
          simp [res] at read
          exact read.2

theorem SlotWord.stackTop_eq {s val} (sw : SlotWord s val) (active : Control.selected s)
    (top : stackPtr s = 0x4479c8) : stackTop s = val := by
  change memLoad s.external (stackPtr s) 64 = val
  rw [top]
  apply memLoad_eq_of_memByte (by decide)
  intro j hj
  have addr : ((0x4479c8 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x4479c8 + j :=
    bv64_add_small (a := 0x4479c8) (by omega)
  exact selected_gateByte_memByte active (addr.symm ▸ sw j hj)

theorem SlotWord.of_memLoad {h s u val} (m : Control.MachineControl h s) (active : Control.selected s)
    (keep : u.external = {s.external with backing := u.external.backing})
    (word : memLoad u.external 0x4479c8 64 = val) : SlotWord u val := by
  intro j hj
  have addr : ((0x4479c8 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x4479c8 + j :=
    bv64_add_small (a := 0x4479c8) (by omega)
  obtain ⟨ref, _, sp0⟩ := m.user active
  have htask : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have hsp : s.external.space? ⟨0⟩ = some ref.space := sp0 ▸ Option.get_mem ref.spacePresent
  let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have bound : (0x4479c8 + j) - 0x408000 < bss.memsz := by change (0x4479c8 + j) - 0x408000 < 0x14c728; omega
  obtain ⟨sp', mp, bp, vm', page, back, perm, _, _⟩ := m.images.segment member bound
  cases Option.some.inj (hsp.symm.trans vm')
  have eqAddr : bss.vaddr + ((0x4479c8 + j) - 0x408000) = 0x4479c8 + j := by
    change 0x408000 + ((0x4479c8 + j) - 0x408000) = 0x4479c8 + j; omega
  rw [eqAddr] at page
  have rPerm : mp.permissions.allows .read = true := by
    rw [perm]; decide
  have res : ref.space.resolve (0x4479c8 + j) = some (mp, bp, (0x4479c8 + j) % BackingStore.pageSize) := by
    unfold AddressSpace.resolve
    rw [page]; simp [back]
  have uActive : Control.selected u := ⟨by rw [keep]; exact active.1, by rw [keep]; exact active.2⟩
  have userA : AddressSpace.isUserAddress (0x4479c8 + j) = true := by
    change decide (0x4479c8 + j < 2^47 - BackingStore.pageSize) = true
    apply decide_eq_true; unfold BackingStore.pageSize; omega
  have avail : ∃ v, Control.gateByte u (0x4479c8 + j) = some v := by
    unfold Control.gateByte
    rw [keep]
    have htaskU : ({s.external with backing := u.external.backing} : KernelData).task? pid1 = some ref.task := htask
    have hspU : ({s.external with backing := u.external.backing} : KernelData).space? ⟨0⟩ = some ref.space := hsp
    simp only [Bind.bind, Option.bind, htaskU, sp0, hspU, userA, ↓reduceIte,
      AddressSpace.readByte?, res, rPerm]
    exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := avail
  have hb := selected_gateByte_memByte uActive (addr.symm ▸ hv)
  rw [← storedByte_memLoad u.external 0x4479c8 j (show j < 64 / 8 from hj), word] at hb
  exact hv.trans (congrArg some hb.symm)

/-! ## Input-pipe descriptor slot (`Pipe0Slot` & `Pipe0CloseSlot`) -/

/-- State of input pipe `id0` (write descriptor `fd0`) after `pipe2` #1 succeeds and before
`write` modifies its buffers. -/
structure Pipe0Slot (s : KernelState) (id0 : PipeId) (fd0 : Nat) : Prop where
  fd0Lt : fd0 < 8
  fd0Bytes : ∀ j < 4, Control.gateByte s (0x451084 + j) = some (UInt8.ofNat (fd0 >>> (8 * j)))
  wrExist : ∃ wrFile : OpenFile,
    descriptorFile? s pid1 fd0 = some wrFile ∧ wrFile.target = .pipe id0 ∧ wrFile.Writable
  rdExist : ∃ (rdOid : OpenFileId) (rdFile : OpenFile),
    s.external.openFiles.openFiles.get? rdOid = some rdFile ∧ rdFile.target = .pipe id0 ∧ rdFile.Readable
  pipeEmpty : s.external.pipe? id0 = some {}

/-- State of input pipe `id0`'s write end (`fd0`) retained through `write` and `wipeLoop`
until `close`. -/
structure Pipe0CloseSlot (s : KernelState) (id0 : PipeId) (fd0 : Nat) : Prop where
  fd0Lt : fd0 < 8
  fd0Bytes : ∀ j < 4, Control.gateByte s (0x451084 + j) = some (UInt8.ofNat (fd0 >>> (8 * j)))
  wrExist : ∃ wrFile : OpenFile,
    descriptorFile? s pid1 fd0 = some wrFile ∧ wrFile.target = .pipe id0 ∧ wrFile.Writable

theorem Pipe0Slot.toClose {s id0 fd0} (p : Pipe0Slot s id0 fd0) : Pipe0CloseSlot s id0 fd0 :=
  ⟨p.fd0Lt, p.fd0Bytes, p.wrExist⟩

theorem Pipe0Slot.pipeHasReader {s id0 fd0} (p : Pipe0Slot s id0 fd0) :
    s.external.pipeHasReader id0 = true := by
  obtain ⟨rdOid, rdFile, rdAt, rdTarget, rdReadable⟩ := p.rdExist
  unfold KernelData.pipeHasReader
  -- lean-x86: a pipe also has a reader when it counts external readers.
  rw [Bool.or_eq_true]
  refine Or.inl (List.any_eq_true.mpr ⟨(rdOid, rdFile), ?_, ?_⟩)
  · exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr rdAt
  · simp [rdTarget, OpenTarget.testPipe, rdReadable]

theorem Pipe0Slot.of_quietView {s u id0 fd0} (qv : PrepQuietView s u) (p : Pipe0Slot s id0 fd0) :
    Pipe0Slot u id0 fd0 := by
  obtain ⟨wrFile, wrAt, wrTarget, wrWritable⟩ := p.wrExist
  obtain ⟨rdOid, rdFile, rdAt, rdTarget, rdReadable⟩ := p.rdExist
  exact ⟨p.fd0Lt, fun j hj => (qv.gateByte _).trans (p.fd0Bytes j hj),
    ⟨wrFile, qv.descriptorFile_pipe wrAt wrTarget, wrTarget, wrWritable⟩,
    ⟨rdOid, rdFile, qv.pipeFiles rdOid rdFile rdAt ⟨id0, rdTarget⟩, rdTarget, rdReadable⟩,
    by simpa only [KernelData.pipe?, qv.pipes] using p.pipeEmpty⟩

theorem Pipe0CloseSlot.of_quietView {s u id0 fd0} (qv : PrepQuietView s u)
    (p : Pipe0CloseSlot s id0 fd0) : Pipe0CloseSlot u id0 fd0 := by
  obtain ⟨wrFile, wrAt, wrTarget, wrWritable⟩ := p.wrExist
  exact ⟨p.fd0Lt, fun j hj => (qv.gateByte _).trans (p.fd0Bytes j hj),
    ⟨wrFile, qv.descriptorFile_pipe wrAt wrTarget, wrTarget, wrWritable⟩⟩

theorem Pipe0Slot.of_external_eq {s u id0 fd0} (ext : u.external = s.external)
    (p : Pipe0Slot s id0 fd0) : Pipe0Slot u id0 fd0 := by
  obtain ⟨wrFile, wrAt, wrTarget, wrWritable⟩ := p.wrExist
  obtain ⟨rdOid, rdFile, rdAt, rdTarget, rdReadable⟩ := p.rdExist
  exact ⟨p.fd0Lt, fun j hj => by simpa only [Control.gateByte, ext] using p.fd0Bytes j hj,
    ⟨wrFile, by simpa only [descriptorFile?, ext] using wrAt, wrTarget, wrWritable⟩,
    ⟨rdOid, rdFile, by simpa only [ext] using rdAt, rdTarget, rdReadable⟩,
    by simpa only [ext] using p.pipeEmpty⟩

theorem Pipe0CloseSlot.of_external_eq {s u id0 fd0} (ext : u.external = s.external)
    (p : Pipe0CloseSlot s id0 fd0) : Pipe0CloseSlot u id0 fd0 := by
  obtain ⟨wrFile, wrAt, wrTarget, wrWritable⟩ := p.wrExist
  exact ⟨p.fd0Lt, fun j hj => by simpa only [Control.gateByte, ext] using p.fd0Bytes j hj,
    ⟨wrFile, by simpa only [descriptorFile?, ext] using wrAt, wrTarget, wrWritable⟩⟩

theorem Pipe0Slot.of_store_list {h s u xs id0 fd0} (m : Control.MachineControl h s)
    (active : Control.selected s) (p : Pipe0Slot s id0 fd0)
    (store : u.external = {s.external with backing := (Cleanup.applyByteStores
      (LinuxUserProofs.Memory.space s.external) s.external.backing xs)})
    (away : ∀ j < 4, ∀ x ∈ xs, x.1 ≠ 0x451084 + j) : Pipe0Slot u id0 fd0 := by
  obtain ⟨wrFile, wrAt, wrTarget, wrWritable⟩ := p.wrExist
  obtain ⟨rdOid, rdFile, rdAt, rdTarget, rdReadable⟩ := p.rdExist
  have wrU : descriptorFile? u pid1 fd0 = some wrFile := by
    unfold descriptorFile?; rw [store]; exact wrAt
  exact ⟨p.fd0Lt, fun j hj => (gateByte_of_store_list m active store (away j hj)).trans (p.fd0Bytes j hj),
    ⟨wrFile, wrU, wrTarget, wrWritable⟩,
    ⟨rdOid, rdFile, by rw [store]; exact rdAt, rdTarget, rdReadable⟩,
    by rw [KernelData.pipe?, store]; exact p.pipeEmpty⟩

theorem Pipe0CloseSlot.of_store_list {h s u xs id0 fd0} (m : Control.MachineControl h s)
    (active : Control.selected s) (p : Pipe0CloseSlot s id0 fd0)
    (store : u.external = {s.external with backing := (Cleanup.applyByteStores
      (LinuxUserProofs.Memory.space s.external) s.external.backing xs)})
    (away : ∀ j < 4, ∀ x ∈ xs, x.1 ≠ 0x451084 + j) : Pipe0CloseSlot u id0 fd0 := by
  obtain ⟨wrFile, wrAt, wrTarget, wrWritable⟩ := p.wrExist
  have wrU : descriptorFile? u pid1 fd0 = some wrFile := by
    unfold descriptorFile?; rw [store]; exact wrAt
  exact ⟨p.fd0Lt, fun j hj => (gateByte_of_store_list m active store (away j hj)).trans (p.fd0Bytes j hj),
    ⟨wrFile, wrU, wrTarget, wrWritable⟩⟩

/-- Reading the 32-bit fd at `0x451084` yields `BitVec.ofNat 32 fd0`. -/
theorem Pipe0CloseSlot.memLoad32 {s id0 fd0} (p : Pipe0CloseSlot s id0 fd0)
    (active : Control.selected s) :
    memLoad s.external 0x451084 32 = BitVec.ofNat 32 fd0 := by
  apply memLoad_eq_of_memByte (by decide)
  intro j hj
  have addr : ((0x451084 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x451084 + j :=
    bv64_add_small (a := 0x451084) (by omega)
  have hb := selected_gateByte_memByte active (addr.symm ▸ p.fd0Bytes j hj)
  have hlt : fd0 < 2^32 := by have := p.fd0Lt; omega
  simpa [storedByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using hb

/-- Sign-extending `BitVec.ofNat 32 fd0` (`fd0 < 8`) to 64 bits yields `BitVec.ofNat 64 fd0`
with `msb = false`. -/
theorem fd0_signExtend64 {fd0 : Nat} (hlt : fd0 < 8) :
    (BitVec.ofNat 32 fd0).signExtend 64 = BitVec.ofNat 64 fd0 ∧
    (BitVec.ofNat 64 fd0).msb = false := by
  have h1 : (BitVec.ofNat 32 fd0).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show fd0 < 2^32 by omega)]
    omega
  have h2 : (BitVec.ofNat 64 fd0).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show fd0 < 2^64 by omega)]
    omega
  refine ⟨?_, h2⟩
  rw [BitVec.signExtend_eq_setWidth_of_msb_false h1]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show fd0 < 2^32 by omega),
    Nat.mod_eq_of_lt (show fd0 < 2^64 by omega)]

/-! ## `f_4066d0` (`memset`) simulation -/

local macro "dl_memset_site " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(DeadlinesGateSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_4066d0.fn, Img.place_f_4066d0⟩, $blk, $idx, ($body Img.place_f_4066d0)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact dl_lifted_pre g,$depth) (by intro s; rfl))

private noncomputable def msRow4066d0 : DeadlinesGateSite :=
  dl_memset_site 0x4066d0, [0x49, 0x89, 0xd0], 3, 0, 0, Img.Fn.f_4066d0.b0, 1,
    (fun tsc pf => StepEffectAt.of_model (mov_r64_r64_effect_step 0x4066d0 0x49 0xd0 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (mov_r64_r64_effect_exact 0x4066d0 0x49 0xd0 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def msRow4066d3 : DeadlinesGateSite :=
  dl_memset_site 0x4066d3, [0x48, 0x89, 0xfa], 3, 0, 1, Img.Fn.f_4066d0.b0, 3,
    (fun tsc pf => StepEffectAt.of_model (mov_r64_r64_effect_step 0x4066d3 0x48 0xfa (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (mov_r64_r64_effect_exact 0x4066d3 0x48 0xfa (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def msRow4066d6 : DeadlinesGateSite :=
  dl_memset_site 0x4066d6, [0x40, 0x0f, 0xb6, 0xce], 4, 0, 2, Img.Fn.f_4066d0.b0, 5,
    (fun tsc pf => StepEffectAt.of_model (movzx_r32_r8_rex_effect_step 0x4066d6 0x40 (by decide +kernel) 0xce (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (movzx_r32_r8_rex_effect_exact 0x4066d6 0x40 (by decide +kernel) 0xce (by decide +kernel)) tsc pf)

private noncomputable def msRow4066da : DeadlinesGateSite :=
  dl_memset_site 0x4066da, [0x48, 0xb8, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01], 10, 0, 3, Img.Fn.f_4066d0.b0, 7,
    (fun tsc pf => StepEffectAt.of_model (mov_r64_imm64_effect_step 0x4066da 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0x101010101010101) tsc pf),
    (fun tsc pf => StepExactAt.of_model (mov_r64_imm64_effect_exact 0x4066da 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0x101010101010101) tsc pf)

private noncomputable def msRow4066e4 : DeadlinesGateSite :=
  dl_memset_site 0x4066e4, [0x48, 0x0f, 0xaf, 0xc1], 4, 0, 4, Img.Fn.f_4066d0.b0, 9,
    (fun tsc pf => StepEffectAt.of_model (imul_r64_r64_effect_step 0x4066e4 0x48 (by decide +kernel) 0xc1 (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (imul_r64_r64_effect_exact 0x4066e4 0x48 (by decide +kernel) 0xc1 (by decide +kernel)) tsc pf)

private noncomputable def msRow4066e8 : DeadlinesGateSite :=
  dl_memset_site 0x4066e8, [0x89, 0xd1], 2, 0, 5, Img.Fn.f_4066d0.b0, 11,
    (fun tsc pf => StepEffectAt.of_model (mov_r32_r32_effect_step 0x4066e8 0xd1 (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (mov_r32_r32_effect_exact 0x4066e8 0xd1 (by decide +kernel)) tsc pf)

private noncomputable def msRow4066ea : DeadlinesGateSite :=
  dl_memset_site 0x4066ea, [0xf7, 0xd9], 2, 0, 6, Img.Fn.f_4066d0.b0, 13,
    (fun tsc pf => StepEffectAt.of_model (neg_r32_effect_step 0x4066ea 0xd9 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (neg_r32_effect_exact 0x4066ea 0xd9 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def msRow4066ec : DeadlinesGateSite :=
  dl_memset_site 0x4066ec, [0x83, 0xe1, 0x07], 3, 0, 7, Img.Fn.f_4066d0.b0, 15,
    (fun tsc pf => StepEffectAt.of_model (and_r32_imm8_effect_step 0x4066ec 0xe1 0x7 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (and_r32_imm8_effect_exact 0x4066ec 0xe1 0x7 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def msRow4066ef : DeadlinesGateSite :=
  dl_memset_site 0x4066ef, [0x49, 0x39, 0xc8], 3, 0, 8, Img.Fn.f_4066d0.b0, 17,
    (fun tsc pf => StepEffectAt.of_model (cmp_r64_r64_effect_step 0x4066ef 0x49 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (cmp_r64_r64_effect_exact 0x4066ef 0x49 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def msRow4066f2 : DeadlinesGateSite :=
  dl_memset_site 0x4066f2, [0x49, 0x0f, 0x42, 0xc8], 4, 0, 9, Img.Fn.f_4066d0.b0, 19,
    (fun tsc pf => StepEffectAt.of_model (StepEffect.atFlags fun c => cmov_r64_r64_effect_step 0x4066f2 2 0x49 (by decide +kernel) 0xc8 (by decide +kernel) c) tsc pf),
    (fun tsc pf => StepExactAt.of_model (StepExact.atFlags fun c => cmov_r64_r64_effect_exact 0x4066f2 2 0x49 (by decide +kernel) 0xc8 (by decide +kernel) c) tsc pf)

private noncomputable def msRow4066f6 : DeadlinesGateSite :=
  dl_memset_site 0x4066f6, [0x49, 0x29, 0xc8], 3, 0, 10, Img.Fn.f_4066d0.b0, 21,
    (fun tsc pf => StepEffectAt.of_model (sub_r64_r64_effect_step 0x4066f6 0x49 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (sub_r64_r64_effect_exact 0x4066f6 0x49 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def msRow4066f9 : DeadlinesGateSite :=
  dl_memset_site 0x4066f9, [0x4c, 0x89, 0xc6], 3, 0, 11, Img.Fn.f_4066d0.b0, 23,
    (fun tsc pf => StepEffectAt.of_model (mov_r64_r64_effect_step 0x4066f9 0x4c 0xc6 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (mov_r64_r64_effect_exact 0x4066f9 0x4c 0xc6 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def msRow4066fc : DeadlinesGateSite :=
  dl_memset_site 0x4066fc, [0x48, 0xc1, 0xee, 0x03], 4, 0, 12, Img.Fn.f_4066d0.b0, 25,
    (fun tsc pf => StepEffectAt.of_model (shr_r64_imm8_effect_step 0x4066fc 0x48 0xee 0x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (shr_r64_imm8_effect_exact 0x4066fc 0x48 0xee 0x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def msRow406700 : DeadlinesGateSite :=
  dl_memset_site 0x406700, [0x41, 0x83, 0xe0, 0x07], 4, 0, 13, Img.Fn.f_4066d0.b0, 27,
    (fun tsc pf => StepEffectAt.of_model (and_r32_imm8_rex_effect_step 0x406700 0x41 0xe0 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (and_r32_imm8_rex_effect_exact 0x406700 0x41 0xe0 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def msRow406706 : DeadlinesGateSite :=
  dl_memset_site 0x406706, [0x48, 0x89, 0xf1], 3, 2, 15, Img.Fn.f_4066d0.b2, 1,
    (fun tsc pf => StepEffectAt.of_model (mov_r64_r64_effect_step 0x406706 0x48 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (mov_r64_r64_effect_exact 0x406706 0x48 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def msRow40670c : DeadlinesGateSite :=
  dl_memset_site 0x40670c, [0x4c, 0x89, 0xc1], 3, 4, 17, Img.Fn.f_4066d0.b4, 1,
    (fun tsc pf => StepEffectAt.of_model (mov_r64_r64_effect_step 0x40670c 0x4c 0xc1 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (mov_r64_r64_effect_exact 0x40670c 0x4c 0xc1 (by decide +kernel) (by decide +kernel)) tsc pf)

private noncomputable def msRow406711 : DeadlinesGateSite :=
  dl_memset_site 0x406711, [0x48, 0x89, 0xd0], 3, 6, 19, Img.Fn.f_4066d0.b6, 1,
    (fun tsc pf => StepEffectAt.of_model (mov_r64_r64_effect_step 0x406711 0x48 0xd0 (by decide +kernel) (by decide +kernel)) tsc pf),
    (fun tsc pf => StepExactAt.of_model (mov_r64_r64_effect_exact 0x406711 0x48 0xd0 (by decide +kernel) (by decide +kernel)) tsc pf)

private inductive DlMemsetRep where
  | align | words | tail

private def DlMemsetRep.pc : DlMemsetRep → BitVec 64
  | .align => 0x406704 | .words => 0x406709 | .tail => 0x40670f
private def DlMemsetRep.width : DlMemsetRep → Nat
  | .words => 8 | _ => 1
private def DlMemsetRep.code : DlMemsetRep → List UInt8
  | .words => [0xf3, 0x48, 0xab] | _ => [0xf3, 0xaa]

local macro "dl_stos_site " offset:num "," count:num "," block:num "," idx:num "," body:ident "," s:ident "," pc:ident "," i:ident "," gate:ident : tactic =>
  `(tactic|
    (have loc : Control.locate (Img.place_f_4066d0.pc Img.Fn.f_4066d0.code $idx) = some
        ⟨⟨Img.Fn.f_4066d0.fn, Img.place_f_4066d0⟩, $block, $idx, $body Img.place_f_4066d0⟩ := by kernel_rfl
     refine ⟨?_, ?_, ?_⟩
     · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
         (by simp [Img.sections]) $offset $count <;> decide +kernel
     · have ip : ($s).RIP = Img.place_f_4066d0.pc Img.Fn.f_4066d0.code $idx := $pc
       exact ((($gate).pre (ip.symm ▸ loc) $i).2.2.1 ip).1
     · unfold pid1Stores
       have ip : ($s).RIP = Img.place_f_4066d0.pc Img.Fn.f_4066d0.code $idx := $pc
       rw [ip, loc]
       rfl))

private theorem dl_stos_site_facts (p : DlMemsetRep) {s : KernelState} (i : StepInputs)
    (gate : Control.GateInstruction s) (pc : s.RIP = p.pc) :
    (∀ x ∈ codeRange p.pc p.code, x ∈ Img.code) ∧
    ForAllInputs (RepStosStepPre p.pc p.width) (attemptState s i.bits) ∧
    pid1Stores s i = ((repStosStepEffect (8*p.width) p.pc p.code.length (attemptState s i.bits)).writes).flatMap writeBytes := by
  cases p with
  | align => dl_stos_site 0x6704, 2, 1, 14, Img.Fn.f_4066d0.b1, s, pc, i, gate
  | words => dl_stos_site 0x6709, 3, 3, 16, Img.Fn.f_4066d0.b3, s, pc, i, gate
  | tail => dl_stos_site 0x670f, 2, 5, 18, Img.Fn.f_4066d0.b5, s, pc, i, gate

private theorem dl_memset_stos_step {h s u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (p : DlMemsetRep) (pc : s.RIP = p.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    (repStosStepEffect (8*p.width) p.pc p.code.length (attemptState s i.bits)).Holds (clearRep s) (clearRep u) ∧
    u.external = {s.external with backing := (Cleanup.applyByteStores
      (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i))} ∧
    pid1Stores s i = ((repStosStepEffect (8*p.width) p.pc p.code.length (attemptState s i.bits)).writes).flatMap writeBytes ∧
    es = [] := by
  have gate := m.gateAt active (by rw [pc]; cases p <;> decide) (by rw [pc]; cases p <;> decide)
  obtain ⟨task, exec, _⟩ := m.user active
  obtain ⟨text, guard, stores⟩ := dl_stos_site_facts p i gate pc
  have fetch := m.fetch active text
  have free : refusalFree p.code = true := by cases p <;> decide
  obtain ⟨placed, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP p.code) s by rw [pc]; exact fetch)
    (refusalFree_ne_nil free) (by cases p <;> decide)
  have allow := refusal_of_codeAt s p.code free placed low
  have effect : StepEffectRepAt i.tsc i.pageFaultPresent (ForAllInputs (RepStosStepPre p.pc p.width))
      (codeRange p.pc p.code) (repStosStepEffect (8*p.width) p.pc p.code.length) repStepFlag := by
    cases p <;> first
      | exact StepEffectRepAt.of_stringModel (fun hs => StepEffectRep.repStosStep
          (rep_stosb_zero_effect_step_data _) (rep_stosb_iter_effect_step_data hs _) fun _ h => h.rcx) _ _
      | exact StepEffectRepAt.of_stringModel (fun hs => StepEffectRep.repStosStep
          (rep_stosq_zero_effect_step_data _ 0x48 (by decide))
          (rep_stosq_iter_effect_step_data hs _ 0x48 (by decide)) fun _ h => h.rcx) _ _
  have exactStep : StepExactRepAt i.tsc i.pageFaultPresent (ForAllInputs (RepStosStepPre p.pc p.width))
      (codeRange p.pc p.code) (repStosStepEffect (8*p.width) p.pc p.code.length) := by
    cases p <;> first
      | exact StepExactRepAt.of_stringModel (fun hs => StepExactRep.repStosStep
          (rep_stosb_zero_effect_exact_data _) (rep_stosb_iter_effect_exact_data hs _) fun _ h => h.rcx) _ _
      | exact StepExactRepAt.of_stringModel (fun hs => StepExactRep.repStosStep
          (rep_stosq_zero_effect_exact_data _ 0x48 (by decide))
          (rep_stosq_iter_effect_exact_data hs _ 0x48 (by decide)) fun _ h => h.rcx) _ _
  obtain ⟨v, step, _, _, holds, back⟩ := engineStep_of_stepEffectRep s pid1 task i exec (gate.mid i)
    effect exactStep fetch guard allow
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans step)
  exact ⟨holds, back.trans ((applyWrites_byteStores ..).trans (by rw [stores])), stores, rfl⟩

/-- Preserved callee-saved registers across `memset` (`f_4066d0`). -/
structure MemsetCalleeRegs (s : KernelState) (rbxVal r12Val r13Val r14Val r15Val : BitVec 64) : Prop where
  rbx : s.regValue .rbx = rbxVal
  r12 : s.regValue .r12 = r12Val
  r13 : s.regValue .r13 = r13Val
  r14 : s.regValue .r14 = r14Val
  r15 : s.regValue .r15 = r15Val
  rsp : s.regValue .rsp = 0x4479c8

theorem MemsetCalleeRegs.of_sameProcessView {s u rbx r12 r13 r14 r15} (view : SameProcessView s u)
    (h : MemsetCalleeRegs s rbx r12 r13 r14 r15) : MemsetCalleeRegs u rbx r12 r13 r14 r15 :=
  ⟨(congrArg (fun x => x.regValue .rbx) view.cpu).trans h.rbx,
   (congrArg (fun x => x.regValue .r12) view.cpu).trans h.r12,
   (congrArg (fun x => x.regValue .r13) view.cpu).trans h.r13,
   (congrArg (fun x => x.regValue .r14) view.cpu).trans h.r14,
   (congrArg (fun x => x.regValue .r15) view.cpu).trans h.r15,
   (congrArg (fun x => x.regValue .rsp) view.cpu).trans h.rsp⟩

theorem MemsetCalleeRegs.of_quietView {s u rbx r12 r13 r14 r15} (qv : PrepQuietView s u)
    (h : MemsetCalleeRegs s rbx r12 r13 r14 r15) : MemsetCalleeRegs u rbx r12 r13 r14 r15 :=
  h.of_sameProcessView qv.view

/-- Program position inside `f_4066d0` (`memset`), carrying the exact remaining-range invariant
that guarantees every `rep stos` byte store lies inside `[dst .. dst + count)`. -/
inductive MemsetStage (dst count : Nat) (s : KernelState) : Prop where
  | at0 : s.RIP = 0x4066d0 → (s.regValue .rdi).toNat = dst → (s.regValue .rdx).toNat = count →
      MemsetStage dst count s
  | at1 : s.RIP = 0x4066d3 → (s.regValue .rdi).toNat = dst → (s.regValue .r8).toNat = count →
      MemsetStage dst count s
  | at2 : s.RIP = 0x4066d6 → (s.regValue .rdi).toNat = dst → (s.regValue .r8).toNat = count →
      MemsetStage dst count s
  | at3 : s.RIP = 0x4066da → (s.regValue .rdi).toNat = dst → (s.regValue .r8).toNat = count →
      MemsetStage dst count s
  | at4 : s.RIP = 0x4066e4 → (s.regValue .rdi).toNat = dst → (s.regValue .r8).toNat = count →
      MemsetStage dst count s
  | at5 : s.RIP = 0x4066e8 → (s.regValue .rdi).toNat = dst → (s.regValue .r8).toNat = count →
      MemsetStage dst count s
  | at6 : s.RIP = 0x4066ea → (s.regValue .rdi).toNat = dst → (s.regValue .r8).toNat = count →
      MemsetStage dst count s
  | at7 : s.RIP = 0x4066ec → (s.regValue .rdi).toNat = dst → (s.regValue .r8).toNat = count →
      MemsetStage dst count s
  | at8 : s.RIP = 0x4066ef → (s.regValue .rdi).toNat = dst → (s.regValue .r8).toNat = count →
      MemsetStage dst count s
  | at9 : s.RIP = 0x4066f2 → (s.regValue .rdi).toNat = dst → (s.regValue .r8).toNat = count →
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = decide ((s.regValue .r8).toNat < (s.regValue .rcx).toNat) →
      MemsetStage dst count s
  | at10 : s.RIP = 0x4066f6 → (s.regValue .rdi).toNat = dst → (s.regValue .r8).toNat = count →
      (s.regValue .rcx).toNat ≤ count → MemsetStage dst count s
  | at11 : s.RIP = 0x4066f9 → (s.regValue .rdi).toNat = dst →
      (s.regValue .rcx).toNat + (s.regValue .r8).toNat = count → MemsetStage dst count s
  | at12 : s.RIP = 0x4066fc → (s.regValue .rdi).toNat = dst →
      (s.regValue .rcx).toNat + (s.regValue .r8).toNat = count →
      s.regValue .rsi = s.regValue .r8 → MemsetStage dst count s
  | at13 : s.RIP = 0x406700 → (s.regValue .rdi).toNat = dst →
      (s.regValue .rcx).toNat + (s.regValue .r8).toNat = count →
      (s.regValue .rsi).toNat = (s.regValue .r8).toNat / 8 → MemsetStage dst count s
  | align : s.RIP = 0x406704 → dst ≤ (s.regValue .rdi).toNat →
      (s.regValue .rdi).toNat + (s.regValue .rcx).toNat + 8 * (s.regValue .rsi).toNat +
        (s.regValue .r8).toNat = dst + count → MemsetStage dst count s
  | toWords : s.RIP = 0x406706 → dst ≤ (s.regValue .rdi).toNat →
      (s.regValue .rdi).toNat + 8 * (s.regValue .rsi).toNat + (s.regValue .r8).toNat = dst + count →
      MemsetStage dst count s
  | words : s.RIP = 0x406709 → dst ≤ (s.regValue .rdi).toNat →
      (s.regValue .rdi).toNat + 8 * (s.regValue .rcx).toNat + (s.regValue .r8).toNat = dst + count →
      MemsetStage dst count s
  | toTail : s.RIP = 0x40670c → dst ≤ (s.regValue .rdi).toNat →
      (s.regValue .rdi).toNat + (s.regValue .r8).toNat = dst + count → MemsetStage dst count s
  | tail : s.RIP = 0x40670f → dst ≤ (s.regValue .rdi).toNat →
      (s.regValue .rdi).toNat + (s.regValue .rcx).toNat = dst + count → MemsetStage dst count s
  | epilogue : s.RIP = 0x406711 → MemsetStage dst count s
  | atRet : s.RIP = 0x406714 → MemsetStage dst count s

theorem MemsetStage.of_sameProcessView {dst count s u} (view : SameProcessView s u)
    (st : MemsetStage dst count s) : MemsetStage dst count u := by
  have hrip : u.RIP = s.RIP := congrArg (·.RIP) view.cpu
  have hfl : u.RFLAGS = s.RFLAGS := congrArg (·.RFLAGS) view.cpu
  have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) view.cpu
  cases st with
  | at0 a b c => exact .at0 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg]; exact c)
  | at1 a b c => exact .at1 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg]; exact c)
  | at2 a b c => exact .at2 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg]; exact c)
  | at3 a b c => exact .at3 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg]; exact c)
  | at4 a b c => exact .at4 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg]; exact c)
  | at5 a b c => exact .at5 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg]; exact c)
  | at6 a b c => exact .at6 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg]; exact c)
  | at7 a b c => exact .at7 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg]; exact c)
  | at8 a b c => exact .at8 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg]; exact c)
  | at9 a b c d => exact .at9 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg]; exact c) (by rw [hfl, hreg, hreg]; exact d)
  | at10 a b c d => exact .at10 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg]; exact c) (by rw [hreg]; exact d)
  | at11 a b c => exact .at11 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg, hreg]; exact c)
  | at12 a b c d => exact .at12 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg, hreg]; exact c) (by rw [hreg, hreg]; exact d)
  | at13 a b c d => exact .at13 (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg, hreg]; exact c) (by rw [hreg, hreg]; exact d)
  | align a b c => exact .align (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg, hreg, hreg, hreg]; exact c)
  | toWords a b c => exact .toWords (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg, hreg, hreg]; exact c)
  | words a b c => exact .words (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg, hreg, hreg]; exact c)
  | toTail a b c => exact .toTail (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg, hreg]; exact c)
  | tail a b c => exact .tail (hrip.trans a) (by rw [hreg]; exact b) (by rw [hreg, hreg]; exact c)
  | epilogue a => exact .epilogue (hrip.trans a)
  | atRet a => exact .atRet (hrip.trans a)

theorem MemsetStage.of_quietView {dst count s u} (qv : PrepQuietView s u)
    (st : MemsetStage dst count s) : MemsetStage dst count u :=
  st.of_sameProcessView qv.view

private theorem calleeRegs_of_effect {s u rbx r12 r13 r14 r15} {eff : X86Proofs.Effect}
    (holds : eff.Holds s u) (old : MemsetCalleeRegs s rbx r12 r13 r14 r15)
    (h3 : Component.reg 3 ∉ eff.components) (h12 : Component.reg 12 ∉ eff.components)
    (h13 : Component.reg 13 ∉ eff.components) (h14 : Component.reg 14 ∉ eff.components)
    (h15 : Component.reg 15 ∉ eff.components) (h4 : Component.reg 4 ∉ eff.components) :
    MemsetCalleeRegs u rbx r12 r13 r14 r15 :=
  ⟨Eq.trans (holds.agrees.agree (.reg 3) h3 rfl) old.rbx,
   Eq.trans (holds.agrees.agree (.reg 12) h12 rfl) old.r12,
   Eq.trans (holds.agrees.agree (.reg 13) h13 rfl) old.r13,
   Eq.trans (holds.agrees.agree (.reg 14) h14 rfl) old.r14,
   Eq.trans (holds.agrees.agree (.reg 15) h15 rfl) old.r15,
   Eq.trans (holds.agrees.agree (.reg 4) h4 rfl) old.rsp⟩

private theorem repStos_reg_not_mem {s : KernelState} {width pc len} (g : BitVec 5)
    (h1 : g ≠ 1) (h7 : g ≠ 7) :
    Component.reg g ∉ (repStosStepEffect width pc len s).components := by
  unfold repStosStepEffect
  split
  · simp [Effect.components]; exact ⟨h7, h1⟩
  · simp [repStosIterEffect, Effect.components]; exact ⟨h7, h1⟩

private theorem calleeRegs_of_repStos {s u rbx r12 r13 r14 r15 width pc len}
    (holds : (repStosStepEffect width pc len s).Holds (clearRep s) (clearRep u))
    (old : MemsetCalleeRegs s rbx r12 r13 r14 r15) :
    MemsetCalleeRegs u rbx r12 r13 r14 r15 := by
  have ag : ∀ (g : BitVec 5), g ≠ 1 → g ≠ 7 → u.GPR[gprIndex g] = s.GPR[gprIndex g] := fun g h1 h7 =>
    holds.agrees.agree (.reg g) (repStos_reg_not_mem g h1 h7) rfl
  exact ⟨Eq.trans (ag 3 (by decide) (by decide)) old.rbx,
    Eq.trans (ag 12 (by decide) (by decide)) old.r12,
    Eq.trans (ag 13 (by decide) (by decide)) old.r13,
    Eq.trans (ag 14 (by decide) (by decide)) old.r14,
    Eq.trans (ag 15 (by decide) (by decide)) old.r15,
    Eq.trans (ag 4 (by decide) (by decide)) old.rsp⟩

private theorem memset_ret_regs {h s i u es rbx r12 r13 r14 r15} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = 0x406714) (old : MemsetCalleeRegs s rbx r12 r13 r14 r15)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .rbx = rbx ∧ u.regValue .r12 = r12 ∧ u.regValue .r13 = r13 ∧
    u.regValue .r14 = r14 ∧ u.regValue .r15 = r15 := by
  have gate := m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)
  have site : s.RIP ∈ retGuardRows.map RetGuardRow.pc := by rw [pc]; decide +kernel
  obtain ⟨r, _, atPC⟩ := List.mem_map.mp site
  have pre := r.pre gate atPC.symm i
  obtain ⟨task, live, _⟩ := m.user active
  have text : ∀ x ∈ codeRange s.RIP [0xc3], x ∈ Img.code := by
    rw [pc]
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x6714 1 <;> decide +kernel
  have fetch := m.fetch active text
  obtain ⟨code, low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  obtain ⟨v, step, _, holds, _⟩ := engineStep_of_stepExact s pid1 task i live
    (gate.ready (by rw [pc]; decide) i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
    (refusal_of_codeAt s [0xc3] (by decide) code low)
  cases (Step.Result.next.inj (step.symm.trans run)).1
  exact ⟨Eq.trans (holds.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl) old.rbx,
    Eq.trans (holds.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl) old.r12,
    Eq.trans (holds.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl) old.r13,
    Eq.trans (holds.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl) old.r14,
    Eq.trans (holds.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl) old.r15⟩

/-- One `.run` step inside `f_4066d0` (`memset`), preserving all callee-saved registers, all bytes
outside `[dst .. dst + count)`, and returning cleanly to `retPC` at `0x406714`. -/
theorem memset_run_step {h s w i u es dst count retPC rbx r12 r13 r14 r15}
    (inv : Invariant installed h s w) (solo : Solo pid1 s)
    (bound : dst + count < 2^64) (disjSlot : ∀ j < 8, 0x4479c8 + j < dst ∨ dst + count ≤ 0x4479c8 + j)
    (st : MemsetStage dst count s) (regs : MemsetCalleeRegs s rbx r12 r13 r14 r15)
    (sw : SlotWord s retPC) (run : Engine.step P s (.run i) = .next u es) :
    (Solo pid1 u ∧ MemsetStage dst count u ∧ MemsetCalleeRegs u rbx r12 r13 r14 r15 ∧
      SlotWord u retPC ∧ stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] ∧
      u.external.tasks = s.external.tasks ∧ u.external.current = s.external.current ∧
      u.external.spaces = s.external.spaces ∧ u.external.fileTables = s.external.fileTables ∧
      u.external.openFiles = s.external.openFiles ∧ u.external.pipes = s.external.pipes ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      ∀ addr, (addr < dst ∨ dst + count ≤ addr) → Control.gateByte u addr = Control.gateByte s addr) ∨
    (Solo pid1 u ∧ u.RIP = retPC ∧ u.regValue .rsp = 0x4479d0 ∧
      u.regValue .rbx = rbx ∧ u.regValue .r12 = r12 ∧ u.regValue .r13 = r13 ∧
      u.regValue .r14 = r14 ∧ u.regValue .r15 = r15 ∧
      u.external = s.external ∧ stackChange ⟨s, .run i, u, es⟩ = .pop ∧ es = []) := by
  have active := selected_of_solo_prep solo
  have m := inv.endpoint.refined.machine
  have finishReg : ∀ (ext : u.external = s.external) (stU : MemsetStage dst count u)
      (regsU : MemsetCalleeRegs u rbx r12 r13 r14 r15)
      (sc : stackChange ⟨s, .run i, u, []⟩ = .keep) (hes : es = []),
      (Solo pid1 u ∧ MemsetStage dst count u ∧ MemsetCalleeRegs u rbx r12 r13 r14 r15 ∧
        SlotWord u retPC ∧ stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] ∧
        u.external.tasks = s.external.tasks ∧ u.external.current = s.external.current ∧
        u.external.spaces = s.external.spaces ∧ u.external.fileTables = s.external.fileTables ∧
        u.external.openFiles = s.external.openFiles ∧ u.external.pipes = s.external.pipes ∧
        u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
        ∀ addr, (addr < dst ∨ dst + count ≤ addr) → Control.gateByte u addr = Control.gateByte s addr) := by
    rintro ext stU regsU sc rfl
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]), stU, regsU, sw.of_external_eq ext,
      sc, rfl, congrArg (·.tasks) ext, congrArg (·.current) ext, congrArg (·.spaces) ext,
      congrArg (·.fileTables) ext, congrArg (·.openFiles) ext, congrArg (·.pipes) ext,
      congrArg (·.drivers.nsmRequests) ext, fun _ _ => by simp only [Control.gateByte, ext]⟩
  have keepOfNoWrite : ∀ (row : DeadlinesGateSite) (atPC : s.RIP = row.pc)
      (nowr : ((row.effect (attemptState s i.bits)).writes).flatMap writeBytes = [])
      (hkeep : gateKeepsFrames row.pc.toNat = true),
      (row.effect (attemptState s i.bits)).Holds s u ∧ u.external = s.external ∧
      stackChange ⟨s, .run i, u, []⟩ = .keep ∧ es = [] := by
    intro row atPC nowr hkeep
    obtain ⟨holds, ext, _, rfl⟩ := row.no_mem_writes_ext m active atPC nowr run
    exact ⟨holds, ext, stackChange_of_keepPC (by rw [atPC]; exact hkeep), rfl⟩
  have rep_away : ∀ (p : DlMemsetRep) (hlo : dst ≤ (s.regValue .rdi).toNat)
      (hhi : (s.regValue .rcx).toNat > 0 → (s.regValue .rdi).toNat + p.width ≤ dst + count)
      (stores : pid1Stores s i = ((repStosStepEffect (8*p.width) p.pc p.code.length (attemptState s i.bits)).writes).flatMap writeBytes)
      (addr : Nat) (hout : addr < dst ∨ dst + count ≤ addr),
      ∀ x ∈ pid1Stores s i, x.1 ≠ addr := by
    intro p hlo hhi stores addr hout x hx
    rw [stores] at hx
    unfold repStosStepEffect at hx
    split at hx
    · simp [writeBytes] at hx
    · rename_i hrcx
      simp only [repStosIterEffect, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, writeBytes] at hx
      have hpos : (s.regValue .rcx).toNat > 0 := by
        have hne : (s.regValue .rcx).toNat ≠ 0 := fun h0 => hrcx (BitVec.eq_of_toNat_eq h0)
        omega
      have hhi' := hhi hpos
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      have ha' := List.mem_range.mp ha
      have hdiv : 8 * p.width / 8 = p.width := Nat.mul_div_cancel_left _ (by decide)
      rw [hdiv] at ha'
      have hadd : (Operand.read (attemptState s i.bits) rdi + BitVec.ofNat 64 a).toNat =
          (s.regValue .rdi).toNat + a := by
        change (s.regValue .rdi + BitVec.ofNat 64 a).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      change (Operand.read (attemptState s i.bits) rdi + BitVec.ofNat 64 a).toNat ≠ addr
      rw [hadd]
      omega
  have rep_iter_regs : ∀ (p : DlMemsetRep)
      (holds : (repStosStepEffect (8*p.width) p.pc p.code.length (attemptState s i.bits)).Holds (clearRep s) (clearRep u))
      (hrcx : (attemptState s i.bits).GPR[gprIndex 1] ≠ 0)
      (hlo : dst ≤ (s.regValue .rdi).toNat)
      (hhi : (s.regValue .rdi).toNat + p.width ≤ dst + count),
      u.RIP = (if (s.regValue .rcx).toNat = 1 then p.pc + BitVec.ofNat 64 p.code.length else p.pc) ∧
      (u.regValue .rdi).toNat = (s.regValue .rdi).toNat + p.width ∧
      (u.regValue .rcx).toNat = (s.regValue .rcx).toNat - 1 := by
    intro p holds hrcx hlo hhi
    have hpos : 0 < (s.regValue .rcx).toNat := by
      have hne : (s.regValue .rcx).toNat ≠ 0 := fun h0 => hrcx (BitVec.eq_of_toNat_eq h0)
      omega
    unfold repStosStepEffect at holds
    split at holds
    · rename_i h0; exact (hrcx h0).elim
    · have hdiv : 8 * p.width / 8 = p.width := Nat.mul_div_cancel_left _ (by decide)
      have urip : u.RIP = (if (s.regValue .rcx).toNat = 1 then p.pc + BitVec.ofNat 64 p.code.length else p.pc) := by
        have h := holds.rip
        change u.RIP = (if s.regValue .rcx - 1 = 0 then p.pc + BitVec.ofNat 64 p.code.length else p.pc) at h
        have hiff : (s.regValue .rcx - 1 = 0) ↔ ((s.regValue .rcx).toNat = 1) := by
          constructor
          · intro h0
            have hsub := congrArg BitVec.toNat h0
            rw [BitVec.toNat_sub_of_le (by show 1 ≤ (s.regValue .rcx).toNat; omega)] at hsub
            simp at hsub; omega
          · intro h1
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by show 1 ≤ (s.regValue .rcx).toNat; omega)]
            simp [h1]
        rw [h]; by_cases hc : (s.regValue .rcx).toNat = 1
        · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (fun h0 => hc (hiff.mp h0)), ite_eq_right hc]
      have hw := holds.writes
      have urdi : (u.regValue .rdi).toNat = (s.regValue .rdi).toNat + p.width := by
        have h1 : u.regValue .rdi = s.regValue .rdi + BitVec.ofNat 64 p.width := by
          have h := hw.1
          change u.regValue .rdi = s.regValue .rdi + BitVec.ofNat 64 (8 * p.width / 8) at h
          rwa [hdiv] at h
        rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
        have hpw : p.width < 2^64 := by cases p <;> decide
        rw [Nat.mod_eq_of_lt hpw, Nat.mod_eq_of_lt (by omega)]
      have urcx : (u.regValue .rcx).toNat = (s.regValue .rcx).toNat - 1 := by
        have h2 : u.regValue .rcx = s.regValue .rcx - 1 := hw.2.1
        rw [h2, BitVec.toNat_sub_of_le (by show 1 ≤ (s.regValue .rcx).toNat; omega)]; simp
      exact ⟨urip, urdi, urcx⟩
  have rep_zero_regs : ∀ (p : DlMemsetRep)
      (holds : (repStosStepEffect (8*p.width) p.pc p.code.length (attemptState s i.bits)).Holds (clearRep s) (clearRep u))
      (hrcx : (attemptState s i.bits).GPR[gprIndex 1] = 0),
      u.RIP = p.pc + BitVec.ofNat 64 p.code.length ∧ u.regValue .rdi = s.regValue .rdi := by
    intro p holds hrcx
    unfold repStosStepEffect at holds
    split at holds
    · exact ⟨holds.rip, holds.writes.1⟩
    · rename_i hne; exact (hne hrcx).elim
  cases st with
  | at0 hpc hrdi hrdx =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066d0 hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow4066d0, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : u.regValue .r8 = s.regValue .rdx := holds.writes
    exact finishReg ext (.at1 holds.rip (by rw [urdi]; exact hrdi) (by rw [ur8]; exact hrdx))
      (calleeRegs_of_effect holds regs
        (by simp [msRow4066d0, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d0, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d0, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d0, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d0, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d0, DeadlinesGateSite.ofModels]; decide)) sc hes
  | at1 hpc hrdi hr8 =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066d3 hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow4066d3, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (by simp [msRow4066d3, DeadlinesGateSite.ofModels]; decide) rfl
    exact finishReg ext (.at2 holds.rip (by rw [urdi]; exact hrdi) (by rw [ur8]; exact hr8))
      (calleeRegs_of_effect holds regs
        (by simp [msRow4066d3, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d3, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d3, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d3, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d3, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d3, DeadlinesGateSite.ofModels]; decide)) sc hes
  | at2 hpc hrdi hr8 =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066d6 hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow4066d6, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (by simp [msRow4066d6, DeadlinesGateSite.ofModels]; decide) rfl
    exact finishReg ext (.at3 holds.rip (by rw [urdi]; exact hrdi) (by rw [ur8]; exact hr8))
      (calleeRegs_of_effect holds regs
        (by simp [msRow4066d6, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d6, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d6, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d6, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d6, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066d6, DeadlinesGateSite.ofModels]; decide)) sc hes
  | at3 hpc hrdi hr8 =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066da hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow4066da, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (by simp [msRow4066da, DeadlinesGateSite.ofModels]; decide) rfl
    exact finishReg ext (.at4 holds.rip (by rw [urdi]; exact hrdi) (by rw [ur8]; exact hr8))
      (calleeRegs_of_effect holds regs
        (by simp [msRow4066da, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066da, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066da, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066da, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066da, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066da, DeadlinesGateSite.ofModels]; decide)) sc hes
  | at4 hpc hrdi hr8 =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066e4 hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow4066e4, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (by simp [msRow4066e4, DeadlinesGateSite.ofModels]; decide) rfl
    exact finishReg ext (.at5 holds.rip (by rw [urdi]; exact hrdi) (by rw [ur8]; exact hr8))
      (calleeRegs_of_effect holds regs
        (by simp [msRow4066e4, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066e4, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066e4, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066e4, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066e4, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066e4, DeadlinesGateSite.ofModels]; decide)) sc hes
  | at5 hpc hrdi hr8 =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066e8 hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow4066e8, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (by simp [msRow4066e8, DeadlinesGateSite.ofModels]; decide) rfl
    exact finishReg ext (.at6 holds.rip (by rw [urdi]; exact hrdi) (by rw [ur8]; exact hr8))
      (calleeRegs_of_effect holds regs
        (by simp [msRow4066e8, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066e8, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066e8, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066e8, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066e8, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066e8, DeadlinesGateSite.ofModels]; decide)) sc hes
  | at6 hpc hrdi hr8 =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066ea hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow4066ea, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (by simp [msRow4066ea, DeadlinesGateSite.ofModels]; decide) rfl
    exact finishReg ext (.at7 holds.rip (by rw [urdi]; exact hrdi) (by rw [ur8]; exact hr8))
      (calleeRegs_of_effect holds regs
        (by simp [msRow4066ea, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066ea, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066ea, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066ea, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066ea, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066ea, DeadlinesGateSite.ofModels]; decide)) sc hes
  | at7 hpc hrdi hr8 =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066ec hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow4066ec, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (by simp [msRow4066ec, DeadlinesGateSite.ofModels]; decide) rfl
    exact finishReg ext (.at8 holds.rip (by rw [urdi]; exact hrdi) (by rw [ur8]; exact hr8))
      (calleeRegs_of_effect holds regs
        (by simp [msRow4066ec, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066ec, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066ec, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066ec, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066ec, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066ec, DeadlinesGateSite.ofModels]; decide)) sc hes
  | at8 hpc hrdi hr8 =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066ef hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow4066ef, DeadlinesGateSite.ofModels]) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (by simp [msRow4066ef, DeadlinesGateSite.ofModels]) rfl
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [msRow4066ef, DeadlinesGateSite.ofModels]) rfl
    have hcf : (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .r8).toNat < (u.regValue .rcx).toNat) := by
      rw [ur8, urcx]; exact holds.flags.1
    exact finishReg ext (.at9 holds.rip (by rw [urdi]; exact hrdi) (by rw [ur8]; exact hr8) hcf)
      (calleeRegs_of_effect holds regs
        (by simp [msRow4066ef, DeadlinesGateSite.ofModels])
        (by simp [msRow4066ef, DeadlinesGateSite.ofModels])
        (by simp [msRow4066ef, DeadlinesGateSite.ofModels])
        (by simp [msRow4066ef, DeadlinesGateSite.ofModels])
        (by simp [msRow4066ef, DeadlinesGateSite.ofModels])
        (by simp [msRow4066ef, DeadlinesGateSite.ofModels])) sc hes
  | at9 hpc hrdi hr8 hcf =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066f2 hpc rfl (by decide +kernel)
    left
    have cmovNotMem : ∀ (g : BitVec 5), g ≠ 1 →
        Component.reg g ∉ (msRow4066f2.effect (attemptState s i.bits)).components := by
      intro g hne
      change Component.reg g ∉ (cmovR64R64Effect 0x4066f2 4
        (gprNumber 0 (rexR 0x49) (modrmReg 0xc8)) (gprNumber 0 (rexB 0x49) (modrmRm 0xc8))
        (condHolds 2 (StatusFlags.ofRFLAGS (attemptState s i.bits).RFLAGS))
        (attemptState s i.bits)).components
      simp [cmovR64R64Effect, Effect.components]
      exact hne
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (cmovNotMem 7 (by decide)) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (cmovNotMem 8 (by decide)) rfl
    have urcxLe : (u.regValue .rcx).toNat ≤ count := by
      have hw : u.regValue .rcx = if condHolds 2 (StatusFlags.ofRFLAGS (attemptState s i.bits).RFLAGS) = true
          then s.regValue .r8 else s.regValue .rcx := holds.writes
      have hcond : condHolds 2 (StatusFlags.ofRFLAGS (attemptState s i.bits).RFLAGS) =
          decide ((s.regValue .r8).toNat < (s.regValue .rcx).toNat) := by
        simpa [attemptState, condHolds] using hcf
      rw [hw, hcond]
      by_cases hlt : (s.regValue .r8).toNat < (s.regValue .rcx).toNat
      · rw [decide_eq_true hlt, ite_eq_left rfl, hr8]; exact Nat.le_refl count
      · rw [decide_eq_false hlt, ite_eq_right (by decide)]; omega
    exact finishReg ext (.at10 holds.rip (by rw [urdi]; exact hrdi) (by rw [ur8]; exact hr8) urcxLe)
      (calleeRegs_of_effect holds regs
        (cmovNotMem 3 (by decide)) (cmovNotMem 12 (by decide)) (cmovNotMem 13 (by decide))
        (cmovNotMem 14 (by decide)) (cmovNotMem 15 (by decide)) (cmovNotMem 4 (by decide))) sc hes
  | at10 hpc hrdi hr8 hle =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066f6 hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow4066f6, DeadlinesGateSite.ofModels]; decide) rfl
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [msRow4066f6, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 - s.regValue .rcx := holds.writes
    have hsum : (u.regValue .rcx).toNat + (u.regValue .r8).toNat = count := by
      rw [urcx, ur8, BitVec.toNat_sub_of_le (by show (s.regValue .rcx).toNat ≤ (s.regValue .r8).toNat; omega)]
      omega
    exact finishReg ext (.at11 holds.rip (by rw [urdi]; exact hrdi) hsum)
      (calleeRegs_of_effect holds regs
        (by simp [msRow4066f6, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066f6, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066f6, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066f6, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066f6, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066f6, DeadlinesGateSite.ofModels]; decide)) sc hes
  | at11 hpc hrdi hsum =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066f9 hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow4066f9, DeadlinesGateSite.ofModels]; decide) rfl
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [msRow4066f9, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (by simp [msRow4066f9, DeadlinesGateSite.ofModels]; decide) rfl
    have ursi : u.regValue .rsi = u.regValue .r8 := holds.writes.trans ur8.symm
    exact finishReg ext (.at12 holds.rip (by rw [urdi]; exact hrdi) (by rw [urcx, ur8]; exact hsum) ursi)
      (calleeRegs_of_effect holds regs
        (by simp [msRow4066f9, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066f9, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066f9, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066f9, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066f9, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066f9, DeadlinesGateSite.ofModels]; decide)) sc hes
  | at12 hpc hrdi hsum hrsi =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow4066fc hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow4066fc, DeadlinesGateSite.ofModels]; decide) rfl
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [msRow4066fc, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (by simp [msRow4066fc, DeadlinesGateSite.ofModels]; decide) rfl
    have ursi : (u.regValue .rsi).toNat = (u.regValue .r8).toNat / 8 := by
      have hw := holds.writes
      change u.regValue .rsi = (s.regValue .rsi) >>> (3 : Nat) at hw
      rw [hw, hrsi, ur8, BitVec.toNat_ushiftRight]
      simp [Nat.shiftRight_eq_div_pow]
    exact finishReg ext (.at13 holds.rip (by rw [urdi]; exact hrdi) (by rw [urcx, ur8]; exact hsum) ursi)
      (calleeRegs_of_effect holds regs
        (by simp [msRow4066fc, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066fc, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066fc, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066fc, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066fc, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow4066fc, DeadlinesGateSite.ofModels]; decide)) sc hes
  | at13 hpc hrdi hsum hrsi =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow406700 hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow406700, DeadlinesGateSite.ofModels]; decide) rfl
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [msRow406700, DeadlinesGateSite.ofModels]; decide) rfl
    have ursi : u.regValue .rsi = s.regValue .rsi :=
      holds.agrees.agree (.reg 6) (by simp [msRow406700, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : (u.regValue .r8).toNat = (s.regValue .r8).toNat % 8 := by
      have hw := holds.writes
      change u.regValue .r8 = (((s.regValue .r8).setWidth 32 &&& BitVec.signExtend 32 (7 : BitVec 8)).setWidth 64) at hw
      rw [hw]
      have h7 : BitVec.signExtend 32 (7 : BitVec 8) = BitVec.ofNat 32 7 := by decide
      rw [h7]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
      have hmod : ((s.regValue .r8).toNat % 2^32 &&& 7) = (s.regValue .r8).toNat % 8 := by
        rw [show (7 : Nat) = 2^3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        omega
      rw [hmod]
      exact Nat.mod_eq_of_lt (by omega)
    have hal : (u.regValue .rdi).toNat + (u.regValue .rcx).toNat + 8 * (u.regValue .rsi).toNat +
        (u.regValue .r8).toNat = dst + count := by
      rw [urdi, hrdi, urcx, ursi, ur8, hrsi]; omega
    exact finishReg ext (.align holds.rip (by rw [urdi, hrdi]; omega) hal)
      (calleeRegs_of_effect holds regs
        (by simp [msRow406700, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406700, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406700, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406700, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406700, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406700, DeadlinesGateSite.ofModels]; decide)) sc hes
  | align hpc hlo hsum =>
    obtain ⟨holds, ext, stores, rfl⟩ := dl_memset_stos_step m active .align hpc i run
    left
    have su : Solo pid1 u := solo.of_tables (by unfold KernelTables; rw [ext])
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have ursi : u.regValue .rsi = s.regValue .rsi :=
      holds.agrees.agree (.reg 6) (repStos_reg_not_mem 6 (by decide) (by decide)) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (repStos_reg_not_mem 8 (by decide) (by decide)) rfl
    have haway := rep_away .align hlo (fun hpos => by simp [DlMemsetRep.width]; omega) stores
    have swU : SlotWord u retPC := sw.of_store_list m active ext (fun j hj => haway _ (disjSlot j hj))
    have stU : MemsetStage dst count u := by
      by_cases hrcx : (attemptState s i.bits).GPR[gprIndex 1] = 0
      · obtain ⟨urip, urdi⟩ := rep_zero_regs .align holds hrcx
        have h0 : (s.regValue .rcx).toNat = 0 := congrArg BitVec.toNat hrcx
        exact .toWords urip (by rw [urdi]; exact hlo) (by rw [urdi, ursi, ur8]; omega)
      · have hpos : 0 < (s.regValue .rcx).toNat := by
          have : (s.regValue .rcx).toNat ≠ 0 := fun h0 => hrcx (BitVec.eq_of_toNat_eq h0); omega
        obtain ⟨urip, urdi, urcx⟩ := rep_iter_regs .align holds hrcx hlo (by simp [DlMemsetRep.width]; omega)
        simp [DlMemsetRep.width] at urdi
        by_cases h1 : (s.regValue .rcx).toNat = 1
        · rw [ite_eq_left h1] at urip
          exact .toWords urip (by omega) (by rw [urdi, ursi, ur8]; omega)
        · rw [ite_eq_right h1] at urip
          exact .align urip (by omega) (by rw [urdi, urcx, ursi, ur8]; omega)
    exact ⟨su, stU, calleeRegs_of_repStos holds regs, swU, sc, rfl,
      by rw [ext], by rw [ext], by rw [ext], by rw [ext], by rw [ext], by rw [ext], by rw [ext],
      fun addr hout => gateByte_of_store_list m active ext (haway addr hout)⟩
  | toWords hpc hlo hsum =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow406706 hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow406706, DeadlinesGateSite.ofModels]; decide) rfl
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (by simp [msRow406706, DeadlinesGateSite.ofModels]; decide) rfl
    have urcx : u.regValue .rcx = s.regValue .rsi := holds.writes
    exact finishReg ext (.words holds.rip (by rw [urdi]; exact hlo) (by rw [urdi, urcx, ur8]; exact hsum))
      (calleeRegs_of_effect holds regs
        (by simp [msRow406706, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406706, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406706, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406706, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406706, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406706, DeadlinesGateSite.ofModels]; decide)) sc hes
  | words hpc hlo hsum =>
    obtain ⟨holds, ext, stores, rfl⟩ := dl_memset_stos_step m active .words hpc i run
    left
    have su : Solo pid1 u := solo.of_tables (by unfold KernelTables; rw [ext])
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have ur8 : u.regValue .r8 = s.regValue .r8 :=
      holds.agrees.agree (.reg 8) (repStos_reg_not_mem 8 (by decide) (by decide)) rfl
    have haway := rep_away .words hlo (fun hpos => by simp [DlMemsetRep.width]; omega) stores
    have swU : SlotWord u retPC := sw.of_store_list m active ext (fun j hj => haway _ (disjSlot j hj))
    have stU : MemsetStage dst count u := by
      by_cases hrcx : (attemptState s i.bits).GPR[gprIndex 1] = 0
      · obtain ⟨urip, urdi⟩ := rep_zero_regs .words holds hrcx
        have h0 : (s.regValue .rcx).toNat = 0 := congrArg BitVec.toNat hrcx
        exact .toTail urip (by rw [urdi]; exact hlo) (by rw [urdi, ur8]; omega)
      · have hpos : 0 < (s.regValue .rcx).toNat := by
          have : (s.regValue .rcx).toNat ≠ 0 := fun h0 => hrcx (BitVec.eq_of_toNat_eq h0); omega
        obtain ⟨urip, urdi, urcx⟩ := rep_iter_regs .words holds hrcx hlo (by simp [DlMemsetRep.width]; omega)
        simp [DlMemsetRep.width] at urdi
        by_cases h1 : (s.regValue .rcx).toNat = 1
        · rw [ite_eq_left h1] at urip
          exact .toTail urip (by omega) (by rw [urdi, ur8]; omega)
        · rw [ite_eq_right h1] at urip
          exact .words urip (by omega) (by rw [urdi, urcx, ur8]; omega)
    exact ⟨su, stU, calleeRegs_of_repStos holds regs, swU, sc, rfl,
      by rw [ext], by rw [ext], by rw [ext], by rw [ext], by rw [ext], by rw [ext], by rw [ext],
      fun addr hout => gateByte_of_store_list m active ext (haway addr hout)⟩
  | toTail hpc hlo hsum =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow40670c hpc rfl (by decide +kernel)
    left
    have urdi : u.regValue .rdi = s.regValue .rdi :=
      holds.agrees.agree (.reg 7) (by simp [msRow40670c, DeadlinesGateSite.ofModels]; decide) rfl
    have urcx : u.regValue .rcx = s.regValue .r8 := holds.writes
    exact finishReg ext (.tail holds.rip (by rw [urdi]; exact hlo) (by rw [urdi, urcx]; exact hsum))
      (calleeRegs_of_effect holds regs
        (by simp [msRow40670c, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow40670c, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow40670c, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow40670c, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow40670c, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow40670c, DeadlinesGateSite.ofModels]; decide)) sc hes
  | tail hpc hlo hsum =>
    obtain ⟨holds, ext, stores, rfl⟩ := dl_memset_stos_step m active .tail hpc i run
    left
    have su : Solo pid1 u := solo.of_tables (by unfold KernelTables; rw [ext])
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have haway := rep_away .tail hlo (fun hpos => by simp [DlMemsetRep.width]; omega) stores
    have swU : SlotWord u retPC := sw.of_store_list m active ext (fun j hj => haway _ (disjSlot j hj))
    have stU : MemsetStage dst count u := by
      by_cases hrcx : (attemptState s i.bits).GPR[gprIndex 1] = 0
      · obtain ⟨urip, _⟩ := rep_zero_regs .tail holds hrcx
        exact .epilogue urip
      · have hpos : 0 < (s.regValue .rcx).toNat := by
          have : (s.regValue .rcx).toNat ≠ 0 := fun h0 => hrcx (BitVec.eq_of_toNat_eq h0); omega
        obtain ⟨urip, urdi, urcx⟩ := rep_iter_regs .tail holds hrcx hlo (by simp [DlMemsetRep.width]; omega)
        simp [DlMemsetRep.width] at urdi
        by_cases h1 : (s.regValue .rcx).toNat = 1
        · rw [ite_eq_left h1] at urip
          exact .epilogue urip
        · rw [ite_eq_right h1] at urip
          exact .tail urip (by omega) (by rw [urdi, urcx]; omega)
    exact ⟨su, stU, calleeRegs_of_repStos holds regs, swU, sc, rfl,
      by rw [ext], by rw [ext], by rw [ext], by rw [ext], by rw [ext], by rw [ext], by rw [ext],
      fun addr hout => gateByte_of_store_list m active ext (haway addr hout)⟩
  | epilogue hpc =>
    obtain ⟨holds, ext, sc, hes⟩ := keepOfNoWrite msRow406711 hpc rfl (by decide +kernel)
    left
    exact finishReg ext (.atRet holds.rip)
      (calleeRegs_of_effect holds regs
        (by simp [msRow406711, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406711, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406711, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406711, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406711, DeadlinesGateSite.ofModels]; decide)
        (by simp [msRow406711, DeadlinesGateSite.ofModels]; decide)) sc hes
  | atRet hpc =>
    right
    obtain ⟨ord, pop, urip, ursp, ext⟩ := gate_ret_execution m active
      (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide) run
    have hes : es = [] := (Step.Result.next.inj (run.symm.trans ord.step)).2
    have htop : stackTop s = retPC := sw.stackTop_eq active regs.rsp
    have hsp : u.regValue .rsp = 0x4479d0 := by
      change stackPtr u = 0x4479d0
      rw [ursp]; change s.regValue .rsp + 8 = 0x4479d0; rw [regs.rsp]; decide
    obtain ⟨hrbx, hr12, hr13, hr14, hr15⟩ := memset_ret_regs m active hpc regs run
    exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]), urip.trans htop, hsp,
      hrbx, hr12, hr13, hr14, hr15, ext, pop, hes⟩

end ProvableZdr.Gate.Proof.Launch
