import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepRows
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepCalls
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall

/-! # Request-prep forward simulation, Part 1 (`0x402bdf..0x402c68` + `memset` #1/#2 + `pipe2` #1/#2/#3)

Tracks PID 1 from entry at `0x402bdf` (`rbx = 0x44e040`, `rsp = 0x4479d0`) through:
* `0x402bdf..0x402c16` + `memset` #1 (`0x5510f5`, `0x361d`)
* `pipe2` #1 (`0x451080`), #2 (`0x451088`), #3 (`0x451090`) via `f_400100`
* `0x402c4d..0x402c62` + `memset` #2 (`0x447bb0`, `0x3fe`)

On any failing `pipe2`, branches cleanly to `0x4036ab` with `StartingPost` (`setupFailed = true`).
On all three succeeding, lands at `0x402c68` with `r12 = 0x447bb0`, `r13 = 0`, `PipesState h 3 id0`,
and `Pipe0Slot s id0 fd0`. Also exports the shared stack-frame, monitor, flag, and low-byte
helpers consumed by `DeadlinesPrepBody.lean`. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.Lift CryptoBridge CallSetup

/-! ## Call-stack frame hygiene (`NoPrepFrames` / `HasPrepFrame`) -/

/-- No live frame on `callStack h` has a continuation inside `prepContPCs`. -/
def NoPrepFrames (h : List Edge) : Prop :=
  ∀ f ∈ callStack h, f.continuation.toNat ∉ prepContPCs

/-- `callStack h` has one top frame for a callee invoked from `prepPCs` (`retPC`), above a
clean tail satisfying `NoPrepFrames`. -/
def HasPrepFrame (h : List Edge) (retPC : BitVec 64) : Prop :=
  ∃ f tail, callStack h = f :: tail ∧ f.continuation = retPC ∧
    ∀ g ∈ tail, g.continuation.toNat ∉ prepContPCs

theorem NoPrepFrames.of_keep {h e} (nf : NoPrepFrames h) (sc : stackChange e = .keep) :
    NoPrepFrames (h ++ [e]) := by
  intro f hf
  rw [callStack_snoc, sc] at hf
  exact nf f hf

theorem HasPrepFrame.of_push {h e f retPC} (nf : NoPrepFrames h)
    (sc : stackChange e = .push f) (hcont : f.continuation = retPC) :
    HasPrepFrame (h ++ [e]) retPC := by
  refine ⟨f, callStack h, ?_, hcont, nf⟩
  rw [callStack_snoc, sc]; rfl

theorem HasPrepFrame.of_keep {h e retPC} (hf : HasPrepFrame h retPC) (sc : stackChange e = .keep) :
    HasPrepFrame (h ++ [e]) retPC := by
  obtain ⟨f, tail, hcs, hcont, htail⟩ := hf
  refine ⟨f, tail, ?_, hcont, htail⟩
  rw [callStack_snoc, sc]; exact hcs

theorem NoPrepFrames.of_pop {h e retPC} (hf : HasPrepFrame h retPC) (sc : stackChange e = .pop) :
    NoPrepFrames (h ++ [e]) := by
  obtain ⟨f, tail, hcs, _, htail⟩ := hf
  intro g hg
  rw [callStack_snoc, sc, hcs] at hg
  exact htail g hg

/-! ## Monitor summaries (`PipesState`, `StartingPost`) and silent-step preservation -/

/-- Monitor summary after `k ∈ {1, 2, 3}` successful `pipe2` calls. -/
def PipesState (h : List Edge) (k : Nat) (id0 : PipeId) : Prop :=
  ∃ keys i q,
    (monAt installed h).session.phase = .starting keys i ∧
    (monAt installed h).attempts[i]? = some q ∧
    k ≤ q.pipes.size ∧
    (q.pipes.size = k → q.pipes[0]? = some id0) ∧
    (k = 3 → q.pipes.size = 3 ∧ q.pipes[0]? = some id0)

/-- Final monitor summary entering `toClock` (`0x4036a8..0x4036d3`) and `0x4036db`. -/
def StartingPost (h : List Edge) : Prop :=
  ∃ keys i,
    (monAt installed h).session.phase = .starting keys i ∧
    ∀ q, (monAt installed h).attempts[i]? = some q →
      q.setupFailed = false → q.pipes.size = 3 ∧ q.inputClosed = true

theorem monAt_silent_fields {h e s' w'}
    (inv' : Invariant installed (h ++ [e]) s' w')
    (noCall : e.call = none) (nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    (monAt installed (h ++ [e])).session = (monAt installed h).session ∧
      (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts := by
  have hm := monAt_snoc_silent noCall (nsm_silent nsm) inv'.endpoint.monitor
  rw [hm]; exact ⟨rfl, rfl⟩

theorem PipesState.of_silent {h e s' w' k id0}
    (inv' : Invariant installed (h ++ [e]) s' w')
    (noCall : e.call = none) (nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (ps : PipesState h k id0) : PipesState (h ++ [e]) k id0 := by
  obtain ⟨hs, ha⟩ := monAt_silent_fields inv' noCall nsm
  obtain ⟨keys, i, q, hph, hq, hle, h0, h3⟩ := ps
  exact ⟨keys, i, q, hs ▸ hph, ha ▸ hq, hle, h0, h3⟩

theorem StartingPost.of_silent {h e s' w'}
    (inv' : Invariant installed (h ++ [e]) s' w')
    (noCall : e.call = none) (nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (sp : StartingPost h) : StartingPost (h ++ [e]) := by
  obtain ⟨hs, ha⟩ := monAt_silent_fields inv' noCall nsm
  obtain ⟨keys, i, hph, hq⟩ := sp
  exact ⟨keys, i, hs ▸ hph, fun q h => hq q (ha ▸ h)⟩

theorem StartingPost.of_setupFailed {h keys i q}
    (hph : (monAt installed h).session.phase = .starting keys i)
    (hq : (monAt installed h).attempts[i]? = some q) (hfail : q.setupFailed = true) :
    StartingPost h :=
  ⟨keys, i, hph, fun q' hq' hnf => by
    obtain rfl := Option.some.inj (hq'.symm.trans hq)
    rw [hfail] at hnf; cases hnf⟩

theorem StartingPost.of_closed {h keys i q}
    (hph : (monAt installed h).session.phase = .starting keys i)
    (hq : (monAt installed h).attempts[i]? = some q)
    (hsz : q.pipes.size = 3) (hcl : q.inputClosed = true) :
    StartingPost h :=
  ⟨keys, i, hph, fun q' hq' _ => by
    obtain rfl := Option.some.inj (hq'.symm.trans hq)
    exact ⟨hsz, hcl⟩⟩

/-! ## Shared `Solo`, `Pipe0Slot`, flag, and low-byte helpers -/

theorem solo_of_quietView {s u} (qv : PrepQuietView s u) (solo : Solo pid1 s) : Solo pid1 u := by
  obtain ⟨t, ht, hp⟩ := solo.user
  exact ⟨qv.view.current.trans solo.current,
    ⟨t, by simpa only [KernelData.task?, qv.view.tasks] using ht, hp⟩,
    fun tid t' ht' => solo.only tid t' (by simpa only [KernelData.task?, qv.view.tasks] using ht'),
    solo.zombies.of_processes qv.view.processes⟩

theorem Pipe0Slot.of_fields {s u id0 fd0} (p : Pipe0Slot s id0 fd0)
    (_hft : u.external.fileTables = s.external.fileTables)
    (hof : u.external.openFiles = s.external.openFiles)
    (hpp : u.external.pipes = s.external.pipes)
    (hgb : ∀ j < 4, Control.gateByte u (0x451084 + j) = Control.gateByte s (0x451084 + j))
    (hfd : ∀ fd f, descriptorFile? s pid1 fd = some f → descriptorFile? u pid1 fd = some f) :
    Pipe0Slot u id0 fd0 := by
  obtain ⟨wrF, wrAt, wrT, wrW⟩ := p.wrExist
  obtain ⟨rdO, rdF, rdAt, rdT, rdR⟩ := p.rdExist
  exact ⟨p.fd0Lt, fun j hj => (hgb j hj).trans (p.fd0Bytes j hj),
    ⟨wrF, hfd fd0 wrF wrAt, wrT, wrW⟩,
    ⟨rdO, rdF, by rw [hof]; exact rdAt, rdT, rdR⟩,
    by rw [KernelData.pipe?, hpp]; exact p.pipeEmpty⟩

theorem Pipe0Slot.of_memset {s u id0 fd0 dst count} (p : Pipe0Slot s id0 fd0)
    (ht : u.external.tasks = s.external.tasks)
    (hft : u.external.fileTables = s.external.fileTables)
    (hof : u.external.openFiles = s.external.openFiles)
    (hpp : u.external.pipes = s.external.pipes)
    (hgb : ∀ addr, (addr < dst ∨ dst + count ≤ addr) → Control.gateByte u addr = Control.gateByte s addr)
    (hdisj : ∀ j < 4, 0x451084 + j < dst ∨ dst + count ≤ 0x451084 + j) :
    Pipe0Slot u id0 fd0 :=
  p.of_fields hft hof hpp (fun j hj => hgb _ (hdisj j hj)) (fun fd f hf => by
    simpa only [descriptorFile?, KernelData.task?, KernelData.fileTable?, ht, hft, hof] using hf)

/-- Low 8 bits of a 64-bit value after `mergeGPR 8 b old`. -/
theorem mergeGPR8_extract (b : BitVec 8) (old : BitVec 64) :
    (mergeGPR 8 b old).extractLsb' 0 8 = b := by
  have h : mergeGPR 8 b old = X86.Runtime.setSlice old 0 8 b := by
    simp [mergeGPR]
  rw [h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, X86.Runtime.setSlice, show i < 64 by omega]
  rintro (h1 | h2)
  · simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat] at h1
    change (old.toNat >>> 8 <<< 8 % 2^64).testBit i = true at h1
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft] at h1
    simp [show ¬ 8 ≤ i by omega] at h1
  · simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat] at h2
    rw [Nat.mod_one, Nat.zero_mod, Nat.zero_testBit] at h2
    cases h2

/-- Flag extraction for `test_r64_r64`: `SF`, `ZF`, `OF` from `testFlags (v &&& v)`. -/
theorem testFlags_self_s_z_o {u : KernelState} {v : BitVec 64}
    (hf : (testFlags (v &&& v)).Allows (StatusFlags.ofRFLAGS u.RFLAGS)) :
    (StatusFlags.ofRFLAGS u.RFLAGS).SF = v.msb ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (v == 0) ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).OF = false := by
  have h1 : v &&& v = v := BitVec.and_self
  rw [h1] at hf
  exact ⟨hf.2.2.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2⟩

/-- Flag extraction for `test_r8_r8`: `ZF` from `testFlags (b &&& b)`. -/
theorem testFlags8_self_z {u : KernelState} {b : BitVec 8}
    (hf : (testFlags (b &&& b)).Allows (StatusFlags.ofRFLAGS u.RFLAGS)) :
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (b == 0) := by
  have h1 : b &&& b = b := BitVec.and_self
  rw [h1] at hf
  exact hf.2.2.2.1

/-- Flag extraction for `or_r8_r8`: `ZF` from `orFlags r`. -/
theorem orFlags8_z {u : KernelState} {r : BitVec 8}
    (hf : (orFlags r).Allows (StatusFlags.ofRFLAGS u.RFLAGS)) :
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (r == 0) :=
  hf.2.2.2.1

/-- Flag extraction for `cmp`/`sub`: `CF` and `ZF` from `StatusFlagsOutcome.ofStatusFlags (subSpec a b).2`. -/
theorem subSpec_flags {u : KernelState} {a b : BitVec 64}
    (hf : (StatusFlagsOutcome.ofStatusFlags (subSpec a b).2).Allows (StatusFlags.ofRFLAGS u.RFLAGS)) :
    (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide (a.toNat < b.toNat) ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (a == b) := by
  refine ⟨hf.1, ?_⟩
  have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (a - b == 0) := hf.2.2.2.1
  rw [hzf]
  cases h : (a == b) with
  | true =>
    have hab : a = b := eq_of_beq h
    subst hab; simp
  | false =>
    cases h2 : (a - b == 0) with
    | false => rfl
    | true =>
      have hab : a - b = 0 := eq_of_beq h2
      have eq : a = b := by
        have := congrArg (· + b) hab
        simpa [BitVec.sub_add_cancel] using this
      subst eq; simp at h

theorem cmpSpec_flags {u : KernelState} {a b : BitVec 64}
    (hf : (StatusFlagsOutcome.ofStatusFlags (cmpSpec a b)).Allows (StatusFlags.ofRFLAGS u.RFLAGS)) :
    (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide (a.toNat < b.toNat) ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (a == b) :=
  subSpec_flags hf

/-- Generic non-writing `DeadlinesGateSite` step wrapper. -/
theorem prep_pure_step {h s i u es} (row : DeadlinesGateSite)
    (m : Control.MachineControl h s) (solo : Solo pid1 s) (hpc : s.RIP = row.pc)
    (nowr : ((row.effect (attemptState s i.bits)).writes).flatMap writeBytes = [])
    (hkeep : gateKeepsFrames row.pc.toNat = true)
    (run : Engine.step P s (.run i) = .next u es) :
    (row.effect (attemptState s i.bits)).Holds s u ∧
      Solo pid1 u ∧ u.external = s.external ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] := by
  have active := selected_of_solo_prep solo
  obtain ⟨holds, ext, _, rfl⟩ := row.no_mem_writes_ext m active hpc nowr run
  have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (hpc ▸ hkeep)
  exact ⟨holds, solo.of_tables (by unfold KernelTables; rw [ext]), ext, sc, rfl⟩

/-- Generic writing `DeadlinesGateSite` step wrapper. -/
theorem prep_store_step {h s i u es} (row : DeadlinesGateSite)
    (m : Control.MachineControl h s) (solo : Solo pid1 s) (hpc : s.RIP = row.pc)
    (hkeep : gateKeepsFrames row.pc.toNat = true)
    (run : Engine.step P s (.run i) = .next u es) :
    (row.effect (attemptState s i.bits)).Holds s u ∧
      Solo pid1 u ∧
      u.external = {s.external with backing := (Cleanup.applyByteStores
        (LinuxUserProofs.Memory.space s.external) s.external.backing
        (((row.effect (attemptState s i.bits)).writes).flatMap writeBytes))} ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] := by
  have active := selected_of_solo_prep solo
  obtain ⟨holds, ext, _, rfl⟩ := row.step m active hpc run
  rw [row.stores_eq hpc] at ext
  have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (hpc ▸ hkeep)
  exact ⟨holds, solo.of_tables (by unfold KernelTables; rw [ext]), ext, sc, rfl⟩

/-! ## Part 1 stages (`0x402bdf` -> `0x402c68` or `0x4036ab`) -/

/-- Which of the three `pipe2` calls in request preparation is active. -/
inductive Pipe2Which where
  | first | second | third
  deriving DecidableEq

def Pipe2Which.fildes : Pipe2Which → BitVec 64
  | .first => 0x451080
  | .second => 0x451088
  | .third => 0x451090

def Pipe2Which.retPC : Pipe2Which → BitVec 64
  | .first => 0x402c1b
  | .second => 0x402c33
  | .third => 0x402c44

def Pipe2Which.nextCount : Pipe2Which → Nat
  | .first => 1
  | .second => 2
  | .third => 3

def Pipe2Which.priorMon (h : List Edge) (s : KernelState) : Pipe2Which → Prop
  | .first => True
  | .second => ∃ id0 fd0, PipesState h 1 id0 ∧ Pipe0Slot s id0 fd0
  | .third => ∃ id0 fd0, PipesState h 2 id0 ∧ Pipe0Slot s id0 fd0

theorem Pipe2Which.fildes_cases (w : Pipe2Which) :
    w.fildes = 0x451080 ∨ w.fildes = 0x451088 ∨ w.fildes = 0x451090 := by
  cases w <;> simp [Pipe2Which.fildes]

/-- Stages from `0x402bdf` through `pipe2` #1/#2/#3 and `memset` #2. -/
inductive PipeStage (h : List Edge) (s : KernelState) : Prop where
  | prePipe1 (solo : Solo pid1 s) (nf : NoPrepFrames h)
      (inPCs : s.RIP ∈ ([0x402bdf, 0x402be7, 0x402bee, 0x402bf5, 0x402bfa, 0x402bfc,
        0x402c02, 0x402c0c, 0x402c13, 0x402c16] : List (BitVec 64)))
      (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0)
      (hr14 : s.RIP ∈ ([0x402bee, 0x402bf5, 0x402bfa, 0x402bfc, 0x402c02, 0x402c0c, 0x402c13, 0x402c16] : List (BitVec 64)) →
        s.regValue .r14 = 0x451080)
      (hrdi1 : s.RIP ∈ ([0x402bf5, 0x402bfa, 0x402bfc] : List (BitVec 64)) → s.regValue .rdi = 0x5510f5)
      (hrdx1 : s.RIP ∈ ([0x402bfa, 0x402bfc] : List (BitVec 64)) → s.regValue .rdx = 0x361d)
      (hr15 : s.RIP ∈ ([0x402c13, 0x402c16] : List (BitVec 64)) → s.regValue .r15 = 0x451090)
      (hrdi2 : s.RIP = 0x402c16 → s.regValue .rdi = 0x451080)
  | inMemset1 (solo : Solo pid1 s) (hf : HasPrepFrame h 0x402c02)
      (ms : MemsetStage 0x5510f5 0x361d s) (sw : SlotWord s 0x402c02)
      (r12 r13 r15 : BitVec 64) (regs : MemsetCalleeRegs s 0x44e040 r12 r13 0x451080 r15)
  | inPipe2Pre (which : Pipe2Which) (solo : Solo pid1 s) (hf : HasPrepFrame h which.retPC)
      (st : Pipe2PreState which.fildes s) (sw : SlotWord s which.retPC) (pm : which.priorMon h s)
  | inPipe2Pending (which : Pipe2Which) (hf : HasPrepFrame h which.retPC)
      (pend : PendingPipe2 which.fildes which.retPC s) (pm : which.priorMon h s)
  | inPipe2Ret (which : Pipe2Which) (solo : Solo pid1 s) (hf : HasPrepFrame h which.retPC)
      (rip : s.RIP = 0x400117) (rbx : s.regValue .rbx = 0x44e040)
      (r15 : s.regValue .r15 = 0x451090) (rsp : s.regValue .rsp = 0x4479c8)
      (sw : SlotWord s which.retPC)
      (res : ((s.regValue .rax).msb = true ∧ StartingPost h) ∨
        (s.regValue .rax = 0 ∧ ∃ id0 fd0, PipesState h which.nextCount id0 ∧ Pipe0Slot s id0 fd0))
  | postPipe (which : Pipe2Which) (solo : Solo pid1 s) (nf : NoPrepFrames h)
      (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0)
      (r15 : s.regValue .r15 = 0x451090)
      (body :
        match which with
        | .first =>
            s.RIP ∈ ([0x402c1b, 0x402c1e, 0x402c21, 0x402c27, 0x402c2e] : List (BitVec 64)) ∧
            (s.RIP ∈ ([0x402c1b, 0x402c1e] : List (BitVec 64)) →
              ((s.regValue .rax).msb = true ∧ StartingPost h) ∨
              (s.regValue .rax = 0 ∧ ∃ id0 fd0, PipesState h 1 id0 ∧ Pipe0Slot s id0 fd0)) ∧
            (s.RIP = 0x402c21 →
              (condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = true ∧ StartingPost h) ∨
              (condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false ∧ ∃ id0 fd0, PipesState h 1 id0 ∧ Pipe0Slot s id0 fd0)) ∧
            (s.RIP ∈ ([0x402c27, 0x402c2e] : List (BitVec 64)) →
              ∃ id0 fd0, PipesState h 1 id0 ∧ Pipe0Slot s id0 fd0) ∧
            (s.RIP = 0x402c2e → s.regValue .rdi = 0x451088)
        | .second =>
            s.RIP ∈ ([0x402c33, 0x402c36, 0x402c3c, 0x402c3f] : List (BitVec 64)) ∧
            (s.RIP = 0x402c33 →
              ((s.regValue .rax).msb = true ∧ StartingPost h) ∨
              (s.regValue .rax = 0 ∧ ∃ id0 fd0, PipesState h 2 id0 ∧ Pipe0Slot s id0 fd0)) ∧
            (s.RIP = 0x402c36 →
              (condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = true ∧ StartingPost h) ∨
              (condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false ∧ ∃ id0 fd0, PipesState h 2 id0 ∧ Pipe0Slot s id0 fd0)) ∧
            (s.RIP ∈ ([0x402c3c, 0x402c3f] : List (BitVec 64)) →
              ∃ id0 fd0, PipesState h 2 id0 ∧ Pipe0Slot s id0 fd0) ∧
            (s.RIP = 0x402c3f → s.regValue .rdi = 0x451090)
        | .third =>
            s.RIP ∈ ([0x402c44, 0x402c47, 0x402c4d, 0x402c55, 0x402c58, 0x402c5d, 0x402c60, 0x402c62] : List (BitVec 64)) ∧
            (s.RIP = 0x402c44 →
              ((s.regValue .rax).msb = true ∧ StartingPost h) ∨
              (s.regValue .rax = 0 ∧ ∃ id0 fd0, PipesState h 3 id0 ∧ Pipe0Slot s id0 fd0)) ∧
            (s.RIP = 0x402c47 →
              (condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = true ∧ StartingPost h) ∨
              (condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false ∧ ∃ id0 fd0, PipesState h 3 id0 ∧ Pipe0Slot s id0 fd0)) ∧
            (s.RIP ∈ ([0x402c4d, 0x402c55, 0x402c58, 0x402c5d, 0x402c60, 0x402c62] : List (BitVec 64)) →
              ∃ id0 fd0, PipesState h 3 id0 ∧ Pipe0Slot s id0 fd0) ∧
            (s.RIP ∈ ([0x402c55, 0x402c58, 0x402c5d, 0x402c60, 0x402c62] : List (BitVec 64)) → s.regValue .r12 = 0x447bb0) ∧
            (s.RIP ∈ ([0x402c58, 0x402c5d, 0x402c60, 0x402c62] : List (BitVec 64)) → s.regValue .r13 = 0) ∧
            (s.RIP ∈ ([0x402c5d, 0x402c60, 0x402c62] : List (BitVec 64)) → s.regValue .rdx = 0x3fe) ∧
            (s.RIP ∈ ([0x402c60, 0x402c62] : List (BitVec 64)) → s.regValue .rdi = 0x447bb0))
  | inMemset2 (solo : Solo pid1 s) (hf : HasPrepFrame h 0x402c68)
      (ms : MemsetStage 0x447bb0 0x3fe s) (sw : SlotWord s 0x402c68)
      (r14 r15 : BitVec 64) (regs : MemsetCalleeRegs s 0x44e040 0x447bb0 0 r14 r15)
      (p3 : ∃ id0 fd0, PipesState h 3 id0 ∧ Pipe0Slot s id0 fd0)

/-- Entry from `rbxBody_run_step` at `0x402bdf` directly enters `PipeStage.prePipe1`. -/
theorem PipeStage.of_entry {h s} (solo : Solo pid1 s) (nf : NoPrepFrames h)
    (rip : s.RIP = 0x402bdf) (rbx : s.regValue .rbx = 0x44e040) (rsp : s.regValue .rsp = 0x4479d0) :
    PipeStage h s :=
  .prePipe1 solo nf (by rw [rip]; decide) rbx rsp
    (fun h => by rw [rip] at h; cases (by decide : ¬ (0x402bdf : BitVec 64) ∈ _) h)
    (fun h => by rw [rip] at h; cases (by decide : ¬ (0x402bdf : BitVec 64) ∈ _) h)
    (fun h => by rw [rip] at h; cases (by decide : ¬ (0x402bdf : BitVec 64) ∈ _) h)
    (fun h => by rw [rip] at h; cases (by decide : ¬ (0x402bdf : BitVec 64) ∈ _) h)
    (fun h => by rw [rip] at h; cases h)

/-- Preservation of `PipeStage` across a quiet interleaving (`PrepQuietView`, `call = none`, `stackChange = .keep`). -/
private theorem pipeStage_quiet {h s u w' d es}
    (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (qv : PrepQuietView s u) (noCall : (Edge.mk s d u es).call = none)
    (sc : stackChange ⟨s, d, u, es⟩ = .keep) (st : PipeStage h s) :
    PipeStage (h ++ [⟨s, d, u, es⟩]) u := by
  have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
  have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
  have hfl : u.RFLAGS = s.RFLAGS := congrArg (·.RFLAGS) qv.view.cpu
  have hps : ∀ {k id0}, PipesState h k id0 → PipesState (h ++ [⟨s, d, u, es⟩]) k id0 :=
    fun ps => ps.of_silent inv' noCall qv.nsm
  have hsp : StartingPost h → StartingPost (h ++ [⟨s, d, u, es⟩]) :=
    fun sp => sp.of_silent inv' noCall qv.nsm
  have hpm : ∀ {w : Pipe2Which}, w.priorMon h s → w.priorMon (h ++ [⟨s, d, u, es⟩]) u := by
    intro w pm
    cases w with
    | first => trivial
    | second =>
      obtain ⟨id0, fd0, ps, p0⟩ := pm
      exact ⟨id0, fd0, hps ps, p0.of_quietView qv⟩
    | third =>
      obtain ⟨id0, fd0, ps, p0⟩ := pm
      exact ⟨id0, fd0, hps ps, p0.of_quietView qv⟩
  cases st with
  | prePipe1 solo nf inPCs rbx rsp hr14 hrdi1 hrdx1 hr15 hrdi2 =>
    exact .prePipe1 (solo_of_quietView qv solo) (nf.of_keep sc) (hrip ▸ inPCs)
      ((hreg .rbx).trans rbx) ((hreg .rsp).trans rsp)
      (fun p => (hreg .r14).trans (hr14 (hrip ▸ p)))
      (fun p => (hreg .rdi).trans (hrdi1 (hrip ▸ p)))
      (fun p => (hreg .rdx).trans (hrdx1 (hrip ▸ p)))
      (fun p => (hreg .r15).trans (hr15 (hrip ▸ p)))
      (fun p => (hreg .rdi).trans (hrdi2 (hrip ▸ p)))
  | inMemset1 solo hf ms sw r12 r13 r15 regs =>
    exact .inMemset1 (solo_of_quietView qv solo) (hf.of_keep sc) (ms.of_quietView qv) (sw.of_quietView qv)
      r12 r13 r15 (regs.of_quietView qv)
  | inPipe2Pre which solo hf pst sw pm =>
    exact .inPipe2Pre which (solo_of_quietView qv solo) (hf.of_keep sc) (pst.of_quietView qv) (sw.of_quietView qv) (hpm pm)
  | inPipe2Pending which hf pend pm =>
    exact .inPipe2Pending which (hf.of_keep sc) (pend.of_quietView qv) (hpm pm)
  | inPipe2Ret which solo hf rip rbx r15 rsp sw res =>
    refine .inPipe2Ret which (solo_of_quietView qv solo) (hf.of_keep sc)
      (hrip.trans rip) ((hreg .rbx).trans rbx) ((hreg .r15).trans r15) ((hreg .rsp).trans rsp)
      (sw.of_quietView qv) ?_
    rcases res with ⟨hmsb, sp⟩ | ⟨hz, id0, fd0, ps, p0⟩
    · exact .inl ⟨by rw [hreg]; exact hmsb, hsp sp⟩
    · exact .inr ⟨(hreg .rax).trans hz, id0, fd0, hps ps, p0.of_quietView qv⟩
  | postPipe which solo nf rbx rsp r15 body =>
    refine .postPipe which (solo_of_quietView qv solo) (nf.of_keep sc)
      ((hreg .rbx).trans rbx) ((hreg .rsp).trans rsp) ((hreg .r15).trans r15) ?_
    cases which with
    | first =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := body
      refine ⟨hrip ▸ h1, ?_, ?_, ?_, fun p => (hreg .rdi).trans (h5 (hrip ▸ p))⟩
      · intro p
        rcases h2 (hrip ▸ p) with ⟨hmsb, sp⟩ | ⟨hz, id0, fd0, ps, p0⟩
        · exact .inl ⟨by rw [hreg]; exact hmsb, hsp sp⟩
        · exact .inr ⟨(hreg .rax).trans hz, id0, fd0, hps ps, p0.of_quietView qv⟩
      · intro p
        rcases h3 (hrip ▸ p) with ⟨hc, sp⟩ | ⟨hc, id0, fd0, ps, p0⟩
        · exact .inl ⟨by rw [hfl]; exact hc, hsp sp⟩
        · exact .inr ⟨by rw [hfl]; exact hc, id0, fd0, hps ps, p0.of_quietView qv⟩
      · intro p; obtain ⟨id0, fd0, ps, p0⟩ := h4 (hrip ▸ p); exact ⟨id0, fd0, hps ps, p0.of_quietView qv⟩
    | second =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := body
      refine ⟨hrip ▸ h1, ?_, ?_, ?_, fun p => (hreg .rdi).trans (h5 (hrip ▸ p))⟩
      · intro p
        rcases h2 (hrip ▸ p) with ⟨hmsb, sp⟩ | ⟨hz, id0, fd0, ps, p0⟩
        · exact .inl ⟨by rw [hreg]; exact hmsb, hsp sp⟩
        · exact .inr ⟨(hreg .rax).trans hz, id0, fd0, hps ps, p0.of_quietView qv⟩
      · intro p
        rcases h3 (hrip ▸ p) with ⟨hc, sp⟩ | ⟨hc, id0, fd0, ps, p0⟩
        · exact .inl ⟨by rw [hfl]; exact hc, hsp sp⟩
        · exact .inr ⟨by rw [hfl]; exact hc, id0, fd0, hps ps, p0.of_quietView qv⟩
      · intro p; obtain ⟨id0, fd0, ps, p0⟩ := h4 (hrip ▸ p); exact ⟨id0, fd0, hps ps, p0.of_quietView qv⟩
    | third =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := body
      refine ⟨hrip ▸ h1, ?_, ?_, ?_,
        fun p => (hreg .r12).trans (h5 (hrip ▸ p)),
        fun p => (hreg .r13).trans (h6 (hrip ▸ p)),
        fun p => (hreg .rdx).trans (h7 (hrip ▸ p)),
        fun p => (hreg .rdi).trans (h8 (hrip ▸ p))⟩
      · intro p
        rcases h2 (hrip ▸ p) with ⟨hmsb, sp⟩ | ⟨hz, id0, fd0, ps, p0⟩
        · exact .inl ⟨by rw [hreg]; exact hmsb, hsp sp⟩
        · exact .inr ⟨(hreg .rax).trans hz, id0, fd0, hps ps, p0.of_quietView qv⟩
      · intro p
        rcases h3 (hrip ▸ p) with ⟨hc, sp⟩ | ⟨hc, id0, fd0, ps, p0⟩
        · exact .inl ⟨by rw [hfl]; exact hc, hsp sp⟩
        · exact .inr ⟨by rw [hfl]; exact hc, id0, fd0, hps ps, p0.of_quietView qv⟩
      · intro p; obtain ⟨id0, fd0, ps, p0⟩ := h4 (hrip ▸ p); exact ⟨id0, fd0, hps ps, p0.of_quietView qv⟩
  | inMemset2 solo hf ms sw r14 r15 regs p3 =>
    obtain ⟨id0, fd0, ps, p0⟩ := p3
    exact .inMemset2 (solo_of_quietView qv solo) (hf.of_keep sc) (ms.of_quietView qv) (sw.of_quietView qv)
      r14 r15 (regs.of_quietView qv) ⟨id0, fd0, hps ps, p0.of_quietView qv⟩

/-! ## Step theorem for `PipeStage` -/

/-- Advance any `PipeStage` across any accepted decision `d`. Exits either to `0x402c68`
(`format1` entry) or to `0x4036ab` (`toClock` failure path). -/
theorem pipeStage_step {h s w d u w' es}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w') (mi' : MachineInv u)
    (st : PipeStage h s) (step : Engine.step P s d = .next u es) :
    PipeStage (h ++ [⟨s, d, u, es⟩]) u ∨
      (Solo pid1 u ∧ NoPrepFrames (h ++ [⟨s, d, u, es⟩]) ∧
        u.RIP = 0x402c68 ∧ u.regValue .rbx = 0x44e040 ∧ u.regValue .rsp = 0x4479d0 ∧
        u.regValue .r12 = 0x447bb0 ∧ u.regValue .r13 = 0 ∧
        ∃ id0 fd0, PipesState (h ++ [⟨s, d, u, es⟩]) 3 id0 ∧ Pipe0Slot u id0 fd0) ∨
      (Solo pid1 u ∧ NoPrepFrames (h ++ [⟨s, d, u, es⟩]) ∧
        u.RIP = 0x4036ab ∧ u.regValue .rsp = 0x4479d0 ∧
        StartingPost (h ++ [⟨s, d, u, es⟩])) := by
  have m := inv.endpoint.refined.machine
  cases st with
  | prePipe1 solo nf inPCs rbx rsp hr14 hrdi1 hrdx1 hr15 hrdi2 =>
    cases d with
    | run i =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inPCs
      rcases inPCs with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
      · -- 0x402bdf: mov [rsp+0xc8], rsi
        obtain ⟨holds, su, _, sc, rfl⟩ := prep_store_step prepRow402bdf m solo hpc (by decide +kernel) step
        have urip : u.RIP = 0x402be7 := holds.rip
        left
        exact .prePipe1 su (nf.of_keep sc) (by rw [urip]; decide)
          (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402bdf, DeadlinesGateSite.ofModels]) rfl) rbx)
          (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402bdf, DeadlinesGateSite.ofModels]) rfl) rsp)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402be7 : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402be7 : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402be7 : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402be7 : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases p)
      · -- 0x402be7: lea r14, [rbx+0x3040]
        obtain ⟨holds, su, _, sc, rfl⟩ := prep_pure_step prepRow402be7 m solo hpc rfl (by decide +kernel) step
        have urip : u.RIP = 0x402bee := holds.rip
        have ur14 : u.regValue .r14 = 0x451080 := by
          have hw : u.regValue .r14 = s.regValue .rbx + BitVec.signExtend 64 (0x3040 : BitVec 32) := holds.writes
          rw [hw, rbx]; decide
        left
        exact .prePipe1 su (nf.of_keep sc) (by rw [urip]; decide)
          (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402be7, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
          (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402be7, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
          (fun _ => ur14)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402bee : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402bee : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402bee : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases p)
      · -- 0x402bee: lea rdi, [rbx+0x1030b5]
        obtain ⟨holds, su, _, sc, rfl⟩ := prep_pure_step prepRow402bee m solo hpc rfl (by decide +kernel) step
        have urip : u.RIP = 0x402bf5 := holds.rip
        have urdi : u.regValue .rdi = 0x5510f5 := by
          have hw : u.regValue .rdi = s.regValue .rbx + BitVec.signExtend 64 (0x1030b5 : BitVec 32) := holds.writes
          rw [hw, rbx]; decide
        left
        exact .prePipe1 su (nf.of_keep sc) (by rw [urip]; decide)
          (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402bee, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
          (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402bee, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
          (fun _ => Eq.trans (holds.agrees.agree (.reg 14) (by simp [prepRow402bee, DeadlinesGateSite.ofModels]; decide) rfl) (hr14 (by rw [hpc]; decide)))
          (fun _ => urdi)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402bf5 : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402bf5 : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases p)
      · -- 0x402bf5: mov edx, 0x361d
        obtain ⟨holds, su, _, sc, rfl⟩ := prep_pure_step prepRow402bf5 m solo hpc rfl (by decide +kernel) step
        have urip : u.RIP = 0x402bfa := holds.rip
        have urdx : u.regValue .rdx = 0x361d := holds.writes
        left
        exact .prePipe1 su (nf.of_keep sc) (by rw [urip]; decide)
          (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402bf5, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
          (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402bf5, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
          (fun _ => Eq.trans (holds.agrees.agree (.reg 14) (by simp [prepRow402bf5, DeadlinesGateSite.ofModels]; decide) rfl) (hr14 (by rw [hpc]; decide)))
          (fun _ => Eq.trans (holds.agrees.agree (.reg 7) (by simp [prepRow402bf5, DeadlinesGateSite.ofModels]; decide) rfl) (hrdi1 (by rw [hpc]; decide)))
          (fun _ => urdx)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402bfa : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases p)
      · -- 0x402bfa: xor esi, esi
        obtain ⟨holds, su, _, sc, rfl⟩ := prep_pure_step prepRow402bfa m solo hpc rfl (by decide +kernel) step
        have urip : u.RIP = 0x402bfc := holds.rip
        left
        exact .prePipe1 su (nf.of_keep sc) (by rw [urip]; decide)
          (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402bfa, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
          (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402bfa, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
          (fun _ => Eq.trans (holds.agrees.agree (.reg 14) (by simp [prepRow402bfa, DeadlinesGateSite.ofModels]; decide) rfl) (hr14 (by rw [hpc]; decide)))
          (fun _ => Eq.trans (holds.agrees.agree (.reg 7) (by simp [prepRow402bfa, DeadlinesGateSite.ofModels]; decide) rfl) (hrdi1 (by rw [hpc]; decide)))
          (fun _ => Eq.trans (holds.agrees.agree (.reg 2) (by simp [prepRow402bfa, DeadlinesGateSite.ofModels]; decide) rfl) (hrdx1 (by rw [hpc]; decide)))
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402bfc : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases p)
      · -- 0x402bfc: call [rip + 0x46f6] (memset #1)
        obtain ⟨su, urip, ursp, sw, hregs, _, sc, rfl⟩ := prep_memset1_call m solo hpc rsp step
        have hf : HasPrepFrame (h ++ [⟨s, .run i, u, []⟩]) 0x402c02 :=
          HasPrepFrame.of_push nf sc (by simp [CallFrame.continuation, hpc])
        left
        exact .inMemset1 su hf
          (.at0 urip
            (by rw [show u.regValue .rdi = s.regValue .rdi from hregs 7 (by decide), hrdi1 (by rw [hpc]; decide)]; decide)
            (by rw [show u.regValue .rdx = s.regValue .rdx from hregs 2 (by decide), hrdx1 (by rw [hpc]; decide)]; decide))
          sw (u.regValue .r12) (u.regValue .r13) (u.regValue .r15)
          ⟨(hregs 3 (by decide)).trans rbx, rfl, rfl, (hregs 14 (by decide)).trans (hr14 (by rw [hpc]; decide)), rfl, ursp⟩
      · -- 0x402c02: mov dword [rbx+0x1030b1], 0x4e33525a
        obtain ⟨holds, su, _, sc, rfl⟩ := prep_store_step prepRow402c02 m solo hpc (by decide +kernel) step
        have urip : u.RIP = 0x402c0c := holds.rip
        left
        exact .prePipe1 su (nf.of_keep sc) (by rw [urip]; decide)
          (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c02, DeadlinesGateSite.ofModels, movM32Imm32Effect, storeEffect, Effect.components]) rfl) rbx)
          (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c02, DeadlinesGateSite.ofModels, movM32Imm32Effect, storeEffect, Effect.components]) rfl) rsp)
          (fun _ => Eq.trans (holds.agrees.agree (.reg 14) (by simp [prepRow402c02, DeadlinesGateSite.ofModels, movM32Imm32Effect, storeEffect, Effect.components]) rfl) (hr14 (by rw [hpc]; decide)))
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c0c : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c0c : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c0c : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases p)
      · -- 0x402c0c: lea r15, [rbx+0x3050]
        obtain ⟨holds, su, _, sc, rfl⟩ := prep_pure_step prepRow402c0c m solo hpc rfl (by decide +kernel) step
        have urip : u.RIP = 0x402c13 := holds.rip
        have ur15 : u.regValue .r15 = 0x451090 := by
          have hw : u.regValue .r15 = s.regValue .rbx + BitVec.signExtend 64 (0x3050 : BitVec 32) := holds.writes
          rw [hw, rbx]; decide
        left
        exact .prePipe1 su (nf.of_keep sc) (by rw [urip]; decide)
          (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c0c, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
          (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c0c, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
          (fun _ => Eq.trans (holds.agrees.agree (.reg 14) (by simp [prepRow402c0c, DeadlinesGateSite.ofModels]; decide) rfl) (hr14 (by rw [hpc]; decide)))
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c13 : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c13 : BitVec 64) ∈ _) p)
          (fun _ => ur15)
          (fun p => by rw [urip] at p; cases p)
      · -- 0x402c13: mov rdi, r14
        obtain ⟨holds, su, _, sc, rfl⟩ := prep_pure_step prepRow402c13 m solo hpc rfl (by decide +kernel) step
        have urip : u.RIP = 0x402c16 := holds.rip
        have urdi : u.regValue .rdi = 0x451080 := holds.writes.trans (hr14 (by rw [hpc]; decide))
        left
        exact .prePipe1 su (nf.of_keep sc) (by rw [urip]; decide)
          (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c13, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
          (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c13, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
          (fun _ => Eq.trans (holds.agrees.agree (.reg 14) (by simp [prepRow402c13, DeadlinesGateSite.ofModels]; decide) rfl) (hr14 (by rw [hpc]; decide)))
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c16 : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c16 : BitVec 64) ∈ _) p)
          (fun _ => Eq.trans (holds.agrees.agree (.reg 15) (by simp [prepRow402c13, DeadlinesGateSite.ofModels]; decide) rfl) (hr15 (by rw [hpc]; decide)))
          (fun _ => urdi)
      · -- 0x402c16: call 0x400100 (pipe2 #1)
        obtain ⟨su, urip, ursp, sw, hregs, _, sc, rfl⟩ :=
          prep_direct_call_step (target := 0x400100) (retPC := 0x402c1b) m solo hpc rsp
            (by decide +kernel) (by decide +kernel) (by decide) (by decide) step
        have hf : HasPrepFrame (h ++ [⟨s, .run i, u, []⟩]) 0x402c1b :=
          HasPrepFrame.of_push nf sc (by simp [CallFrame.continuation, hpc])
        left
        exact .inPipe2Pre .first su hf
          ⟨by rw [urip]; decide, (hregs 7 (by decide)).trans (hrdi2 hpc),
           (fun hne => (hne urip).elim), (fun heq => by rw [urip] at heq; cases heq),
           (hregs 3 (by decide)).trans rbx, (hregs 15 (by decide)).trans (hr15 (by rw [hpc]; decide)), ursp⟩
          sw trivial
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi solo (by intro _ h; cases h) step
      exact .inl (pipeStage_quiet inv' qv nc sc (.prePipe1 solo nf inPCs rbx rsp hr14 hrdi1 hrdx1 hr15 hrdi2))
  | inMemset1 solo hf ms sw r12 r13 r15 regs =>
    cases d with
    | run i =>
      rcases memset_run_step inv solo (by decide) (by intro j hj; left; omega) ms regs sw step with
        ⟨su, msU, regsU, swU, sc, rfl, _, _, _, _, _, _, _, _⟩ |
        ⟨su, urip, ursp, urbx, _, _, ur14, _, _, sc, rfl⟩
      · exact .inl (.inMemset1 su (hf.of_keep sc) msU swU r12 r13 r15 regsU)
      · left
        exact .prePipe1 su (NoPrepFrames.of_pop hf sc) (by rw [urip]; decide) urbx ursp
          (fun _ => ur14)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c02 : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c02 : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c02 : BitVec 64) ∈ _) p)
          (fun p => by rw [urip] at p; cases p)
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi solo (by intro _ h; cases h) step
      exact .inl (pipeStage_quiet inv' qv nc sc (.inMemset1 solo hf ms sw r12 r13 r15 regs))
  | inPipe2Pre which solo hf pst sw pm =>
    cases d with
    | run i =>
      by_cases hsys : s.RIP = 0x400115
      · obtain ⟨pend, hft, hof, hpp, hnsm, hgb, hfd, sc, rfl⟩ := pipe2_syscall_step inv solo pst hsys sw step
        have pm' : which.priorMon (h ++ [⟨s, .run i, u, []⟩]) u := by
          cases which with
          | first => trivial
          | second =>
            obtain ⟨id0, fd0, ps, p0⟩ := pm
            exact ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_fields hft hof hpp (fun j _ => hgb _) hfd⟩
          | third =>
            obtain ⟨id0, fd0, ps, p0⟩ := pm
            exact ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_fields hft hof hpp (fun j _ => hgb _) hfd⟩
        exact .inl (.inPipe2Pending which (hf.of_keep sc) pend pm')
      · obtain ⟨su, pstU, ext, sc, rfl⟩ := pipe2_prelude_step inv solo pst hsys step
        have pm' : which.priorMon (h ++ [⟨s, .run i, u, []⟩]) u := by
          cases which with
          | first => trivial
          | second =>
            obtain ⟨id0, fd0, ps, p0⟩ := pm
            exact ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
          | third =>
            obtain ⟨id0, fd0, ps, p0⟩ := pm
            exact ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
        exact .inl (.inPipe2Pre which su (hf.of_keep sc) pstU (sw.of_external_eq ext) pm')
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi solo (by intro _ h; cases h) step
      exact .inl (pipeStage_quiet inv' qv nc sc (.inPipe2Pre which solo hf pst sw pm))
  | inPipe2Pending which hf pend pm =>
    cases d with
    | reply answers =>
      obtain ⟨su, urip, urbx, ur15, ursp, swU, sc, rfl, keys, i, q, hph, hq, hlt, hph', hout⟩ :=
        pipe2_reply_step inv mi inv' mi' which.fildes_cases pend step
      left
      refine .inPipe2Ret which su (hf.of_keep sc) urip urbx ur15 ursp swU ?_
      rcases hout with ⟨hmsb, q', hq', hfail⟩ | ⟨hrax, idNew, q', hq', hqPipes, _, _, hfirst, hother⟩
      · exact .inl ⟨hmsb, StartingPost.of_setupFailed hph' hq' hfail⟩
      · right; refine ⟨hrax, ?_⟩
        cases which with
        | first =>
          obtain ⟨fd0, hp0⟩ := hfirst rfl
          refine ⟨idNew, fd0, ⟨keys, i, q', hph', hq', ?_, ?_, fun h => by cases h⟩, hp0⟩
          · dsimp only [Pipe2Which.nextCount]; rw [hqPipes, Array.size_push]; omega
          · intro hsz
            dsimp only [Pipe2Which.nextCount] at hsz
            have h0 : q.pipes.size = 0 := by rw [hqPipes, Array.size_push] at hsz; omega
            rw [hqPipes, Array.getElem?_eq_getElem (by rw [Array.size_push]; omega)]
            congr 1; simpa [h0] using Array.getElem_push_eq (xs := q.pipes) (x := idNew)
        | second =>
          obtain ⟨id0, fd0, ⟨k0, i0, q0, hph0, hq0, hle0, h00, _⟩, hp0⟩ := pm
          have hki := Phase.starting.inj (hph.symm.trans hph0)
          obtain ⟨rfl, rfl⟩ := hki
          obtain rfl := Option.some.inj (hq.symm.trans hq0)
          refine ⟨id0, fd0, ⟨keys, i, q', hph', hq', ?_, ?_, fun h => by cases h⟩, hother (by decide) id0 fd0 hp0⟩
          · dsimp only [Pipe2Which.nextCount]; rw [hqPipes, Array.size_push]; omega
          · intro hsz
            dsimp only [Pipe2Which.nextCount] at hsz
            have h1 : q.pipes.size = 1 := by rw [hqPipes, Array.size_push] at hsz; omega
            have hg0 : q.pipes[0]'(by omega) = id0 := by
              have hq0' := h00 h1
              rw [Array.getElem?_eq_getElem (by omega)] at hq0'
              exact Option.some.inj hq0'
            rw [hqPipes, Array.getElem?_eq_getElem (by rw [Array.size_push]; omega), Array.getElem_push_lt (by omega), hg0]
        | third =>
          obtain ⟨id0, fd0, ⟨k0, i0, q0, hph0, hq0, hle0, h00, _⟩, hp0⟩ := pm
          have hki := Phase.starting.inj (hph.symm.trans hph0)
          obtain ⟨rfl, rfl⟩ := hki
          obtain rfl := Option.some.inj (hq.symm.trans hq0)
          have h2 : q.pipes.size = 2 := by omega
          have hsz3 : q'.pipes.size = 3 := by rw [hqPipes, Array.size_push, h2]
          have hg0 : q.pipes[0]'(by omega) = id0 := by
            have hq0' := h00 h2
            rw [Array.getElem?_eq_getElem (by omega)] at hq0'
            exact Option.some.inj hq0'
          have hget0 : q'.pipes[0]? = some id0 := by
            rw [hqPipes, Array.getElem?_eq_getElem (by rw [Array.size_push]; omega), Array.getElem_push_lt (by omega), hg0]
          exact ⟨id0, fd0, ⟨keys, i, q', hph', hq', by dsimp only [Pipe2Which.nextCount]; omega, fun _ => hget0, fun _ => ⟨hsz3, hget0⟩⟩,
            hother (by decide) id0 fd0 hp0⟩
    | _ =>
      obtain ⟨c, _, _, _, _, _, _, _, _⟩ := pend.call
      have htask : s.external.task? pid1 = some c.task := Option.get_mem c.present
      have hph : c.task.phase = .syscall c.entry := Cleanup.phase_of_pending c
      obtain ⟨qv, nc, sc⟩ := pending_nonreply_silent_prep mi c.selected htask hph pend.zombies
        (by intro _ h; cases h) step
      exact .inl (pipeStage_quiet inv' qv nc sc (.inPipe2Pending which hf pend pm))
  | inPipe2Ret which solo hf rip rbx r15 rsp sw res =>
    cases d with
    | run i =>
      obtain ⟨su, urip, ursp, hregs, ext, sc, rfl⟩ :=
        wrapper_ret_step inv solo (.inl rfl) rip rsp sw step
      have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := congrArg (·.drivers.nsmRequests) ext
      have res' : ((u.regValue .rax).msb = true ∧ StartingPost (h ++ [⟨s, .run i, u, []⟩])) ∨
          (u.regValue .rax = 0 ∧ ∃ id0 fd0, PipesState (h ++ [⟨s, .run i, u, []⟩]) which.nextCount id0 ∧ Pipe0Slot u id0 fd0) := by
        rcases res with ⟨hmsb, sp⟩ | ⟨hz, id0, fd0, ps, p0⟩
        · exact .inl ⟨by rw [show u.regValue .rax = s.regValue .rax from hregs 0 (by decide)]; exact hmsb,
            sp.of_silent inv' rfl hnsm⟩
        · exact .inr ⟨(hregs 0 (by decide)).trans hz, id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩
      left
      refine .postPipe which su (NoPrepFrames.of_pop hf sc)
        ((hregs 3 (by decide)).trans rbx) ursp ((hregs 15 (by decide)).trans r15) ?_
      cases which with
      | first =>
        exact ⟨by rw [urip]; decide, (fun _ => res'),
          (fun p => by rw [urip] at p; cases p),
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c1b : BitVec 64) ∈ _) p),
          (fun p => by rw [urip] at p; cases p)⟩
      | second =>
        exact ⟨by rw [urip]; decide, (fun _ => res'),
          (fun p => by rw [urip] at p; cases p),
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c33 : BitVec 64) ∈ _) p),
          (fun p => by rw [urip] at p; cases p)⟩
      | third =>
        exact ⟨by rw [urip]; decide, (fun _ => res'),
          (fun p => by rw [urip] at p; cases p),
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c44 : BitVec 64) ∈ _) p),
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c44 : BitVec 64) ∈ _) p),
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c44 : BitVec 64) ∈ _) p),
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c44 : BitVec 64) ∈ _) p),
          (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c44 : BitVec 64) ∈ _) p)⟩
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi solo (by intro _ h; cases h) step
      exact .inl (pipeStage_quiet inv' qv nc sc (.inPipe2Ret which solo hf rip rbx r15 rsp sw res))
  | postPipe which solo nf rbx rsp r15 body =>
    cases d with
    | run i =>
      cases which with
      | first =>
        obtain ⟨inPCs, hpre, hjs, hpost, hrdi⟩ := body
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inPCs
        rcases inPCs with hpc | hpc | hpc | hpc | hpc
        · -- 0x402c1b: mov r13b, 1
          obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402c1b m solo hpc rfl (by decide +kernel) step
          have urip : u.RIP = 0x402c1e := holds.rip
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have urax : u.regValue .rax = s.regValue .rax :=
            holds.agrees.agree (.reg 0) (by simp [prepRow402c1b, DeadlinesGateSite.ofModels]; decide) rfl
          left
          refine .postPipe .first su (nf.of_keep sc)
            (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c1b, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
            (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c1b, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
            (Eq.trans (holds.agrees.agree (.reg 15) (by simp [prepRow402c1b, DeadlinesGateSite.ofModels]; decide) rfl) r15)
            ⟨by rw [urip]; decide, fun _ => ?_,
             (fun p => by rw [urip] at p; cases p),
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c1e : BitVec 64) ∈ _) p),
             (fun p => by rw [urip] at p; cases p)⟩
          rcases hpre (by rw [hpc]; decide) with ⟨hmsb, sp⟩ | ⟨hz, id0, fd0, ps, p0⟩
          · exact .inl ⟨by rw [urax]; exact hmsb, sp.of_silent inv' rfl hnsm⟩
          · exact .inr ⟨urax.trans hz, id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩
        · -- 0x402c1e: test rax, rax
          obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402c1e m solo hpc rfl (by decide +kernel) step
          have urip : u.RIP = 0x402c21 := holds.rip
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have hsf : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax).msb :=
            (testFlags_self_s_z_o holds.flags).1
          left
          refine .postPipe .first su (nf.of_keep sc)
            (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c1e, DeadlinesGateSite.ofModels]) rfl) rbx)
            (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c1e, DeadlinesGateSite.ofModels]) rfl) rsp)
            (Eq.trans (holds.agrees.agree (.reg 15) (by simp [prepRow402c1e, DeadlinesGateSite.ofModels]) rfl) r15)
            ⟨by rw [urip]; decide,
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c21 : BitVec 64) ∈ _) p),
             fun _ => ?_,
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c21 : BitVec 64) ∈ _) p),
             (fun p => by rw [urip] at p; cases p)⟩
          rcases hpre (by rw [hpc]; decide) with ⟨hmsb, sp⟩ | ⟨hz, id0, fd0, ps, p0⟩
          · exact .inl ⟨by change (StatusFlags.ofRFLAGS u.RFLAGS).SF = true; rw [hsf]; exact hmsb,
              sp.of_silent inv' rfl hnsm⟩
          · exact .inr ⟨by change (StatusFlags.ofRFLAGS u.RFLAGS).SF = false; rw [hsf, hz]; decide,
              id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩
        · -- 0x402c21: js 0x4036ab (fallthrough 0x402c27)
          obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
            jcc32_exact_step 8 0xa84 m (selected_of_solo_prep solo) hpc (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
          have su : Solo pid1 u := solo.of_tables (by unfold KernelTables; rw [ext])
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have urbx : u.regValue .rbx = 0x44e040 := by simp [State.regValue, gprs]; exact rbx
          have ursp : u.regValue .rsp = 0x4479d0 := by simp [State.regValue, gprs]; exact rsp
          have ur15 : u.regValue .r15 = 0x451090 := by simp [State.regValue, gprs]; exact r15
          rcases dest with ⟨ht, taken⟩ | ⟨hf0, fall⟩
          · rcases hjs hpc with ⟨_, sp⟩ | ⟨hbad, _⟩
            · exact .inr (.inr ⟨su, nf.of_keep sc, taken.trans (by decide), ursp, sp.of_silent inv' rfl hnsm⟩)
            · rw [ht] at hbad; cases hbad
          · rcases hjs hpc with ⟨hbad, _⟩ | ⟨_, id0, fd0, ps, p0⟩
            · rw [hf0] at hbad; cases hbad
            · have urip : u.RIP = 0x402c27 := fall.trans (by decide)
              left
              exact .postPipe .first su (nf.of_keep sc) urbx ursp ur15
                ⟨by rw [urip]; decide,
                 (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c27 : BitVec 64) ∈ _) p),
                 (fun p => by rw [urip] at p; cases p),
                 fun _ => ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩,
                 (fun p => by rw [urip] at p; cases p)⟩
        · -- 0x402c27: lea rdi, [rbx+0x3048]
          obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402c27 m solo hpc rfl (by decide +kernel) step
          have urip : u.RIP = 0x402c2e := holds.rip
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have urdi : u.regValue .rdi = 0x451088 := by
            have hw : u.regValue .rdi = s.regValue .rbx + BitVec.signExtend 64 (0x3048 : BitVec 32) := holds.writes
            rw [hw, rbx]; decide
          obtain ⟨id0, fd0, ps, p0⟩ := hpost (by rw [hpc]; decide)
          left
          exact .postPipe .first su (nf.of_keep sc)
            (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c27, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
            (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c27, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
            (Eq.trans (holds.agrees.agree (.reg 15) (by simp [prepRow402c27, DeadlinesGateSite.ofModels]; decide) rfl) r15)
            ⟨by rw [urip]; decide,
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c2e : BitVec 64) ∈ _) p),
             (fun p => by rw [urip] at p; cases p),
             fun _ => ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩,
             fun _ => urdi⟩
        · -- 0x402c2e: call 0x400100 (pipe2 #2)
          obtain ⟨su, urip, ursp, sw, hregs, ⟨xs, hext, hxb⟩, sc, rfl⟩ :=
            prep_direct_call_step (target := 0x400100) (retPC := 0x402c33) m solo hpc rsp
              (by decide +kernel) (by decide +kernel) (by decide) (by decide) step
          have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [hext]
          obtain ⟨id0, fd0, ps, p0⟩ := hpost (by rw [hpc]; decide)
          have p0' : Pipe0Slot u id0 fd0 :=
            p0.of_store_list m (selected_of_solo_prep solo) hext (fun j hj x hx => by have := hxb x hx; omega)
          have hf : HasPrepFrame (h ++ [⟨s, .run i, u, []⟩]) 0x402c33 :=
            HasPrepFrame.of_push nf sc (by simp [CallFrame.continuation, hpc])
          left
          exact .inPipe2Pre .second su hf
            ⟨by rw [urip]; decide, (hregs 7 (by decide)).trans (hrdi hpc),
             (fun hne => (hne urip).elim), (fun heq => by rw [urip] at heq; cases heq),
             (hregs 3 (by decide)).trans rbx, (hregs 15 (by decide)).trans r15, ursp⟩
            sw ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0'⟩
      | second =>
        obtain ⟨inPCs, hpre, hjs, hpost, hrdi⟩ := body
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inPCs
        rcases inPCs with hpc | hpc | hpc | hpc
        · -- 0x402c33: test rax, rax
          obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402c33 m solo hpc rfl (by decide +kernel) step
          have urip : u.RIP = 0x402c36 := holds.rip
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have hsf : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax).msb :=
            (testFlags_self_s_z_o holds.flags).1
          left
          refine .postPipe .second su (nf.of_keep sc)
            (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c33, DeadlinesGateSite.ofModels]) rfl) rbx)
            (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c33, DeadlinesGateSite.ofModels]) rfl) rsp)
            (Eq.trans (holds.agrees.agree (.reg 15) (by simp [prepRow402c33, DeadlinesGateSite.ofModels]) rfl) r15)
            ⟨by rw [urip]; decide,
             (fun p => by rw [urip] at p; cases p),
             fun _ => ?_,
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c36 : BitVec 64) ∈ _) p),
             (fun p => by rw [urip] at p; cases p)⟩
          rcases hpre hpc with ⟨hmsb, sp⟩ | ⟨hz, id0, fd0, ps, p0⟩
          · exact .inl ⟨by change (StatusFlags.ofRFLAGS u.RFLAGS).SF = true; rw [hsf]; exact hmsb,
              sp.of_silent inv' rfl hnsm⟩
          · exact .inr ⟨by change (StatusFlags.ofRFLAGS u.RFLAGS).SF = false; rw [hsf, hz]; decide,
              id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩
        · -- 0x402c36: js 0x4036ab (fallthrough 0x402c3c)
          obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
            jcc32_exact_step 8 0xa6f m (selected_of_solo_prep solo) hpc (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
          have su : Solo pid1 u := solo.of_tables (by unfold KernelTables; rw [ext])
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have urbx : u.regValue .rbx = 0x44e040 := by simp [State.regValue, gprs]; exact rbx
          have ursp : u.regValue .rsp = 0x4479d0 := by simp [State.regValue, gprs]; exact rsp
          have ur15 : u.regValue .r15 = 0x451090 := by simp [State.regValue, gprs]; exact r15
          rcases dest with ⟨ht, taken⟩ | ⟨hf0, fall⟩
          · rcases hjs hpc with ⟨_, sp⟩ | ⟨hbad, _⟩
            · exact .inr (.inr ⟨su, nf.of_keep sc, taken.trans (by decide), ursp, sp.of_silent inv' rfl hnsm⟩)
            · rw [ht] at hbad; cases hbad
          · rcases hjs hpc with ⟨hbad, _⟩ | ⟨_, id0, fd0, ps, p0⟩
            · rw [hf0] at hbad; cases hbad
            · have urip : u.RIP = 0x402c3c := fall.trans (by decide)
              left
              exact .postPipe .second su (nf.of_keep sc) urbx ursp ur15
                ⟨by rw [urip]; decide,
                 (fun p => by rw [urip] at p; cases p),
                 (fun p => by rw [urip] at p; cases p),
                 fun _ => ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩,
                 (fun p => by rw [urip] at p; cases p)⟩
        · -- 0x402c3c: mov rdi, r15
          obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402c3c m solo hpc rfl (by decide +kernel) step
          have urip : u.RIP = 0x402c3f := holds.rip
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have urdi : u.regValue .rdi = 0x451090 := holds.writes.trans r15
          obtain ⟨id0, fd0, ps, p0⟩ := hpost (by rw [hpc]; decide)
          left
          exact .postPipe .second su (nf.of_keep sc)
            (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c3c, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
            (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c3c, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
            (Eq.trans (holds.agrees.agree (.reg 15) (by simp [prepRow402c3c, DeadlinesGateSite.ofModels]; decide) rfl) r15)
            ⟨by rw [urip]; decide,
             (fun p => by rw [urip] at p; cases p),
             (fun p => by rw [urip] at p; cases p),
             fun _ => ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩,
             fun _ => urdi⟩
        · -- 0x402c3f: call 0x400100 (pipe2 #3)
          obtain ⟨su, urip, ursp, sw, hregs, ⟨xs, hext, hxb⟩, sc, rfl⟩ :=
            prep_direct_call_step (target := 0x400100) (retPC := 0x402c44) m solo hpc rsp
              (by decide +kernel) (by decide +kernel) (by decide) (by decide) step
          have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [hext]
          obtain ⟨id0, fd0, ps, p0⟩ := hpost (by rw [hpc]; decide)
          have p0' : Pipe0Slot u id0 fd0 :=
            p0.of_store_list m (selected_of_solo_prep solo) hext (fun j hj x hx => by have := hxb x hx; omega)
          have hf : HasPrepFrame (h ++ [⟨s, .run i, u, []⟩]) 0x402c44 :=
            HasPrepFrame.of_push nf sc (by simp [CallFrame.continuation, hpc])
          left
          exact .inPipe2Pre .third su hf
            ⟨by rw [urip]; decide, (hregs 7 (by decide)).trans (hrdi hpc),
             (fun hne => (hne urip).elim), (fun heq => by rw [urip] at heq; cases heq),
             (hregs 3 (by decide)).trans rbx, (hregs 15 (by decide)).trans r15, ursp⟩
            sw ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0'⟩
      | third =>
        obtain ⟨inPCs, hpre, hjs, hpost, hr12, hr13, hrdx, hrdi⟩ := body
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inPCs
        rcases inPCs with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
        · -- 0x402c44: test rax, rax
          obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402c44 m solo hpc rfl (by decide +kernel) step
          have urip : u.RIP = 0x402c47 := holds.rip
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have hsf : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax).msb :=
            (testFlags_self_s_z_o holds.flags).1
          left
          refine .postPipe .third su (nf.of_keep sc)
            (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c44, DeadlinesGateSite.ofModels]) rfl) rbx)
            (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c44, DeadlinesGateSite.ofModels]) rfl) rsp)
            (Eq.trans (holds.agrees.agree (.reg 15) (by simp [prepRow402c44, DeadlinesGateSite.ofModels]) rfl) r15)
            ⟨by rw [urip]; decide,
             (fun p => by rw [urip] at p; cases p),
             fun _ => ?_,
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c47 : BitVec 64) ∈ _) p),
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c47 : BitVec 64) ∈ _) p),
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c47 : BitVec 64) ∈ _) p),
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c47 : BitVec 64) ∈ _) p),
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c47 : BitVec 64) ∈ _) p)⟩
          rcases hpre hpc with ⟨hmsb, sp⟩ | ⟨hz, id0, fd0, ps, p0⟩
          · exact .inl ⟨by change (StatusFlags.ofRFLAGS u.RFLAGS).SF = true; rw [hsf]; exact hmsb,
              sp.of_silent inv' rfl hnsm⟩
          · exact .inr ⟨by change (StatusFlags.ofRFLAGS u.RFLAGS).SF = false; rw [hsf, hz]; decide,
              id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩
        · -- 0x402c47: js 0x4036ab (fallthrough 0x402c4d)
          obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
            jcc32_exact_step 8 0xa5e m (selected_of_solo_prep solo) hpc (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
          have su : Solo pid1 u := solo.of_tables (by unfold KernelTables; rw [ext])
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have urbx : u.regValue .rbx = 0x44e040 := by simp [State.regValue, gprs]; exact rbx
          have ursp : u.regValue .rsp = 0x4479d0 := by simp [State.regValue, gprs]; exact rsp
          have ur15 : u.regValue .r15 = 0x451090 := by simp [State.regValue, gprs]; exact r15
          rcases dest with ⟨ht, taken⟩ | ⟨hf0, fall⟩
          · rcases hjs hpc with ⟨_, sp⟩ | ⟨hbad, _⟩
            · exact .inr (.inr ⟨su, nf.of_keep sc, taken.trans (by decide), ursp, sp.of_silent inv' rfl hnsm⟩)
            · rw [ht] at hbad; cases hbad
          · rcases hjs hpc with ⟨hbad, _⟩ | ⟨_, id0, fd0, ps, p0⟩
            · rw [hf0] at hbad; cases hbad
            · have urip : u.RIP = 0x402c4d := fall.trans (by decide)
              left
              exact .postPipe .third su (nf.of_keep sc) urbx ursp ur15
                ⟨by rw [urip]; decide,
                 (fun p => by rw [urip] at p; cases p),
                 (fun p => by rw [urip] at p; cases p),
                 fun _ => ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩,
                 (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c4d : BitVec 64) ∈ _) p),
                 (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c4d : BitVec 64) ∈ _) p),
                 (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c4d : BitVec 64) ∈ _) p),
                 (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c4d : BitVec 64) ∈ _) p)⟩
        · -- 0x402c4d: lea r12, [rsp+0x1e0]
          obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402c4d m solo hpc rfl (by decide +kernel) step
          have urip : u.RIP = 0x402c55 := holds.rip
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have ur12 : u.regValue .r12 = 0x447bb0 := by
            have hw : u.regValue .r12 = s.regValue .rsp + BitVec.signExtend 64 (0x1e0 : BitVec 32) := holds.writes
            rw [hw, rsp]; decide
          obtain ⟨id0, fd0, ps, p0⟩ := hpost (by rw [hpc]; decide)
          left
          exact .postPipe .third su (nf.of_keep sc)
            (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c4d, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
            (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c4d, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
            (Eq.trans (holds.agrees.agree (.reg 15) (by simp [prepRow402c4d, DeadlinesGateSite.ofModels]; decide) rfl) r15)
            ⟨by rw [urip]; decide,
             (fun p => by rw [urip] at p; cases p),
             (fun p => by rw [urip] at p; cases p),
             fun _ => ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩,
             fun _ => ur12,
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c55 : BitVec 64) ∈ _) p),
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c55 : BitVec 64) ∈ _) p),
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c55 : BitVec 64) ∈ _) p)⟩
        · -- 0x402c55: xor r13d, r13d
          obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402c55 m solo hpc rfl (by decide +kernel) step
          have urip : u.RIP = 0x402c58 := holds.rip
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have ur13 : u.regValue .r13 = 0 := by
            have hw : u.regValue .r13 = (((Operand.reg 13 : Operand 32).read (attemptState s i.bits)) ^^^
                ((Operand.reg 13 : Operand 32).read (attemptState s i.bits))).setWidth 64 := holds.writes
            rw [hw, BitVec.xor_self]; decide
          obtain ⟨id0, fd0, ps, p0⟩ := hpost (by rw [hpc]; decide)
          left
          exact .postPipe .third su (nf.of_keep sc)
            (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c55, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
            (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c55, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
            (Eq.trans (holds.agrees.agree (.reg 15) (by simp [prepRow402c55, DeadlinesGateSite.ofModels]; decide) rfl) r15)
            ⟨by rw [urip]; decide,
             (fun p => by rw [urip] at p; cases p),
             (fun p => by rw [urip] at p; cases p),
             fun _ => ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩,
             fun _ => Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow402c55, DeadlinesGateSite.ofModels]; decide) rfl) (hr12 (by rw [hpc]; decide)),
             fun _ => ur13,
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c58 : BitVec 64) ∈ _) p),
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c58 : BitVec 64) ∈ _) p)⟩
        · -- 0x402c58: mov edx, 0x3fe
          obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402c58 m solo hpc rfl (by decide +kernel) step
          have urip : u.RIP = 0x402c5d := holds.rip
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have urdx : u.regValue .rdx = 0x3fe := holds.writes
          obtain ⟨id0, fd0, ps, p0⟩ := hpost (by rw [hpc]; decide)
          left
          exact .postPipe .third su (nf.of_keep sc)
            (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c58, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
            (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c58, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
            (Eq.trans (holds.agrees.agree (.reg 15) (by simp [prepRow402c58, DeadlinesGateSite.ofModels]; decide) rfl) r15)
            ⟨by rw [urip]; decide,
             (fun p => by rw [urip] at p; cases p),
             (fun p => by rw [urip] at p; cases p),
             fun _ => ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩,
             fun _ => Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow402c58, DeadlinesGateSite.ofModels]; decide) rfl) (hr12 (by rw [hpc]; decide)),
             fun _ => Eq.trans (holds.agrees.agree (.reg 13) (by simp [prepRow402c58, DeadlinesGateSite.ofModels]; decide) rfl) (hr13 (by rw [hpc]; decide)),
             fun _ => urdx,
             (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c5d : BitVec 64) ∈ _) p)⟩
        · -- 0x402c5d: mov rdi, r12
          obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402c5d m solo hpc rfl (by decide +kernel) step
          have urip : u.RIP = 0x402c60 := holds.rip
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          have urdi : u.regValue .rdi = 0x447bb0 := holds.writes.trans (hr12 (by rw [hpc]; decide))
          obtain ⟨id0, fd0, ps, p0⟩ := hpost (by rw [hpc]; decide)
          left
          exact .postPipe .third su (nf.of_keep sc)
            (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c5d, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
            (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c5d, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
            (Eq.trans (holds.agrees.agree (.reg 15) (by simp [prepRow402c5d, DeadlinesGateSite.ofModels]; decide) rfl) r15)
            ⟨by rw [urip]; decide,
             (fun p => by rw [urip] at p; cases p),
             (fun p => by rw [urip] at p; cases p),
             fun _ => ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩,
             fun _ => Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow402c5d, DeadlinesGateSite.ofModels]; decide) rfl) (hr12 (by rw [hpc]; decide)),
             fun _ => Eq.trans (holds.agrees.agree (.reg 13) (by simp [prepRow402c5d, DeadlinesGateSite.ofModels]; decide) rfl) (hr13 (by rw [hpc]; decide)),
             fun _ => Eq.trans (holds.agrees.agree (.reg 2) (by simp [prepRow402c5d, DeadlinesGateSite.ofModels]; decide) rfl) (hrdx (by rw [hpc]; decide)),
             fun _ => urdi⟩
        · -- 0x402c60: xor esi, esi
          obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402c60 m solo hpc rfl (by decide +kernel) step
          have urip : u.RIP = 0x402c62 := holds.rip
          have hnsm := congrArg (·.drivers.nsmRequests) ext
          obtain ⟨id0, fd0, ps, p0⟩ := hpost (by rw [hpc]; decide)
          left
          exact .postPipe .third su (nf.of_keep sc)
            (Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402c60, DeadlinesGateSite.ofModels]; decide) rfl) rbx)
            (Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402c60, DeadlinesGateSite.ofModels]; decide) rfl) rsp)
            (Eq.trans (holds.agrees.agree (.reg 15) (by simp [prepRow402c60, DeadlinesGateSite.ofModels]; decide) rfl) r15)
            ⟨by rw [urip]; decide,
             (fun p => by rw [urip] at p; cases p),
             (fun p => by rw [urip] at p; cases p),
             fun _ => ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_external_eq ext⟩,
             fun _ => Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow402c60, DeadlinesGateSite.ofModels]; decide) rfl) (hr12 (by rw [hpc]; decide)),
             fun _ => Eq.trans (holds.agrees.agree (.reg 13) (by simp [prepRow402c60, DeadlinesGateSite.ofModels]; decide) rfl) (hr13 (by rw [hpc]; decide)),
             fun _ => Eq.trans (holds.agrees.agree (.reg 2) (by simp [prepRow402c60, DeadlinesGateSite.ofModels]; decide) rfl) (hrdx (by rw [hpc]; decide)),
             fun _ => Eq.trans (holds.agrees.agree (.reg 7) (by simp [prepRow402c60, DeadlinesGateSite.ofModels]; decide) rfl) (hrdi (by rw [hpc]; decide))⟩
        · -- 0x402c62: call [rip + 0x4690] (memset #2)
          obtain ⟨su, urip, ursp, sw, hregs, ⟨xs, hext, hxb⟩, sc, rfl⟩ := prep_memset2_call m solo hpc rsp step
          have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [hext]
          obtain ⟨id0, fd0, ps, p0⟩ := hpost (by rw [hpc]; decide)
          have p0' : Pipe0Slot u id0 fd0 :=
            p0.of_store_list m (selected_of_solo_prep solo) hext (fun j hj x hx => by have := hxb x hx; omega)
          have hf : HasPrepFrame (h ++ [⟨s, .run i, u, []⟩]) 0x402c68 :=
            HasPrepFrame.of_push nf sc (by simp [CallFrame.continuation, hpc])
          left
          exact .inMemset2 su hf
            (.at0 urip
              (by rw [show u.regValue .rdi = s.regValue .rdi from hregs 7 (by decide), hrdi (by rw [hpc]; decide)]; decide)
              (by rw [show u.regValue .rdx = s.regValue .rdx from hregs 2 (by decide), hrdx (by rw [hpc]; decide)]; decide))
            sw (u.regValue .r14) (u.regValue .r15)
            ⟨(hregs 3 (by decide)).trans rbx, (hregs 12 (by decide)).trans (hr12 (by rw [hpc]; decide)),
             (hregs 13 (by decide)).trans (hr13 (by rw [hpc]; decide)), rfl, rfl, ursp⟩
            ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0'⟩
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi solo (by intro _ h; cases h) step
      exact .inl (pipeStage_quiet inv' qv nc sc (.postPipe which solo nf rbx rsp r15 body))
  | inMemset2 solo hf ms sw r14 r15 regs p3 =>
    cases d with
    | run i =>
      obtain ⟨id0, fd0, ps, p0⟩ := p3
      rcases memset_run_step inv solo (by decide) (by intro j hj; left; omega) ms regs sw step with
        ⟨su, msU, regsU, swU, sc, rfl, ht, _, _, hft, hof, hpp, hnsm, hgb⟩ |
        ⟨su, urip, ursp, urbx, ur12, ur13, _, _, ext, sc, rfl⟩
      · exact .inl (.inMemset2 su (hf.of_keep sc) msU swU r14 r15 regsU
          ⟨id0, fd0, ps.of_silent inv' rfl hnsm, p0.of_memset ht hft hof hpp hgb (fun j hj => by right; omega)⟩)
      · exact .inr (.inl ⟨su, NoPrepFrames.of_pop hf sc, urip, urbx, ursp, ur12, ur13,
          id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩)
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi solo (by intro _ h; cases h) step
      exact .inl (pipeStage_quiet inv' qv nc sc (.inMemset2 solo hf ms sw r14 r15 regs p3))

end ProvableZdr.Gate.Proof.Launch
