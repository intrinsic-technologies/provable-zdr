import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.Defs
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.WritePipes
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFailRet
import ProvableZdr.Gate.Proof.Pid1Prov.ForkPairChoice
import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeFrame
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory

/-! # The status pipe stays fresh from the third `pipe2` to the input close

`Fresh h s`: while the session starts an attempt, its third pipe (if it has one) is not its first
pipe and holds no bytes in `s`. Then `StatusEmpty h s`.

* Call-free edges that keep the NSM log keep it while PID 1 has no child (`Fresh.along`,
  `Fresh.after_jump`): the monitor keeps the attempt (`Pid1Prov.quietMonitor`) and the kernel
  keeps every pipe (`Pid1Prov.pipeObservations_along`).
* The input write's reply keeps it (`Fresh.write_reply`): the attempt is full, so its pipes stay
  (`StepEvo`), and the write changes no pipe but `pipes[0]` (`write_reply_others`).
* The reply to the third `pipe2` makes it (`Fresh.pipe2_third`): the attempt had two pipes, and
  a successful reply pushes the pipe the observer reads from the BSS word, which is the kernel's
  fresh pipe (`Pid1Prov.forkPair_at_reply`), empty and not the first pipe (`freshPipe_ne`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CryptoBridge CallSetup

/-- The attempt's third pipe is not its first pipe and is empty. -/
def Fresh (h : List Edge) (s : KernelState) : Prop :=
  ∀ keys i q id2, (monAt installed h).session.phase = .starting keys i →
    (monAt installed h).attempts[i]? = some q → q.pipes[2]? = some id2 →
    q.pipes[0]? ≠ some id2 ∧ Llama2c.pipeBytes s id2 = []

theorem Fresh.statusEmpty {h s} (fr : Fresh h s) : StatusEmpty h s :=
  fun keys i q id2 phase atQ at2 => (fr keys i q id2 phase atQ at2).2

theorem pipeBytes_of_pipes {s u : KernelState} (eq : u.external.pipes = s.external.pipes) (id : PipeId) :
    Llama2c.pipeBytes u id = Llama2c.pipeBytes s id := by
  simp [Llama2c.pipeBytes, KernelData.pipe?, eq]

theorem Fresh.of_same {a b : List Edge} {s u : KernelState}
    (session : (monAt installed b).session = (monAt installed a).session)
    (attempts : (monAt installed b).attempts = (monAt installed a).attempts)
    (pipes : u.external.pipes = s.external.pipes) (old : Fresh a s) : Fresh b u := by
  intro keys i q id2 phase atQ at2
  rw [session] at phase
  rw [attempts] at atQ
  rw [pipeBytes_of_pipes pipes]
  exact old keys i q id2 phase atQ at2

/-- While the session starts an attempt, PID 1 has no child. -/
theorem noChild_of_starting {h s w keys i} (inv : Invariant installed h s w)
    (phase : (monAt installed h).session.phase = .starting keys i) : outstandingChild h = none := by
  obtain ⟨_, active, q, atQ, child, _, _, waited⟩ :=
    ProvableZdr.Gate.Proof.Launch.monAt_starting_invariants inv.endpoint.monitor phase
  rw [ProvableZdr.Gate.Proof.Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
  simp [ProvableZdr.Gate.Proof.Launch.activeChild, active, atQ, child]

/-- The edges from `e` on, as a path from `e`'s source. -/
theorem path_from {pre post : List Edge} {e : Edge} {t}
    (reach : Reached installed (pre ++ e :: post) t) : DispatcherPath e.before (e :: post) t := by
  have fromBoot {h s} (r : Reached installed h s) : ∃ initial, DispatcherPath initial h s := by
    induction r with
    | boot => exact ⟨_, .nil⟩
    | snoc _ step ih =>
      obtain ⟨initial, path⟩ := ih
      exact ⟨initial, acceptedEdges_snoc path step⟩
  obtain ⟨initial, path⟩ := fromBoot reach
  clear reach
  induction pre generalizing initial with
  | nil => cases path with | cons step allowed tail => exact .cons step allowed tail
  | cons _ _ ih => cases path with | cons _ _ tail => exact ih _ tail

/-- Quiet edges keep `Fresh`. -/
theorem Fresh.along {pre tail : List Edge} {start s : KernelState} {w}
    (inv : Invariant installed (pre ++ tail) s w) (src : SourceFacts (pre ++ tail) s)
    (path : DispatcherPath start tail s)
    (quiet : ∀ x ∈ tail, x.call = none ∧ x.after.external.drivers.nsmRequests = x.before.external.drivers.nsmRequests)
    (old : Fresh pre start) : Fresh (pre ++ tail) s := by
  intro keys i q id2 phase atQ at2
  have child := noChild_of_starting inv phase
  obtain ⟨session, attempts, _⟩ := Pid1Prov.quietMonitor inv.endpoint.monitor quiet
  have obs := Pid1Prov.pipeObservations_along inv src child (fun x mem => .inl (quiet x mem).1) start path
  exact Fresh.of_same session attempts (congrArg Prod.fst obs) old keys i q id2 phase atQ at2

/-- A PID-1 instruction that keeps the NSM log, followed by passive edges from a solo state,
keeps `Fresh`. -/
theorem Fresh.after_jump {h s w pre e idle} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (split : h = pre ++ e :: idle) {i : StepInputs} (run : e.decision = .run i)
    (nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (solo : Solo pid1 e.after) (passive : ∀ x ∈ idle, parentInstruction x = none)
    (old : Fresh pre e.before) : Fresh h s := by
  have path := (last_segment (e := e) (split ▸ inv.reached)).2
  obtain ⟨_, _, quiet⟩ := NoChild.passive_path path solo passive
  subst split
  exact Fresh.along inv src (path_from inv.reached)
    (fun x mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ ⟨NoChild.run_call run, nsm⟩) (quiet x)) old

/-- Copy of the private `historyStep` (`Pid1Prov/ForkPipeOrigins.lean`). -/
theorem historyStep {h s w e} (inv : Invariant installed (h ++ [e]) s w) :
    ProvableZdr.Gate.Proof.Launch.StepEvo e (monAt installed h) (observe installed (monAt installed h) e) := by
  have step := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory ProvableZdr.Gate.Proof.Launch.stepEvo_at)
    installed (h ++ [e]) inv.endpoint.monitor
    (fun j lt => ProvableZdr.Gate.Proof.Launch.send82Quiet_of_invariant inv j (Nat.le_of_lt lt))
    (k := h.length) (e := e) (by simp)
  simpa using step

/-- The active attempt after an edge, from `StepEvo`: its pipes stay, or a `pipe2` reply that
created a pipe pushes it onto an attempt with fewer than three. -/
theorem active_pipes {h s w e keys i q} (prior : Invariant installed h e.before w)
    {w'} (inv' : Invariant installed (h ++ [e]) s w')
    (phase : (monAt installed h).session.phase = .starting keys i)
    (atQ : (monAt installed h).attempts[i]? = some q) :
    ∃ q', (monAt installed (h ++ [e])).attempts[i]? = some q' ∧ (q'.pipes = q.pipes ∨
      (q.pipes.size < 3 ∧ ∃ c id, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 293 ∧
        createdPipe e c = some id ∧ q'.pipes = q.pipes.push id)) := by
  obtain ⟨_, active, _⟩ := ProvableZdr.Gate.Proof.Launch.monAt_starting_invariants prior.endpoint.monitor phase
  obtain ⟨q', atQ', _, _, _, _, _, _, _, _, change⟩ := (historyStep inv').active_evo i q active atQ
  refine ⟨q', by simpa [monAt, monitor, List.foldl_append] using atQ', ?_⟩
  rcases change with same | ⟨_, small, rest⟩
  · exact .inl same
  · exact .inr ⟨small, rest⟩

/-- The reply to the input write keeps `Fresh`. -/
theorem Fresh.write_reply {h s w u w' es answers id0 fd0 count}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (inv' : Invariant installed (h ++ [⟨s, .reply answers, u, es⟩]) u w')
    (pipes : ProvableZdr.Gate.Proof.Launch.PipesState h 3 id0)
    (pend : ProvableZdr.Gate.Proof.Launch.PendingPipeWrite id0 fd0 count s)
    (step : Engine.step P s (.reply answers) = .next u es) (old : Fresh h s) :
    Fresh (h ++ [⟨s, .reply answers, u, es⟩]) u := by
  obtain ⟨keys, i, q, ph, atQ, _, _, full⟩ := pipes
  obtain ⟨size, first⟩ := full rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ph', _⟩ :=
    ProvableZdr.Gate.Proof.Launch.pipe_write_reply_step inv mi inv' ph atQ first pend step
  obtain ⟨q', atQ', change⟩ := active_pipes (e := ⟨s, .reply answers, u, es⟩) inv inv' ph atQ
  have same : q'.pipes = q.pipes := by
    rcases change with same | ⟨small, _⟩
    · exact same
    · omega
  intro keys2 i2 q2 id2 phase2 atQ2 at2
  have eq := phase2.symm.trans ph'
  injection eq with k1 i1
  subst k1 i1
  obtain rfl := Option.some.inj (atQ2.symm.trans atQ')
  rw [same] at at2
  obtain ⟨ne0, empty⟩ := old keys2 i2 q id2 ph atQ at2
  refine ⟨by rw [same]; exact ne0, ?_⟩
  have ne : id2 ≠ id0 := fun eq => ne0 (eq ▸ first)
  have kept := write_reply_others inv mi pend step id2 ne
  unfold Llama2c.pipeBytes KernelData.pipe? at empty ⊢
  rw [kept]
  exact empty

/-! ## The third `pipe2` -/

/-- A recorded reply of PID 1's pending call carries the call's arguments. -/
theorem reply_call_args {s u : KernelState} {answers : List Syscalls.Answer} {es : List Event} {c : Call}
    {caller : KernelData.PendingSyscall s.external pid1}
    (cur : s.external.current = some pid1) (pending : s.external.pendingSyscall? pid1 = some caller)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) :
    c.args = Engine.syscallArguments caller.entry.context := by
  simp [Edge.call, cur, pending] at seen
  rw [← seen]

/-- The descriptor behind a created pipe (as in `Pid1Prov.PipeAllocationAt.descriptor`). -/
theorem created_descriptor {e : Edge} {c : Call} {id : PipeId} (nr : c.nr = 293)
    (created : createdPipe e c = some id) :
    ∃ bytes file, c.result = some 0 ∧ memory e.after c.tid c.args.arg1.toNat 4 = some bytes ∧
      descriptorFile? e.after c.tid (little bytes) = some file ∧ file.target = .pipe id := by
  unfold createdPipe at created
  by_cases ok : c.result = some 0
  · simp only [nr, ok, beq_self_eq_true, Bool.and_self, guard, ↓reduceIte, Option.bind_eq_bind,
      Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at created
    obtain ⟨bytes, read, file, opened, target⟩ := created
    cases atPipe : file.target <;> rw [atPipe] at target <;> try cases target
    exact ⟨bytes, file, ok, read, opened, atPipe⟩
  · simp [nr, ok, guard, failure, Alternative.failure] at created

theorem byte_of {space : AddressSpace} {backing : BackingStore} {a : Nat} {x : UInt8}
    (h : (if AddressSpace.isUserAddress a then space.readByte? backing .read a else none) = some x) :
    AddressSpace.isUserAddress a = true ∧ space.readByte? backing .read a = some x := by
  by_cases hu : AddressSpace.isUserAddress a = true
  · rw [if_pos hu] at h; exact ⟨hu, h⟩
  · rw [if_neg hu] at h; cases h

theorem leBytes4 (v : Nat) : Extra.leBytes 4 v =
    [UInt8.ofNat v, UInt8.ofNat (v / 256), UInt8.ofNat (v / 65536), UInt8.ofNat (v / 16777216)] := by
  simp [Extra.leBytes, List.range, List.range.loop]

/-- Four bytes read back from a word the task holds. -/
theorem memory_of_taskBytes {u : KernelState} {addr rd : Nat} {rest : List UInt8} {bytes : ByteArray}
    (words : Extra.taskBytes u pid1 addr (Extra.leBytes 4 rd ++ rest))
    (read : memory u pid1 addr 4 = some bytes) : bytes = octets (Extra.leBytes 4 rd) := by
  rw [leBytes4] at words ⊢
  have w0 := words 0 (by simp)
  have w1 := words 1 (by simp)
  have w2 := words 2 (by simp)
  have w3 := words 3 (by simp)
  unfold Extra.taskByte at w0 w1 w2 w3
  unfold memory at read
  cases ht : u.external.task? pid1 with
  | none => simp [ht] at read
  | some t =>
    cases hs : u.external.space? t.space with
    | none => simp [ht, hs] at read
    | some space =>
      simp only [ht, hs, Option.bind_eq_bind, Option.bind_some] at w0 w1 w2 w3 read
      obtain ⟨u0, r0⟩ := byte_of w0
      obtain ⟨u1, r1⟩ := byte_of w1
      obtain ⟨u2, r2⟩ := byte_of w2
      obtain ⟨u3, r3⟩ := byte_of w3
      simp only [Nat.add_zero] at u0 r0
      have hreadP : (space.readPrefix u.external.backing .read addr 4).bytes =
          [UInt8.ofNat rd, UInt8.ofNat (rd / 256), UInt8.ofNat (rd / 65536), UInt8.ofNat (rd / 16777216)] := by
        simp only [AddressSpace.readPrefix, u0, u1, u2, u3, Bool.not_true, Bool.false_eq_true, ite_false, r0, r1,
          show addr + 1 + 1 = addr + 2 by omega, r2, show addr + 2 + 1 = addr + 3 by omega, r3]
        simp
      rw [hreadP] at read
      simpa [guard, pure] using read.symm

theorem little_leBytes4 {rd : Nat} (small : rd < 256) : little (octets (Extra.leBytes 4 rd)) = rd := by
  have byte : ∀ m : Nat, (UInt8.ofNat m).toNat = m % 256 := by
    intro m
    show (BitVec.ofNat 8 m).toNat = m % 256
    simp [BitVec.toNat_ofNat]
  unfold little
  rw [Contracts.Attempt.toList_octets, leBytes4]
  simp only [List.foldr_cons, List.foldr_nil, byte]
  omega

/-- The reply to the third `pipe2` makes `Fresh`. -/
theorem Fresh.pipe2_third {h s w u w' es answers}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (inv' : Invariant installed (h ++ [⟨s, .reply answers, u, es⟩]) u w') (mi' : MachineInv u)
    (pend : ProvableZdr.Gate.Proof.Launch.PendingPipe2 ProvableZdr.Gate.Proof.Launch.Pipe2Which.third.fildes
      ProvableZdr.Gate.Proof.Launch.Pipe2Which.third.retPC s)
    (prior : ProvableZdr.Gate.Proof.Launch.Pipe2Which.third.priorMon h s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Fresh (h ++ [⟨s, .reply answers, u, es⟩]) u := by
  obtain ⟨id0, fd0, ⟨keys0, i0, q0, ph0, atQ0, le2, eq2, _⟩, p0⟩ := prior
  obtain ⟨su, _, _, _, _, _, _, _, keys, i, q, ph, atQ, small, ph', _⟩ :=
    ProvableZdr.Gate.Proof.Launch.pipe2_reply_step inv mi inv' mi'
      (ProvableZdr.Gate.Proof.Launch.Pipe2Which.fildes_cases .third) pend step
  have e0 := ph0.symm.trans ph
  injection e0 with k0 j0
  subst k0 j0
  obtain rfl := Option.some.inj (atQ0.symm.trans atQ)
  have two : q0.pipes.size = 2 := by omega
  have first := eq2 two
  obtain ⟨q', atQ', change⟩ := active_pipes (e := ⟨s, .reply answers, u, es⟩) inv inv' ph atQ
  intro keys2 i2 q2 id2 phase2 atQ2 at2
  have e2 := phase2.symm.trans ph'
  injection e2 with k2 j2
  subst k2 j2
  obtain rfl := Option.some.inj (atQ2.symm.trans atQ')
  rcases change with same | ⟨_, c, id, call, tid, nr, created, pushed⟩
  · rw [same] at at2
    have := (Array.getElem?_eq_some_iff.mp at2).1
    omega
  · rw [pushed, Array.getElem?_push, two, if_pos rfl] at at2
    obtain rfl := Option.some.inj at2
    obtain ⟨bytes, file, res, read, opened, target⟩ := created_descriptor nr created
    obtain ⟨call0, hpend, hnr, ha1, ha2, _, _, _, _⟩ := pend.call
    have args := reply_call_args call0.selected hpend call
    have ok : u.regValue .rax = 0 := by
      have r := NoChild.reply_result su call0.selected call
      rw [res] at r
      have ti : (u.regValue .rax).toInt = 0 := (Option.some.inj r).symm
      exact BitVec.eq_of_toInt_eq (by simpa using ti)
    obtain ⟨rd, wr, fp⟩ := Pid1Prov.forkPair_at_reply inv mi mi'.fds.1 hpend hnr
      (Or.inr (Or.inr ha1)) (by rw [ha2]; decide) step ok
    rw [tid] at read opened
    change memory u pid1 c.args.arg1.toNat 4 = some bytes at read
    change descriptorFile? u pid1 (little bytes) = some file at opened
    rw [args] at read
    have hb := memory_of_taskBytes fp.words read
    have rdFile : ∃ g, descriptorFile? u pid1 rd = some g ∧ g.target = .pipe s.external.freshPipe := by
      rw [fp.files rd]
      by_cases eq : rd = wr
      · exact ⟨_, if_pos eq, rfl⟩
      · rw [if_neg eq, if_pos rfl]; exact ⟨_, rfl, rfl⟩
    obtain ⟨g, gAt, gTarget⟩ := rdFile
    have rdSmall : rd < 8 := by
      apply Classical.byContradiction
      intro big
      rw [mi'.fds.1.2.2.2.2.2.2.2.2 rd (Nat.le_of_not_lt big)] at gAt
      cases gAt
    rw [hb, little_leBytes4 (by omega), gAt] at opened
    obtain rfl := Option.some.inj opened
    rw [gTarget] at target
    injection target with idEq
    subst idEq
    refine ⟨?_, ?_⟩
    · rw [pushed, Array.getElem?_push, if_neg (by omega), first]
      intro eq
      exact (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.freshPipe_ne)
        p0.pipeEmpty (Option.some.inj eq).symm
    · simp [Llama2c.pipeBytes, fp.pipe]

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
