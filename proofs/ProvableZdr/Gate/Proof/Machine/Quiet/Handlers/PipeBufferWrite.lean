import ProvableZdr.Gate.TraceProofs.PipeWritePass
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWSend
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResumeRead
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferRead
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWrite

namespace ProvableZdr.Gate.Proof.ReadTail
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Quiet.Handlers

private theorem rets_bind {α β : Type} {I : α → Prop} {P : β → Prop} {a : SysM α} {f : α → SysM β}
    (first : Rets I a) (then_ : ∀ x, I x → Rets P (f x)) : Rets P (a >>= f) := by
  intro ctx last v ran
  obtain ⟨x, mid, left, right⟩ := Walk.run_bind_ok ran
  exact then_ x (first left) right

private theorem forIn_preserves {α β : Type} {I : β → Prop} (xs : List α)
    (f : α → β → SysM (ForInStep β)) (initial : β) (init : I initial)
    (each : ∀ x ∈ xs, ∀ b, I b → Rets (fun next => I next.value) (f x b)) :
    Rets I (forIn xs initial f) := by
  induction xs generalizing initial with
  | nil => exact Rets.ret init
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine rets_bind (each x List.mem_cons_self initial init) ?_
    intro step valid
    cases step with
    | done b => exact Rets.ret valid
    | yield b => exact ih b valid fun y hy => each y (List.mem_cons_of_mem x hy)

private theorem readBytes_length {space : AddressSpace} {backing : BackingStore} {a n} {bs : List UInt8}
    (read : space.readBytes backing a n = some bs) : bs.length = n := by
  unfold AddressSpace.readBytes at read
  simp only [guard] at read
  split at read
  · simp at read
    simp [← read]
  · cases read

/-- A successful gather returns all requested bytes, including when their input spans several iovecs. -/
theorem readBuffers_length (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Rets (fun out => ∀ bs, out = some bs → bs.length = n) (Files.readBuffers buffers n fault) := by
  intro ctx last out ran
  unfold Files.readBuffers at ran
  obtain ⟨st, mid, loop, rest⟩ := Walk.run_bind_ok ran
  let I (s : Option (Option (List UInt8)) × Nat × Nat × List (List UInt8)) :=
    (∀ bs, s.1 = some (some bs) → bs.length = n) ∧ s.2.2.1 + (s.2.2.2.map List.length).sum = n
  have valid : I st := by
    refine forIn_preserves buffers _ (none, 0, n, []) (I := I) (by simp [I]) ?_ loop
    rintro x hx ⟨r, segment, remaining, parts⟩ h
    intro c u next step
    dsimp only at step
    split at step
    · cases step
      exact ⟨by simp, h.2⟩
    · split at step
      · cases step
        exact ⟨by simp, h.2⟩
      · obtain ⟨_, _, _, step⟩ := Walk.run_bind_ok step
        split at step
        · cases step
          exact ⟨by simp, h.2⟩
        · obtain ⟨space, _, _, step⟩ := Walk.run_bind_ok step
          obtain ⟨sc, _, _, step⟩ := Walk.run_bind_ok step
          split at step
          next bytes read =>
            cases step
            have len : bytes.length = min remaining x.length := by
              split at read
              · exact readBytes_length read
              · contradiction
            refine ⟨by simp, ?_⟩
            change remaining - min remaining x.length + ((bytes :: parts).map List.length).sum = n
            simp only [List.map_cons, List.sum_cons, len]
            have old := h.2
            dsimp only at old
            omega
          next =>
            cases step
            exact ⟨by simp, h.2⟩
  obtain ⟨r, segment, remaining, parts⟩ := st
  dsimp only at rest
  cases r with
  | some value =>
    cases rest
    intro bs eq
    exact valid.1 bs (by simp [eq])
  | none =>
    dsimp only at rest
    split at rest
    · cases rest
    · split at rest
      · cases rest
        simp
      · cases rest
        rintro bs ⟨⟩
        have old := valid.2
        dsimp only at old
        simp_all [List.length_flatten]

/-- Every copy requested by a write pass has at least one byte and fits in a pipe page. -/
theorem writeChunks_size {p : Pipe} {count size : Nat} {first : Bool}
    (chunk : size ∈ p.writeChunks count first) : 0 < size ∧ size ≤ 4096 := by
  unfold Pipe.writeChunks at chunk
  dsimp only at chunk
  let m := if first then p.mergeLength count else 0
  change size ∈ (if m = 0 then [] else [m]) ++ _ at chunk
  rcases List.mem_append.mp chunk with merged | fresh
  · split at merged
    · contradiction
    · obtain rfl := List.mem_singleton.mp merged
      refine ⟨by omega, ?_⟩
      dsimp [m]
      split <;> try omega
      unfold Pipe.mergeLength
      split <;> try omega
      split <;> (first | change count % 4096 ≤ 4096; omega | decide)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp fresh
    have lt := Nat.lt_of_lt_of_le (List.mem_range.mp hi) (Nat.min_le_right ..)
    change i < ((count - m) + 4096 - 1) / 4096 at lt
    change 0 < min 4096 ((count - m) - i * 4096) ∧ min 4096 ((count - m) - i * 4096) ≤ 4096
    omega

private theorem merge_chunk_room {p : Pipe} {count size : Nat} {last : Pipe.Buffer}
    (nonzero : p.mergeLength count ≠ 0) (head : (p.writeChunks count true)[0]? = some size)
    (tail : p.buffers.getLast? = some last) : last.offset + last.bytes.length + size ≤ 4096 := by
  have eq : p.mergeLength count = size := by simpa [Pipe.writeChunks, nonzero] using head
  unfold Pipe.mergeLength at nonzero eq
  rw [tail] at nonzero eq
  split at eq <;> simp_all [Pipe.pageSize, BackingStore.pageSize]

/-- Index zero sees the initial state. Later iterations only require the invariant. -/
private theorem forIn_zipIdx {α β : Type} {I : β → Prop} (xs : List α)
    (f : α × Nat → β → SysM (ForInStep β)) (initial : β) (init : I initial)
    (each : ∀ x ∈ xs.zipIdx, ∀ b, I b → (x.2 = 0 → b = initial) →
      Rets (fun next => I next.value) (f x b)) : Rets I (forIn xs.zipIdx initial f) := by
  cases xs with
  | nil => exact Rets.ret init
  | cons x xs =>
    rw [List.zipIdx_cons] at each ⊢
    rw [List.forIn_cons]
    refine rets_bind (each _ List.mem_cons_self _ init (fun _ => rfl)) ?_
    intro next ok
    cases next with
    | done b => exact Rets.ret ok
    | yield b =>
      refine forIn_preserves _ _ _ ok ?_
      intro y hy state valid
      apply each y (List.mem_cons_of_mem _ hy) state valid
      have pos := List.le_snd_of_mem_zipIdx hy
      omega

/-- Bytes appended by the successful copies in a write pass. -/
private def Placed (original q : Pipe) (n : Nat) : Prop :=
  ∃ bytes, q.buffers.flatMap (·.bytes) = original.buffers.flatMap (·.bytes) ++ bytes ∧ bytes.length = n

private theorem Placed.push {p q : Pipe} {n size} {bs : List UInt8} (old : Placed p q n)
    (length : bs.length = size) : Placed p (({q with cachedPages := q.cachedPages - 1} : Pipe).push bs) (n + size) := by
  obtain ⟨prior, queue, placed⟩ := old
  exact ⟨prior ++ bs, by simp [Pipe.push, queue, List.append_assoc], by simp [placed, length]⟩

private theorem Placed.merge {p q : Pipe} {n size} {bs : List UInt8} (old : Placed p q n)
    (buffer : q.buffers.getLast? ≠ none) (length : bs.length = size) : Placed p (q.merge bs) (n + size) := by
  obtain ⟨prior, queue, placed⟩ := old
  obtain ⟨b, last⟩ := Option.ne_none_iff_exists'.mp buffer
  obtain ⟨head, parts⟩ := List.getLast?_eq_some_iff.mp last
  refine ⟨prior ++ bs, ?_, by simp [placed, length]⟩
  rw [← List.append_assoc, ← queue]
  simp [Pipe.merge, parts, List.append_assoc]

private theorem errno_ne_one (err : Errno) : err.result ≠ 1 := by
  intro one
  have neg := Sub.KfFields.SinkResumeRead.errno_toInt_neg err
  rw [one] at neg
  exact (by decide : ¬ (1 : BitVec 64).toInt < 0) neg

/-- The exact appended suffix on a write pass that entered its chunk loop. -/
private structure AppendedTo (id : PipeId) (pipe : Pipe) (written : Nat) (k u : KernelData) (out : Outcome) : Prop where
  suffix : ∃ bytes, pbytes u id = pipe.buffers.flatMap (·.bytes) ++ bytes ∧
    (written = 0 → out = .returns 1 → bytes ≠ [])
  other : ∀ j, j ≠ id → pbytes u j = pbytes k j

private theorem block_ne_one (wait : Wait) : Rets (fun v : Outcome => v ≠ .returns 1) (block wait) := by
  intro ctx last out ran
  unfold block at ran
  obtain ⟨_, _, _, next⟩ := Walk.run_bind_ok ran
  obtain ⟨_, _, _, finish⟩ := Walk.run_bind_ok next
  cases finish
  decide

set_option maxHeartbeats 2000000 in
open ProvableZdr.Gate.FrameProofs in
private theorem passTail_frame (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (bufs : List UserBuffer) (count written : Nat) (first : Bool) (p : Pipe)
    (failure : Option (Nat × Errno × Nat)) (pv : ValidBuffers p) :
    ∀ {ctx last : Context} {out}, (PipePass.passTail file opened id bufs count written first p failure).run ctx = .ok (out,last) →
      PreservesBuffers ctx.kernel last.kernel ∧ AppendedTo id p written ctx.kernel last.kernel out := by
  intro ctx last out ran
  unfold PipePass.passTail at ran
  obtain ⟨st, mid, loop, rest⟩ := Walk.run_bind_ok ran
  have updated : ValidBuffers st.2.1 ∧ Placed p st.2.1 st.2.2.1 := by
    refine forIn_zipIdx _ _ _ (I := fun s => ValidBuffers s.2.1 ∧ Placed p s.2.1 s.2.2.1)
      ⟨pv, [], by simp, rfl⟩ ?_ loop
    rintro ⟨size, index⟩ mem ⟨remaining, q, placed, stopped⟩ qv initial
    obtain ⟨positive, fits⟩ := writeChunks_size (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp mem))
    dsimp only at qv initial
    intro c l next step
    dsimp only at step
    generalize (Option.filter (fun (x : Nat × Errno × Nat) => x.1 == index) failure).map Prod.snd = chosen at step
    split at step
    · split at step <;> cases step
      exact qv
    · cases merge : first && p.mergeLength count != 0 && index == 0 with
      | true =>
        simp only [merge, ↓reduceIte] at step
        obtain ⟨someBytes, _, gather, finish⟩ := Walk.run_bind_ok step
        cases someBytes with
        | none =>
          dsimp only at finish
          split at finish <;> cases finish
          exact qv
        | some bytes =>
          dsimp only at finish
          split at finish <;> cases finish
          have cond := Bool.and_eq_true_iff.mp merge
          have zero : index = 0 := eq_of_beq cond.2
          have orig : q = p := congrArg (fun (s : List UserBuffer × Pipe × Nat × Option Errno) => s.2.1)
            (initial zero)
          have firstTrue := (Bool.and_eq_true_iff.mp cond.1).1
          have nz : p.mergeLength count ≠ 0 := by simpa using (Bool.and_eq_true_iff.mp cond.1).2
          subst q
          refine ⟨ValidBuffers.merge qv.1 ?_, qv.2.merge ?_ (readBuffers_length _ _ _ gather bytes rfl)⟩
          · intro last tail
            rw [readBuffers_length _ _ _ gather bytes rfl]
            exact merge_chunk_room nz (by simpa [zero, firstTrue] using List.mk_mem_zipIdx_iff_getElem?.mp mem) tail
          · intro empty
            simp [Pipe.mergeLength, empty] at nz
      | false =>
        simp only [merge, Bool.false_eq_true, ↓reduceIte] at step
        obtain ⟨someBytes, _, gather, finish⟩ := Walk.run_bind_ok step
        cases someBytes with
        | none =>
          dsimp only at finish
          split at finish <;> cases finish
          exact qv
        | some bytes =>
          dsimp only at finish
          split at finish <;> cases finish
          have eq := readBuffers_length _ _ _ gather bytes rfl
          exact ⟨ValidBuffers.push (p := {q with cachedPages := q.cachedPages - 1}) qv.1
            (fun empty => by simp [empty] at eq; omega) (by omega), qv.2.push eq⟩
  have before : mid.kernel = ctx.kernel := by
    apply reads_forIn _ _ _ _ loop
    intro x b
    repeat' first | peel_jp | use_jp | (with_reducible exact reads_readBuffers _ _ _) | reads_step
  rcases st with ⟨remaining, q, placed, stopped⟩
  obtain ⟨_, installed, put, rest⟩ := Walk.run_bind_ok rest
  have table := Sub.KfFields.SinkRead.setPipe_run put
  have after : PipesSame installed.kernel last.kernel := by
    exact Sub.KfFields.SinkRead.from_run (R := PipesSame) (by repeat' hwalk) rest
  constructor
  · intro valid
    apply PipeBuffersValid.congr after
    rw [table, before]
    exact valid.insert updated.1
  · obtain ⟨bytes, published, length⟩ := updated.2
    refine ⟨⟨bytes, ?_, ?_⟩, ?_⟩
    · rw [pbytes_congr after, table, pbytes_insert_eq]
      exact published
    · intro rfl reported empty
      have zero : placed = 0 := by simpa [empty] using length.symm
      subst placed
      dsimp +zetaHave only at rest
      suffices bad : Rets (fun v : Outcome => v ≠ .returns 1) _ from bad rest reported
      have err (e : Errno) : Outcome.returns (PipePass.writeResult (0 + 0) e) ≠ .returns 1 :=
        fun h => errno_ne_one e (Outcome.returns.inj h)
      cases stopped <;> dsimp only
      all_goals repeat' first
        | with_reducible exact Rets.stop _
        | with_reducible exact block_ne_one _
        | (with_reducible refine Rets.ret ?_; first | exact err _ | decide)
        | with_reducible refine Rets.bind (fun _ => ?_)
        | with_reducible apply Rets.branch
        | split
    · intro j different
      rw [pbytes_congr after, table, before, pbytes_insert_ne _ _ different]


set_option quotPrecheck false
local notation "WritePass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass

/-- A pass appends to its target. A return of one with no earlier progress leaves a byte there. -/
structure WriteQueue (id : PipeId) (written : Nat) (k u : KernelData) (out : Outcome) : Prop where
  appends : ∀ j, pbytes k j <+: pbytes u j
  filled : written = 0 → out = .returns 1 → pbytes u id ≠ []

private def AfterAnswers (k : KernelData) (P : KernelData → Outcome → Prop) (op : SysM Outcome) : Prop :=
  ∀ {ctx last : Context} {out}, ctx.kernel = k → op.run ctx = .ok (out,last) → P last.kernel out

private theorem AfterAnswers.bind {α : Type} {k P} {op : SysM α} {f : α → SysM Outcome}
    (reads : ProvableZdr.Gate.Proof.Walk.Reads op) (next : ∀ x, AfterAnswers k P (f x)) :
    AfterAnswers k P (op >>= f) := by
  intro ctx last out same ran
  obtain ⟨x, mid, old, rest⟩ := Walk.run_bind_ok ran
  exact next x ((reads old).trans same) rest

private theorem AfterAnswers.stop {k P} (why : Stop) : AfterAnswers k P (throw why) := by
  rintro _ _ _ _ ⟨⟩

set_option maxHeartbeats 2500000 in
open ProvableZdr.Gate.FrameProofs in
private theorem writePass_facts (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (bufs : List UserBuffer) (count written : Nat) (first : Bool) {ctx last : Context} {out : Outcome}
    (ready : Files.DeliveryReady ctx.kernel) (valid : PipeBuffersValid ctx.kernel)
    (ran : (WritePass file opened id bufs count written first).run ctx = .ok (out, last)) :
    PipeBuffersValid last.kernel ∧ WriteQueue id written ctx.kernel last.kernel out := by
  change (PipePass.writePassChoice file opened id bufs count written first).run ctx = .ok (out, last) at ran
  rw [PipePass.writePassChoice_eq] at ran
  unfold PipePass.writePass at ran
  obtain ⟨p, input, got, rest⟩ := Walk.run_bind_ok ran
  obtain ⟨inputEq, found⟩ := Sub.KfFields.SinkRead.pipeOf_run got
  subst input
  have step := Transfers.run_get_bind rest
  dsimp only at step
  split at step
  · obtain ⟨tid, a, current, step⟩ := Walk.run_bind_ok step
    obtain ⟨task, b, selected, step⟩ := Walk.run_bind_ok step
    obtain ⟨sent, sc, signal, step⟩ := Walk.run_bind_ok step
    have aeq := ProvableZdr.Gate.Proof.Walk.Reads.current current
    have beq := ProvableZdr.Gate.Proof.Walk.Reads.task selected
    have same := (Sub.KfFields.SinkRWSend.rp_tkill tid task _ signal (beq.trans aeq ▸ ready)).2
    have after : PipesSame sc.kernel last.kernel :=
      Sub.KfFields.SinkRead.from_run (R := PipesSame) (by repeat' hwalk) step
    have kept := Eq.trans after (same.trans (congrArg KernelData.pipes (beq.trans aeq)))
    refine ⟨valid.congr kept, fun j => ?_, ?_⟩
    · rw [pbytes_congr kept]
      exact List.prefix_refl _
    · intro rfl reported
      obtain ⟨_, _, _, finish⟩ := Walk.run_bind_ok step
      cases sent <;> cases finish <;> contradiction
  · let post (k : KernelData) (v : Outcome) := PipeBuffersValid k ∧ WriteQueue id written ctx.kernel k v
    have tail (failure) : AfterAnswers ctx.kernel post
        (PipePass.passTail file opened id bufs count written first p failure) := by
      intro start stop v equal ran
      have facts := passTail_frame file opened id bufs count written first p failure (valid id p found) ran
      obtain ⟨bs, suffix, placed⟩ := facts.2.suffix
      refine ⟨facts.1 (by rw [equal]; exact valid), fun j => ?_, ?_⟩
      · by_cases target : j = id
        · subst j
          refine ⟨bs, ?_⟩
          simpa only [pbytes, found, Option.map_some, Option.getD_some] using suffix.symm
        · rw [facts.2.other _ target, equal]
          exact List.prefix_refl _
      · intro zero reported
        rw [suffix]
        exact List.append_ne_nil_of_right_ne_nil _ (placed zero reported)
    have choice (n : Nat) : ProvableZdr.Gate.Proof.Walk.Reads (Syscalls.Pipe.WriteChoice.read n) := by
      unfold Syscalls.Pipe.WriteChoice.read peekAnswers
      repeat' first
        | with_reducible exact reads_discard ProvableZdr.Gate.Proof.Walk.Reads.answer
        | reads_step
    suffices parsed : AfterAnswers ctx.kernel post _ from parsed rfl step
    repeat' first
      | with_reducible exact tail _
      | with_reducible refine AfterAnswers.bind (choice _) (fun _ => ?_)
      | use_jp
      | peel_jp
      | with_reducible refine AfterAnswers.bind ProvableZdr.Gate.Proof.Walk.Reads.getState (fun _ => ?_)
      | with_reducible refine AfterAnswers.bind ProvableZdr.Gate.Proof.Walk.Reads.answer (fun _ => ?_)
      | with_reducible refine AfterAnswers.bind (ProvableZdr.Gate.Proof.Walk.Reads.ret _) (fun _ => ?_)
      | with_reducible refine AfterAnswers.bind (ProvableZdr.Gate.Proof.Walk.Reads.stop _) (fun _ => ?_)
      | with_reducible refine AfterAnswers.bind (reads_discard ProvableZdr.Gate.Proof.Walk.Reads.answer) (fun _ => ?_)
      | with_reducible exact AfterAnswers.stop _
      | split

/-- A fresh or resumed write preserves every pipe buffer, including after a short or faulted copy. -/
theorem PreservesBuffers.writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (bufs : List UserBuffer) (count written : Nat) (first : Bool) {ctx last : Context} {out : Outcome}
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (WritePass file opened id bufs count written first).run ctx = .ok (out, last)) :
    PreservesBuffers ctx.kernel last.kernel :=
  fun valid => (writePass_facts file opened id bufs count written first ready valid ran).1

theorem writePass_queue (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (bufs : List UserBuffer) (count written : Nat) (first : Bool) {ctx last : Context} {out : Outcome}
    (ready : Files.DeliveryReady ctx.kernel) (valid : PipeBuffersValid ctx.kernel)
    (ran : (WritePass file opened id bufs count written first).run ctx = .ok (out, last)) :
    WriteQueue id written ctx.kernel last.kernel out :=
  (writePass_facts file opened id bufs count written first ready valid ran).2

theorem PreservesBuffers.resumeWrite (file : OpenFileId) (bufs : List UserBuffer) (count done : Nat)
    {ctx last : Context} {out : Outcome} (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Pipe.resumeWrite file bufs count done).run ctx = .ok (out, last)) :
    PreservesBuffers ctx.kernel last.kernel := by
  obtain ⟨_, _, _, _, run⟩ := Sub.KfFields.SinkResumeRead.getPipe_bind ran
  exact writePass _ _ _ _ _ _ false ready run

end ProvableZdr.Gate.Proof.ReadTail
