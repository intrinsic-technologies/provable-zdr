import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Walk
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Since
import ProvableZdr.Gate.Proof.Machine.ForkHistoryDefs
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv

/-! # PID 1's descriptor words along a kept row

`BssFdStepSrc` is `ForkHistoryDefs.BssFdSlotsStep` with the step's `SourceFacts` instead of only
`MachineInv`: every accepted edge other than PID 1's own instruction at one of the sixteen writers
`bssFdWriterPCs` and the reply to its `pipe2` keeps `ACTIVE` (`0x44e001`), the pipe words
(`[0x451080, 0x451098)`) and the model descriptor (`[0x5510dc, 0x5510e0)`). The main proof
(`Sub.Kept.bssFdSlotsStep_of_spill`) sits above `Machine/Invariant.lean`, so the facts here take
the source form as an explicit premise.

`words_stays` is the words' `ledger_stays`. Since an earlier history `g`, PID 1 has stayed on spans
`L` that hold no descriptor SYSCALL together with its return (`fdSafe L`), and none of its own
instructions since was a writer. Then the words are those at the end of `g`. A kept row gives the
second condition from its live spans (`writerFree`): no own instruction after the last anchor step
is at an anchor (`Row.Since`). `idle_words` is the case of idle edges, `pipe2_keeps` the reply to
PID 1's `pipe2`: it keeps every descriptor byte outside its eight-byte buffer. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open Sub.Pid1OpenSites Sub.Kept

/-- `BssFdSlotsStep` at the step's source facts (premise). -/
def BssFdStepSrc : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s d = .next u es →
    (∀ i, d = .run i → Control.selected s → s.RIP ∉ bssFdWriterPCs) →
    (∀ answers call, d = .reply answers → s.external.pendingSyscall? pid1 = some call →
      Engine.syscallNumber call.entry.context ≠ 293) →
    ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a

/-- No span holds a writer PC. -/
def writerFree (L : List Span) : Bool :=
  bssFdWriterPCs.all fun x => !(L.any fun p => p.has x.toNat)

theorem writers_reached : bssFdWriterPCs.all (fun x => ReleasePC.reached x.toNat) = true := by
  decide +kernel

/-- PID 1's instruction on writer-free spans is no writer. -/
theorem not_writer {L : List Span} (free : writerFree L = true) {h : List Edge} {s : KernelState}
    (stays : StaysOn L h s) (sel : Control.selected s) : s.RIP ∉ bssFdWriterPCs := by
  intro mem
  have reached := List.all_eq_true.mp writers_reached _ mem
  obtain ⟨p, pm, pon⟩ := stays _ (here_capture sel) reached
  have one := List.all_eq_true.mp free _ mem
  have hit : (L.any fun p => p.has s.RIP.toNat) = true :=
    List.any_eq_true.mpr ⟨p, pm, has_of_on pon⟩
  simp [hit] at one

/-- A reply to PID 1's pending `pipe2` is a descriptor reply. -/
theorem fdReply_of_pipe2 {s : KernelState} {answers : List Syscalls.Answer} {u : KernelState}
    {es : List Event} {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 293) :
    ∃ c, fdReply ⟨s, .reply answers, u, es⟩ = some c := by
  obtain ⟨cur, _, _⟩ := pendingSyscall_lookup call
  refine ⟨(293, Engine.syscallArguments call.entry.context), ?_⟩
  simp [fdReply, cur, pending, nr]

/-- The words are unchanged since `g` while PID 1 stays on spans with no descriptor SYSCALL
together with its return and none of its own instructions is a writer. `s0` is the state at the end
of `g`. -/
theorem words_stays (bss : BssFdStepSrc) {L : List Span} (safe : fdSafe L = true)
    (g : List Edge) (s0 : KernelState) : ∀ n {h s w},
    h.length ≤ n → Invariant installed h s w → SourceFacts h s →
    ∀ rest, h = g ++ rest →
    ((rest = [] ∧ s = s0) ∨ ∃ x post, rest = x :: post ∧ x.before = s0) →
    (∀ pre x post, rest = pre ++ x :: post → StaysOn L (g ++ pre) x.before) →
    (∀ pre x post, rest = pre ++ x :: post → ∀ i, x.decision = .run i →
      Control.selected x.before → x.before.RIP ∉ bssFdWriterPCs) →
    StaysOn L h s → (∃ ctx, Here s ctx) →
    ∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte s0 a := by
  intro n
  induction n with
  | zero =>
    intro h s w len _ _ rest split start _ _ _ _ a _
    have : h = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    obtain ⟨_, rfl⟩ := List.append_eq_nil_iff.mp split.symm
    rcases start with ⟨_, rfl⟩ | ⟨x, post, bad, _⟩
    · rfl
    · cases bad
  | succ n ih =>
    intro h s w len inv src rest split start stays noWriter last here a addr
    rcases nil_or_snoc rest with rfl | ⟨pre, x, rfl⟩
    · rcases start with ⟨_, rfl⟩ | ⟨x, post, bad, _⟩
      · rfl
      · cases bad
    cases hreach : inv.reached with
    | boot _ loaded =>
      simp at split
    | @snoc hist sb d _ es _ step =>
      have eqs := List.append_inj' (s₁ := hist) (t₁ := [⟨sb, d, s, es⟩]) (s₂ := g ++ pre)
        (t₂ := [x]) (by rw [← List.append_assoc] at split; exact split) rfl
      obtain ⟨rfl, hx⟩ := eqs
      obtain rfl := (List.singleton_inj.mp hx).symm
      have short : (g ++ pre).length ≤ n := by simp at len ⊢; omega
      obtain ⟨v, arch⟩ := inv.prefix (g ++ pre).length ⟨sb, d, s, es⟩ (by simp)
      have prior : Invariant installed (g ++ pre) sb v := by simpa only [List.take_left] using arch
      have srcB : SourceFacts (g ++ pre) sb :=
        src_at src (pre := g ++ pre) (x := ⟨sb, d, s, es⟩) (tail := []) (by simp)
      have before : StaysOn L (g ++ pre) sb := stays pre _ [] rfl
      obtain ⟨c0, here0⟩ := here
      have hereSrc := here_back prior srcB.machine step here0
      have staysPre : ∀ pre' x' post', pre = pre' ++ x' :: post' →
          StaysOn L (g ++ pre') x'.before :=
        fun pre' x' post' sp => stays pre' x' (post' ++ [⟨sb, d, s, es⟩]) (by rw [sp]; simp)
      have writerPre : ∀ pre' x' post', pre = pre' ++ x' :: post' → ∀ i, x'.decision = .run i →
          Control.selected x'.before → x'.before.RIP ∉ bssFdWriterPCs :=
        fun pre' x' post' sp => noWriter pre' x' (post' ++ [⟨sb, d, s, es⟩]) (by rw [sp]; simp)
      have startPre : (pre = [] ∧ sb = s0) ∨ ∃ y post, pre = y :: post ∧ y.before = s0 := by
        rcases start with ⟨bad, _⟩ | ⟨y, post, eq, yb⟩
        · simp at bad
        · cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at eq
            obtain ⟨rfl, _⟩ := eq
            exact .inl ⟨rfl, yb⟩
          | cons z zs =>
            simp only [List.cons_append, List.cons.injEq] at eq
            obtain ⟨rfl, _⟩ := eq
            exact .inr ⟨z, zs, rfl, yb⟩
      have old := ih short prior srcB pre rfl startPre staysPre writerPre before hereSrc a addr
      rw [← old]
      refine bss prior srcB step (fun i hd sel => noWriter pre _ [] rfl i hd sel) ?_ a addr
      intro answers call hd pending nr
      subst hd
      obtain ⟨c, fd⟩ := fdReply_of_pipe2 (u := s) (es := es) (answers := answers) pending nr
      exact fdReply_off safe prior srcB.machine step fd before last here0

/-- Idle edges after `x`, with PID 1 showing one context at the end, keep the words. -/
theorem idle_words (bss : BssFdStepSrc) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {pre : List Edge} {x : Edge} {post : List Edge} {ctx : ThreadContext}
    (split : h = pre ++ x :: post) (since : Unmoved ctx post)
    (shown : Control.scrubContext s = some ctx) :
    ∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte x.after a := by
  have onP : ∀ (g : List Edge) (c : ThreadContext), c = ctx →
      ∃ p ∈ [Span.at ctx.RIP.toNat], onSpan g c p := by
    rintro g c rfl
    exact ⟨_, List.mem_singleton_self _, ⟨Nat.le_refl _, Nat.le_refl _, List.nil_prefix⟩⟩
  have start : (post = [] ∧ s = x.after) ∨ ∃ y post', post = y :: post' ∧ y.before = x.after := by
    obtain ⟨_, path⟩ := CallSetup.last_segment (e := x) (split ▸ inv.reached)
    cases post with
    | nil => cases path; exact .inl ⟨rfl, rfl⟩
    | cons y post' => cases path; exact .inr ⟨_, _, rfl, rfl⟩
  refine words_stays bss (fdSafe_single ctx.RIP.toNat) (pre ++ [x]) x.after h.length
    (Nat.le_refl _) inv src post (by rw [split]; simp) start ?_ ?_ ?_ ⟨ctx, .inl shown⟩
  · intro pre' y post' sp c here _
    have shownY := (since y (by rw [sp]; simp)).1
    exact onP _ c (Here.unique here (.inl shownY))
  · intro pre' y post' sp i hd sel
    exact ((since y (by rw [sp]; simp)).2 ⟨i, hd, sel⟩).elim
  · intro c here _
    exact onP _ c (Here.unique here (.inl shown))

/-- A reply to PID 1's pending `pipe2` keeps every descriptor byte outside its buffer. -/
theorem pipe2_keeps {h s answers u es} (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 293) :
    ∀ a, BssFdAddress a → (a < (Engine.syscallArguments call.entry.context).arg1.toNat ∨
      (Engine.syscallArguments call.entry.context).arg1.toNat + 8 ≤ a) →
      Control.gateByte u a = Control.gateByte s a := by
  intro a fd out
  let buf := (Engine.syscallArguments call.entry.context).arg1.toNat
  have pk := src.extra.prefixData src.machine
  obtain ⟨rel, _⟩ := avoidRel_nonPid1Run (Q := fun b => BssFdAddress b ∧ (b < buf ∨ buf + 8 ≤ b))
    pk src.extra.noKvmDevice src.machine (fun i hd => by cases hd)
    (fun answers' call' _ _ pend' => by
      obtain rfl : call = call' := Option.some.inj (pending.symm.trans pend')
      unfold AvoidRel.SyscallWriteDisjoint
      rw [show (Engine.syscallNumber call.entry.context).toNat = 293 by rw [nr]; rfl]
      intro i lt q
      have := q.2
      omega)
    (fun _ _ _ _ hd => by cases hd) step
  have bssA : Pid1BssAddress a := by
    unfold Pid1BssAddress
    rcases fd with rfl | ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> omega
  rw [gateByte_eq_data, gateByte_eq_data]
  exact rel.bytes pk a bssA ⟨fd, out⟩

/-! ## Words -/

/-- The four little-endian bytes of `v` at `a` in PID 1's memory. -/
def WordAt (s : KernelState) (a v : Nat) : Prop := Extra.taskBytes s pid1 a (Extra.leBytes 4 v)

theorem leBytes_length (v : Nat) : (Extra.leBytes 4 v).length = 4 := by simp [Extra.leBytes]

/-- A word in the descriptor bytes carries over between states with the same descriptor bytes. -/
theorem wordAt_of_eq {s s0 : KernelState} {a v : Nat} (fd : ∀ j < 4, BssFdAddress (a + j))
    (eq : ∀ b, BssFdAddress b → Control.gateByte s b = Control.gateByte s0 b) (w : WordAt s0 a v) :
    WordAt s a v := by
  intro i lt
  have l4 : i < 4 := by rw [leBytes_length] at lt; exact lt
  have one := w i lt
  change Control.gateByte s (a + i) = _
  rw [eq _ (fd i l4)]
  exact one

theorem fd_pipes {a : Nat} (lo : 0x451080 ≤ a) (hi : a + 4 ≤ 0x451098) :
    ∀ j < 4, BssFdAddress (a + j) := by
  intro j lt
  exact .inr (.inl ⟨by omega, by omega⟩)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
