import ProvableZdr.Gate.Proof.Sub.SealSite.PlainZero
import ProvableZdr.Gate.Proof.Sub.Kept.Edge
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Contracts.Receive.LoadSym

/-! The reply plaintext: PID 1's view across edges it does not run on.

After the fork PID 1 is no longer alone: between two of its instructions other tasks run and the
kernel works. A walk along PID 1's code then speaks about PID 1's context (`Here`), running or
parked, and about the bytes of its BSS. `peer_view` says an edge on which PID 1 does not run, and
during which it carries no call, changes neither. `free_of_stay` gives "carries no call" from a
row whose spans hold no SYSCALL. `Word` is a little-endian value in the BSS, and `Word.load` reads
it as the instruction's memory operand. -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open ProvableZdr.Gate.Proof.CallSetup ProvableZdr.Gate.Proof.Census ProvableZdr.Gate.Proof.WriteCensus
open ProvableZdr.Gate.Proof.Sub.Kept ProvableZdr.Gate.Proof.Launch ProvableZdr.Gate.CryptoBridge X86Proofs.Lift

/-- The engine's parts at a reached state, from the main proof's source facts. -/
theorem parts_of_source (source : ReachedSource) {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) : Parts h s :=
  Sub.Kept.parts_of_src (source inv)

/-- No SYSCALL of the measured table lies in these spans. -/
def callFree (l : List Span) : Bool :=
  l.all fun p => Coverage.syscallRows.all fun q => !(decide (p.lo ≤ q.1) && decide (q.1 ≤ p.hi))

/-- While PID 1 stays on spans without a SYSCALL it carries no call. -/
theorem free_of_stay (source : ReachedSource) {l : List Span} (free : callFree l = true)
    {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (stay : ∀ ctx, Here s ctx → ReleasePC.reached ctx.RIP.toNat = true → ∃ p ∈ l, onSpan h ctx p) :
    ∀ task entry, s.external.task? pid1 = some task → ¬ Coverage.Carries task.phase entry := by
  intro task entry found carries
  have parts := parts_of_source source inv
  obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries parts.machine found carries
  have issue : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - (2 : BitVec 64) = pc
    rw [rip]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨p, mem, lo, hi, _⟩ := stay _ (.inr ⟨task, entry, found, carries, rfl⟩)
    (by rw [issue]; exact row_reached regs.row)
  rw [issue] at lo hi
  have none := List.all_eq_true.mp (List.all_eq_true.mp free p mem) _ regs.row
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at none
  rcases none with n | n <;> exact n (by assumption)

/-- An edge on which PID 1 does not run, while it carries no call, keeps PID 1's context and the
bytes of its BSS. -/
theorem peer_view (source : ReachedSource) {h : List Edge} {s u : KernelState} {w : Cursor}
    {d : Decision} {es : List Event} (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (free : ∀ task entry, s.external.task? pid1 = some task → ¬ Coverage.Carries task.phase entry) :
    (∀ v, Here u v → Here s v) ∧
      ∀ a, 0x408000 ≤ a → a < 0x554728 → Control.gateByte u a = Control.gateByte s a := by
  have parts := parts_of_source source inv
  obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv parts.machine step notOwn
  constructor
  · rintro v (shown | ⟨task, entry, found, carries, rfl⟩)
    · rcases frame.visible v shown with prev | ⟨old, entry, _, was, carries, _⟩
      · exact .inl prev
      · exact (free old entry was carries).elim
    · obtain ⟨old, was, carries'⟩ := frame.carries task entry found carries
      exact (free old entry was carries').elim
  · intro a lo hi
    refine peer_step_bytes (Q := fun a => 0x408000 ≤ a ∧ a < 0x554728) (fun _ q => q) inv parts step
      notOwn ?_ ?_ a ⟨lo, hi⟩
    · intro call
      exact (free call.task call.entry (TaskAt.lookup call.toTaskAt) (.inl (pending_phase call))).elim
    · intro task entry wait found phase
      exact (free task entry found (.inr (.inl ⟨wait, phase⟩))).elim

/-- A "since" fact of a row without crypto-return anchors, opened at its anchor step: the anchor
edge, the waiting session carried from the end of that edge, and the induction along the later
edges, on each of which PID 1 is on the row before it. The row's SYSCALL positions complete no
call that moves a waiting session. -/
theorem since_frame (machine : Receive.ReachedMachineInv) {r : Row} (plain : r.returns = [])
    (quiet : quietSpans (r.live ++ r.anchors) = true)
    {h : List Edge} {s : KernelState} {w : Cursor} {val : X86.Syntax.Reg → BitVec 64}
    (inv : Invariant installed h s w) (since : r.Since h s val) :
    ∃ (h0 : List Edge) (s0 u0 : KernelState) (i0 : StepInputs) (es0 : List Event) (w0 w1 : Cursor),
      Invariant installed h0 s0 w0 ∧ Control.selected s0 ∧
      (∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture s0) p) ∧
      Engine.step P s0 (.run i0) = .next u0 es0 ∧
      Invariant installed (h0 ++ [⟨s0, .run i0, u0, es0⟩]) u0 w1 ∧
      (∀ {keys : Keys} {i r' : Nat} {f : Frame},
        W keys i r' f (monAt installed (h0 ++ [⟨s0, .run i0, u0, es0⟩])) → W keys i r' f (monAt installed h)) ∧
      ∀ {J : KernelState → Prop}, J u0 →
        (∀ {h1 : List Edge} {x : Edge} {wa wb : Cursor}, Invariant installed h1 x.before wa →
          Invariant installed (h1 ++ [x]) x.after wb →
          (∀ ctx, Here x.before ctx → ReleasePC.reached ctx.RIP.toNat = true →
            ∃ p ∈ r.live ++ r.anchors, onSpan h1 ctx p) → J x.before → J x.after) → J s := by
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, run0, sel0, anchored, _, _, stay, _⟩ := since
  have anchor := anchored_plain plain anchored
  obtain ⟨s0, d0, u0, es0⟩ := e0
  cases (show d0 = .run i0 from run0)
  have step0 : Engine.step P s0 (.run i0) = .next u0 es0 :=
    reached_edge inv.reached ⟨s0, .run i0, u0, es0⟩ (by rw [split]; simp)
  obtain ⟨_, ⟨w1, inv1⟩⟩ := inv_around inv split
  subst split
  refine ⟨h0, s0, u0, i0, es0, w0, w1, inv0, sel0, anchor, step0, inv1, ?_, ?_⟩
  · intro keys i r' f wm
    have all := waiting_along rest (h0 ++ [⟨s0, .run i0, u0, es0⟩]) wm ?_
    · simpa using all
    intro x mem c call parent
    obtain ⟨pre, post, cut⟩ := List.append_of_mem mem
    obtain ⟨⟨wx, prior⟩, _⟩ := inv_around inv (a := h0 ++ ⟨s0, .run i0, u0, es0⟩ :: pre) (x := x) (b := post)
      (by rw [cut]; simp)
    obtain ⟨ctx, here, row⟩ := call_site machine prior call parent
    obtain ⟨p, listed, lo, hi, _⟩ := stay pre x post cut ctx here (row_reached row)
    exact quietSpans_sound quiet listed lo hi row
  · intro J start step
    refine carried_along rest h0 ⟨s0, .run i0, u0, es0⟩ inv start ?_
    intro a x b cut wa wb ia ib j
    exact step ia ib (fun ctx here reached => stay a x b cut ctx here reached) j

/-- The `n / 8` bytes at `a` are those of `v`, least significant first. -/
def Word (s : KernelState) (a : Nat) {n : Nat} (v : BitVec n) : Prop :=
  ∀ k, k < n / 8 → Control.gateByte s (a + k) = some (storedByte v k)

theorem Word.of_bytes {s u : KernelState} {a n : Nat} {v : BitVec n} (word : Word s a v)
    (same : ∀ k, k < n / 8 → Control.gateByte u (a + k) = Control.gateByte s (a + k)) : Word u a v :=
  fun k hk => (same k hk).trans (word k hk)

/-- A word of the BSS as the memory operand PID 1's instruction reads. -/
theorem Word.load {h : List Edge} {s : KernelState} (m : Control.MachineControl h s)
    (sel : Control.selected s) {a : BitVec 64} {n : Nat} {v : BitVec n} (whole : n % 8 = 0)
    (word : Word s a.toNat v) (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + n / 8 ≤ 0x554728) :
    memLoad s.external a n = v :=
  storedByte_injective whole fun k hk =>
    Receive.gateByte_read_eq_storedByte m sel a k hk (by omega) (by omega) (word k hk)

/-- A word PID 1's instruction has stored in the BSS. -/
theorem Word.stored {h : List Edge} {u : KernelState} (m : Control.MachineControl h u)
    (sel : Control.selected u) {a : BitVec 64} {n : Nat} {v : BitVec n}
    (stored : memLoad u.external a n = v) (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + n / 8 ≤ 0x554728) :
    Word u a.toNat v :=
  fun k hk => Receive.weights_bss_word_byte m sel a v stored k hk (by omega) (by omega)

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
