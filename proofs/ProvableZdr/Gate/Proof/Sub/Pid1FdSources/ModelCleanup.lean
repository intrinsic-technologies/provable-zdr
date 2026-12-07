import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
import ProvableZdr.Gate.Proof.Files.RefResumeStep
import ProvableZdr.Gate.Proof.Files.DefaultRun
import ProvableZdr.Gate.Proof.Files.Schedule
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame

/-! # The descriptor ledger and the model inode at the cleanup callers -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 700000

private def cleanupCall : Row where
  anchors := [Span.at 0x4008c9, Span.at 0x400900]
  live := [⟨0x4003d0,0x4003e6,[]⟩]

private theorem rowClosed : cleanupCall.closed = true := by kept_closed cleanupCall
private abbrev spans := cleanupCall.live ++ cleanupCall.anchors

private theorem openOnly : ∀ p ∈ spans, ∀ r ∈ Coverage.syscallRows, p.has r.1 = true → r.2 = 2 := by
  decide +kernel

private theorem sysReached : ∀ r ∈ Coverage.syscallRows, ReleasePC.reached r.1 = true := by decide +kernel

private theorem no_reply {s u : KernelState} {answers es} {ctx}
    (cur : s.external.current = some pid1) (missing : s.external.pendingSyscall? pid1 = none)
    (here : Here s ctx) (step : Engine.step P s (.reply answers) = .next u es) : False := by
  rcases here with visible | ⟨t,e,found,carries,rfl⟩
  · obtain ⟨t,found,user | parked⟩ := scrub_phase visible <;>
      simp [Engine.step, *] at step
  · rcases carries with pending | ⟨wait,blocked⟩ | ⟨code,interrupted⟩ <;>
      simp [Engine.step, *] at step

private theorem cursor_step {h s w d u es ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (files : OnlyModelFile ⟨s,d,u,es⟩) (step : Engine.step P s d = .next u es)
    (before : StaysOn spans h s) (after : StaysOn spans (h ++ [⟨s,d,u,es⟩]) u) (here : Here u ctx) :
    u.external.fileSystem.nextFile = s.external.fileSystem.nextFile := by
  rcases files.2.2.1 with same | ⟨_,_,pid⟩
  · exact same
  · cases d with
    | run i => exact congrArg FileSystem.nextFile (Files.run_default_frame FrameProofs.generatedPlatformFrame
        src.machine.pid1.pid1Process src.machine.defaultActions step).filesystem
    | schedule tid => exact congrArg FileSystem.nextFile (Files.schedule_default_frame
        (.of_process src.machine.pid1.pid1Process src.machine.defaultActions) step).filesystem
    | resume tid answers => exact ((Files.Ref.Retry.resume src.machine step).step ⟨src.extra.modelCursor.refs,src.machine.sockets⟩).1
    | reply answers =>
      change s.external.current = some pid1 at pid
      obtain ⟨old,hereOld⟩ := here_back inv src.machine step here
      cases pending : s.external.pendingSyscall? pid1 with
      | none => exact (no_reply pid pending hereOld step).elim
      | some call =>
        have phase := Cleanup.phase_of_pending call
        have found : s.external.task? pid1 = some call.task := Option.get_mem call.present
        have row := (complete_row src.machine found (.inl phase) 0).1
        have shown := here_pending call
        have reached := sysReached ((Pid1Prov.savedIssueContext call.entry).RIP.toNat,(Engine.syscallNumber call.entry.context).toNat) row
        obtain ⟨p,mem,pos⟩ := before (Pid1Prov.savedIssueContext call.entry) shown reached
        have nr := openOnly p mem ((Pid1Prov.savedIssueContext call.entry).RIP.toNat,(Engine.syscallNumber call.entry.context).toNat) row (has_of_on pos)
        change (Engine.syscallNumber call.entry.context).toNat = 2 at nr
        have fd : fdReply ⟨s,.reply answers,u,es⟩ =
            some (2,Engine.syscallArguments call.entry.context) := by simp [fdReply,pid,pending,nr]
        exact (fdReply_off (by decide +kernel : fdSafe spans = true) inv src.machine step fd before after here).elim
    | _ => cases pid

private theorem cursor_stays (g : List Edge) (s0 : KernelState) : ∀ n {h s w},
    h.length ≤ n → Invariant installed h s w → SourceFacts h s →
    ∀ rest, h = g ++ rest →
    ((rest = [] ∧ s = s0) ∨ ∃ x post, rest = x :: post ∧ x.before = s0) →
    (∀ pre x post, rest = pre ++ x :: post → StaysOn spans (g ++ pre) x.before) →
    StaysOn spans h s → (∃ ctx, Here s ctx) →
    s.external.fileSystem.nextFile = s0.external.fileSystem.nextFile := by
  intro n
  induction n with
  | zero =>
    intro h s w len _ _ rest split start _ _ _
    have : h = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    obtain ⟨_, rfl⟩ := List.append_eq_nil_iff.mp split.symm
    rcases start with ⟨_, rfl⟩ | ⟨x, post, bad, _⟩
    · rfl
    · cases bad
  | succ n ih =>
    intro h s w len inv src rest split start stays last here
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
      have before : StaysOn spans (g ++ pre) sb := stays pre _ [] rfl
      obtain ⟨c0, here0⟩ := here
      have hereSrc := here_back prior srcB.machine step here0
      have staysPre : ∀ pre' x' post', pre = pre' ++ x' :: post' →
          StaysOn spans (g ++ pre') x'.before :=
        fun pre' x' post' sp => stays pre' x' (post' ++ [⟨sb, d, s, es⟩]) (by rw [sp]; simp)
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
      have old := ih short prior srcB pre rfl startPre staysPre before hereSrc
      exact (cursor_step prior srcB (inv.edges _ (by simp)).files step before last here0).trans old

/-- The slot fact needed at the two actual CALLs in the cleanup routine.
It applies on a present inode, including on the retry path after a sleep. -/
def CleanupCallerSlots : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    (s.RIP.toNat = 0x4008c9 ∨ s.RIP.toNat = 0x400900) →
    (s.external.fileSystem.metadata.get? 7).isSome = true →
    ModelSlots (pid1FdLedger h)

/-- The wrapper has no intervening PID-1 replies. An inode present at its
saved syscall was present at the caller, and the descriptor ledger is unchanged. -/
theorem truncateWhenPresent_of_callers (callers : CleanupCallerSlots) : TruncateWhenPresent := by
  intro h s w inv src call pc present
  have live : ∃ p ∈ cleanupCall.live, onSpan h (Pid1Prov.savedIssueContext call.entry) p :=
    ⟨⟨0x4003d0,0x4003e6,[]⟩,List.mem_singleton_self _,by change 0x4003d0 ≤ (Pid1Prov.savedIssueContext call.entry).RIP.toNat; omega,
      Nat.le_of_eq pc,List.nil_prefix⟩
  have here := here_pending call
  obtain ⟨g,e,v,rest,i,cut,old,ran,selected,anch,_,_,stays,_⟩ := Row.holds_of_regs cleanupCall rowClosed
    (by simp [cleanupCall]) rfl (by simp [cleanupCall]) inv (parts_of_src src)
    (fun sp => parts_of_src (src_at src sp)) _ here live
  have after : StaysOn spans h s := by
    intro c hc _
    obtain rfl := Here.unique hc here
    obtain ⟨p,mem,pos⟩ := live
    exact ⟨p,List.mem_append_left _ mem,pos⟩
  have restOn : ∀ pre x post, rest = pre ++ x :: post → StaysOn spans ((g ++ [e]) ++ pre) x.before :=
    fun pre x post sp c hc hr => by simpa using stays pre x post sp c hc hr
  have history : h = (g ++ [e]) ++ rest := by simpa using cut
  have ledger := ledger_stays (by decide +kernel : fdSafe spans = true) (g ++ [e]) h.length
    (Nat.le_refl _) inv (fun sp => (src.past sp).1.1) rest history restOn after ⟨_,here⟩
  rw [pid1FdLedger_snoc_other (by simp [fdReply,ran])] at ledger
  obtain ⟨step,start⟩ := anchor_edge (e0 := e) (cut ▸ inv.reached)
  have cursor := cursor_stays (g ++ [e]) e.after h.length (Nat.le_refl _) inv src rest history start restOn after ⟨_,here⟩
  have held := src_at src cut
  rw [ran] at step
  have same := (Files.run_default_frame FrameProofs.generatedPlatformFrame held.machine.pid1.pid1Process
    held.machine.defaultActions step).filesystem
  rw [same] at cursor
  have atCaller : (e.before.external.fileSystem.metadata.get? 7).isSome = true := by
    cases inode : e.before.external.fileSystem.metadata.get? 7 with
    | some _ => rfl
    | none =>
      have small := src.extra.modelCursor.refs.tree.metaKeys 7 (Std.TreeMap.mem_keys.mpr
        (Std.TreeMap.mem_iff_isSome_getElem?.mpr present))
      rw [cursor,held.extra.modelCursor.absent inode] at small
      exact (Nat.lt_irrefl _ small).elim
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,impossible,_⟩
  · have caller : e.before.RIP.toNat = 0x4008c9 ∨ e.before.RIP.toNat = 0x400900 := by
      simp only [cleanupCall,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact .inl (Nat.le_antisymm hi lo)
      · exact .inr (Nat.le_antisymm hi lo)
    rw [ledger]
    exact callers old held selected caller atCaller
  · cases impossible

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
