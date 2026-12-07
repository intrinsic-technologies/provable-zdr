import ProvableZdr.Gate.Proof.Machine.PrefixResume
import ProvableZdr.Gate.Proof.CrossTask

/-! # PID 1's space layout across an accepted retry body

`AvoidRel.resume` (`Machine/PrefixResume.lean`) walks the retry body with `KCur.Ends`, which also
carries `Space0Layout` (PID 1's space `⟨0⟩` keeps its regions and the presence of every page
entry), but its successful-body results drop it. This file re-derives the successful case with the
layout kept: COPIES of `finish_ok`, `resume_rest_ok`, `resumeStep_ok` and `withDriverRelease_ok`
(private there), each also returning `Space0Layout`. The other private helpers of that file are
used in place through `privconst%`. -/

namespace ProvableZdr.Gate.Proof.Cut.LowWalk
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls CallSetup
open KCur PrefixTransfers PrefixResume

set_option quotPrecheck false in
local notation "StartedAvoid" =>
  privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume ProvableZdr.Gate.Proof.PrefixResume.started_avoid
set_option quotPrecheck false in
local notation "RunElseOk" =>
  privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume ProvableZdr.Gate.Proof.PrefixResume.run_else_ok
set_option quotPrecheck false in
local notation "RunThenOk" =>
  privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume ProvableZdr.Gate.Proof.PrefixResume.run_then_ok
set_option quotPrecheck false in
local notation "AnsweredOk" =>
  privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume ProvableZdr.Gate.Proof.PrefixResume.answeredInterrupt_ok
set_option quotPrecheck false in
local notation "WaitOps" =>
  privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume ProvableZdr.Gate.Proof.PrefixResume.operations
set_option quotPrecheck false in
local notation "ReleaseSide" =>
  privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume
    ProvableZdr.Gate.Proof.PrefixResume.releaseOpenFilesChecked_side

/-- Releasing open descriptions with no KVM device and only vsock sockets keeps every address
space (lean-x86: each step of the checked fold is the pure `releaseOpenFile`, which
keeps the spaces, `KernelData.releaseOpenFile_kept`). -/
theorem release_spaces {k u : KernelData} {files : List OpenFileId} {es : List Event}
    (noKvm : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFilesChecked files = .ok (u, es)) : u.spaces = k.spaces := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  exact (KernelData.releaseFold_rec (fun m => VM.NoKvm m ∧ m.spaces = k.spaces) ⟨noKvm, rfl⟩
    (fun m file _ hm _ hu => by
      subst hu
      have kept := KernelData.releaseOpenFile_kept hm.1 file
      exact ⟨kept.noKvm, kept.spaces.trans hm.2⟩) fold).2

/-- Copy of `PrefixResume.finish_ok` (private there), also keeping `Space0Layout`: the end of
`resumeStep` (lean-x86), the checked releases of the wait's descriptions, folded,
then installed with their outputs (`setReleased`). -/
private theorem finish_ok {P : Nat → Prop} {k : KernelData} {wait : Wait} {selected : Option Tid}
    {ctx last : Context} {v : BitVec 64} (pk : PrefixData k)
    (hav : AvoidRel P k ctx.kernel) (hlay : Space0Layout k ctx.kernel) (hside : SideKept k ctx.kernel)
    (ran : (do
      match (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
          (fun (current : KernelData) file => current.releaseOpenFileChecked file)
          ({ctx.kernel with current := selected} : KernelData) with
      | .ok released => setReleased released
      | .error reason => throw (Stop.gap reason)
      pure (0 : BitVec 64)).run ctx = .ok (v, last)) :
    AvoidRel P k last.kernel ∧ Space0Layout k last.kernel ∧ SideKept k last.kernel := by
  cases fold : (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
      (fun (current : KernelData) file => current.releaseOpenFileChecked file)
      ({ctx.kernel with current := selected} : KernelData) with
  | error reason =>
    rw [fold] at ran
    dsimp only at ran
    first
      | (obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad)
      | cases ran
  | ok u =>
    rw [fold] at ran
    dsimp only at ran
    obtain ⟨_, _, emit, done_⟩ := run_bind_ok ran
    cases done_
    rw [setReleased_run] at emit
    cases emit
    have released : ({ ctx.kernel with current := selected } : KernelData).releaseOpenFilesChecked
        (wait.releaseOrder ({ ctx.kernel with current := selected } : KernelData).openFileHeld) =
        .ok (u, KernelData.releaseOutputs ({ ctx.kernel with current := selected } : KernelData) u) := by
      unfold KernelData.releaseOpenFilesChecked
      rw [fold]
      try rfl
    have hav1 : AvoidRel P k { ctx.kernel with current := selected } :=
      hav.trans (AvoidRel.current P ctx.kernel selected)
    have hside1 : SideKept k { ctx.kernel with current := selected } :=
      hside.trans SideKept.of_same
    have pk1 := hav1.prefixData pk
    have spaces := release_spaces pk1.noKvm pk1.sockets released
    have hlay1 : Space0Layout ctx.kernel u := Space0Layout.of_sameSpace0 (by
      change u.spaces.get? ⟨0⟩ = ctx.kernel.spaces.get? ⟨0⟩
      rw [spaces])
    exact ⟨hav1.trans (AvoidRel.releaseOpenFilesChecked released), hlay.trans hlay1,
      hside1.trans (ReleaseSide pk1 released)⟩

/- Copy of `PrefixResume`'s `resume_rest_ok`, threading `Space0Layout`. -/
set_option hygiene false in
local macro "resume_rest_ok" : tactic => `(tactic|
  (obtain ⟨⟨body, interrupts⟩, c1, pureRan, tail⟩ := run_bind_ok tail
   cases pureRan
   dsimp only at tail
   have ⟨_, tail⟩ := RunElseOk tail
   obtain ⟨_, c2, setRan, tail⟩ := run_bind_ok tail
   have hc2 : c2.kernel = Resume.started ctx.kernel tid task entry := by cases setRan; rfl
   obtain ⟨outcome, c3, bodyRan, tail⟩ := run_bind_ok tail
   obtain ⟨hav0, hlay0, hside0⟩ := StartedAvoid P (entry := entry) found
   have pkStart : PrefixData (Resume.started ctx.kernel tid task entry) := hav0.prefixData pk
   obtain ⟨havBody, hlayBody, hsideBody, noRestore⟩ :=
     ends.ok (ctx := c2) pkStart (by rw [hc2]; rfl) (hc2 ▸ .refl P _) (hc2 ▸ .refl _) (hc2 ▸ .refl _) bodyRan
   obtain ⟨handled, _⟩ := wends (hc2 ▸ .refl _) bodyRan
   have hav3 : AvoidRel P ctx.kernel c3.kernel := hav0.trans havBody
   have hside3 : SideKept ctx.kernel c3.kernel := hside0.trans hsideBody
   have hlay3 : Space0Layout ctx.kernel c3.kernel := hlay0.trans hlayBody
   cases outcome with
   | returns value =>
     dsimp only at tail
     have ⟨hnoIntr, tail⟩ := RunElseOk tail
     obtain ⟨_, c6, modRan, tail⟩ := run_bind_ok tail
     obtain ⟨tid', task', current', found', kernel'⟩ := run_modifyCurrentTask modRan
     have selectedNow : c3.kernel.current = some tid := by
       rw [LinuxLemmas.ResumeCurrent.returns_current gate chosen bodyRan, hc2]; rfl
     obtain rfl : tid = tid' := Option.some.inj (selectedNow.symm.trans current')
     have tail := Transfers.run_get_bind tail
     let ph : Task.Phase := match Errno.restartCode? value with
       | some code => .interrupted entry code
       | none => .parked (entry.complete value)
     have hgood : tid = pid1 → GoodPhase ph := by
       intro h1
       rcases hq with hne | hq'
       · exact (hne h1).elim
       · cases hrc : Errno.restartCode? value with
         | none => simp only [ph, hrc]; trivial
         | some code =>
           exfalso; apply hnoIntr
           first
             | (simp only [hrc, hq', Bool.not_false, Bool.and_true]; done)
             | simp [hrc, hq']
     have havMod : AvoidRel P c3.kernel c6.kernel := by
       rw [kernel']
       refine AvoidRel.setTask P c3.kernel tid _ found' rfl (fun h => h) (fun h => h) (fun _ h => h)
         ?_ ?_ ?_ (fun h1 s => ⟨s.rseq, s.notify, hgood h1⟩)
       · intro _; cases Errno.restartCode? value <;> nofun
       · intro _ _ _; cases Errno.restartCode? value <;> nofun
       · intro _ _ _ h; generalize Errno.restartCode? value = rc at h; cases rc <;> cases h
     have hsideMod : SideKept c3.kernel c6.kernel := by
       rw [kernel']; exact SideKept.setTask _ found' rfl
     have hlayMod : Space0Layout c3.kernel c6.kernel := by
       rw [kernel']; exact Space0Layout.of_sameSpace0 rfl
     exact finish_ok pk (hav3.trans havMod) (hlay3.trans hlayMod) (hside3.trans hsideMod) tail
   | blocked =>
     dsimp only at tail
     obtain ⟨cur, c5, curRan, tail⟩ := run_bind_ok tail
     rw [(run_getCurrentTask curRan).1] at tail
     cases curPhase : cur.phase with
     | blocked again held =>
       rw [curPhase] at tail; dsimp only at tail
       have ⟨_, tail⟩ := RunElseOk tail
       have tail := Transfers.run_get_bind tail
       exact finish_ok pk hav3 hlay3 hside3 tail
     | user | parked _ | syscall _ | interrupted _ _ | trapped _ | starting _ _ | exiting _ | exec =>
       rw [curPhase] at tail
       first | cases tail | (obtain ⟨_, _, bad, _⟩ := run_bind_ok tail; cases bad)
   | exits =>
     dsimp only at tail
     have ⟨_, tail⟩ := RunThenOk tail
     have tail := Transfers.run_get_bind tail
     have ⟨_, tail⟩ := RunElseOk tail
     have tail := Transfers.run_get_bind tail
     exact finish_ok pk hav3 hlay3 hside3 tail
   | restores context fp => exact (noRestore.1 context fp rfl).elim
   | executes work =>
     dsimp only at tail
     first | cases tail | (obtain ⟨_, _, bad, _⟩ := run_bind_ok tail; cases bad)))


/-- Copy of `PrefixResume.resumeStep_ok` (private there), also keeping `Space0Layout`. -/
private theorem resumeStep_ok {P : Nat → Prop} {tid : Tid} {ctx last : Context} {v : BitVec 64}
    (pk : PrefixData ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (quiet : ∀ task, tid = pid1 → ctx.kernel.task? pid1 = some task → task.signalPending = false)
    (disj : ∀ task entry wait, ctx.kernel.task? tid = some task →
      task.phase = .blocked entry wait → WaitWriteDisjoint P tid wait)
    (ran : (resumeStep tid).run ctx = .ok (v, last)) :
    AvoidRel P ctx.kernel last.kernel ∧ Space0Layout ctx.kernel last.kernel ∧
      SideKept ctx.kernel last.kernel := by
  unfold resumeStep at ran
  have tail := Transfers.run_get_bind ran; clear ran; dsimp only at tail
  cases found : ctx.kernel.task? tid with
  | none => rw [found] at tail; cases tail
  | some task =>
    rw [found] at tail; dsimp only at tail
    cases phase : task.phase with
    | blocked entry wait =>
      rw [phase] at tail; dsimp only at tail
      by_cases selected : (ctx.kernel.current == some tid) = true
      · simp only [selected, ite_true] at tail; cases tail
      simp only [selected] at tail
      have gate : GateWait wait := pk.waits tid task entry wait found phase
      have hdisj : WaitWriteDisjoint P tid wait := disj task entry wait found phase
      have hq : tid ≠ pid1 ∨ task.signalPending = false := by
        by_cases h1 : tid = pid1
        · exact .inr (quiet task h1 (h1 ▸ found))
        · exact .inl h1
      have hready1 : Files.DeliveryReady (Resume.started ctx.kernel tid task entry) :=
        (StartedAvoid P (entry := entry) found).2.2.ready ready
      obtain ⟨interruptOk, resumeKind⟩ := WaitOps (P := P) hready1 tid task entry gate hdisj
      rcases resumeKind with ⟨b, eqR, «ends», wends⟩ | ⟨st, eqR, «ends», wends⟩
      · rw [eqR] at tail; dsimp only at tail
        have chosen : LinuxLemmas.ResumeCurrent.Chosen tid task entry wait b := .inr (.inr eqR)
        resume_rest_ok
      · rw [eqR] at tail; dsimp only at tail
        obtain ⟨r, c0, ans, tail⟩ := run_bind_ok tail
        have hopt := AnsweredOk (opt := (waitOperations tid task entry wait).interrupt) ans
        cases r with
        | none =>
          dsimp only at tail
          have chosen : LinuxLemmas.ResumeCurrent.Chosen tid task entry wait st := .inr (.inl eqR)
          resume_rest_ok
        | some bodyI =>
          dsimp only at tail
          obtain ⟨«ends», wends⟩ := interruptOk bodyI (hopt bodyI rfl)
          have chosen : LinuxLemmas.ResumeCurrent.Chosen tid task entry wait bodyI := .inl (hopt bodyI rfl)
          resume_rest_ok
    | user | parked _ | syscall _ | interrupted _ _ | trapped _ | starting _ _ | exiting _ | exec =>
      rw [phase] at tail; cases tail


/-- Copy of `PrefixResume.withDriverRelease_ok` (private there), also keeping `Space0Layout`:
an accepted retry body with its driver sweep keeps PID 1's space layout. -/
theorem withDriverRelease_ok {P : Nat → Prop} {tid : Tid} {ctx last : Context}
    {v : BitVec 64} (pk : PrefixData ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (quiet : ∀ task, tid = pid1 → ctx.kernel.task? pid1 = some task → task.signalPending = false)
    (disj : ∀ task entry wait, ctx.kernel.task? tid = some task →
      task.phase = .blocked entry wait → WaitWriteDisjoint P tid wait)
    (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run ctx = .ok (v, last)) :
    AvoidRel P ctx.kernel last.kernel ∧ Space0Layout ctx.kernel last.kernel ∧
      SideKept ctx.kernel last.kernel := by
  unfold withDriverReleaseOnCompletion at ran
  have tail := Transfers.run_get_bind ran; clear ran; dsimp only at tail
  split at tail
  · rename_i task _
    obtain ⟨val, mid, stepRan, tail⟩ := run_bind_ok tail
    obtain ⟨hav, hlay, hside⟩ := resumeStep_ok pk ready quiet disj stepRan
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, c, sweep, fin⟩ := run_bind_ok tail
      have hsame : c = mid := by
        have href : mid.kernel.allKvmReferenced = true := (hav.prefixData pk).noKvm.allKvmReferenced
        have hrun := VM.releaseUnheld_run_of_allKvmReferenced task.space mid href
        change Kvm.releaseUnheld task.space mid = .ok ((), c) at sweep
        rw [hrun] at sweep
        exact (Prod.mk.inj (Except.ok.inj sweep)).2.symm
      cases fin
      rw [hsame]; exact ⟨hav, hlay, hside⟩
    · cases tail; exact ⟨hav, hlay, hside⟩
  · cases tail


end ProvableZdr.Gate.Proof.Cut.LowWalk
