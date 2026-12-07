import ProvableZdr.Llama2c.Main.Exit.Status
import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticCall

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Spec Composition Composition.CallLegs Llama2c.Main.Exit

/-- All four short reads leave one consumed tokenizer FILE. A failed fopen
    leaves an empty list, including its null FILE allocation arm. -/
def diagnosticFiles (d : Build.Failure) (p : Ptr) : List OpenFileSlot :=
  match d with
  | .short => [⟨p,.tokenizer⟩]
  | .openFile => []

/-- Apply the status-aware cleanup at the actual linked entry reached after
    printing the diagnostic. The physical FILE invariant supplies the table. -/
theorem diagnosticExit {l : Launch} {x : State image} {d : Build.Failure} {prior args m stack t file above owns}
    (en : Thread.enterFn image "exit" args (Build.pushed prior m d.guard) (Build.frames (d.label+1) d.guard stack) = some t)
    (status : word args 7 = 1)
    (inv : PipeStdioInv l owns (diagnosticFiles d file) x.machine)
    (stdinRead : ExitFile.consumed x.machine.external stdin) (stdoutWrite : ExitFile.drained x.machine.external stdout)
    (fileRead : d = .short → ExitFile.consumed x.machine.external file)
    (win : Calls.Window (Build.pushed prior m d.guard) (word args 4) 2208 above)
    (bottom : 0x419000 ≤ (word args 4).toNat-2208) (fs : word args 53 = 0x418078)
    (tls : Readable x.machine.external 0x418078 8 ∧ memLoad x.machine.external 0x418078 64 = 0x418078)
    (separate : d = .short → ∀ z∈[(0x417328,4),(Crt.Dtor.completed,1),exitStack ⟨args,Build.pushed prior m d.guard⟩],
      NumDisjoint z (file,Musl.Stdio.fileBytes))
    (reads : ExitReads x.machine.external) (tid : memLoad x.machine.external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val)
    (space : ∃ sp, x.machine.external.currentSpace? = some sp) (quiet : ReachableTimersQuiet x.machine l.tid)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (travel : TravelReady l x.machine) :
    ExitPath l x.machine (163 + armedCount x.machine.external) := by
  obtain ⟨task,hit,user⟩ := run.user
  have store : Build.pushed prior m d.guard = x.machine.external :=
    (enterFn_store (Thread.Outcome.ofOption_eq_next.mpr en)).symm.trans
      (((ag.tasks l.tid _ run.position).user hit user).2.2.2.2.2)
  have table : ExitFileTable (diagnosticFiles d file) x.machine.external := by
    apply ExitFileTable.ofStdio inv _ stdinRead stdoutWrite _ (store ▸ win.injective)
    · cases d with
      | short => exact .inr ⟨_,rfl⟩
      | openFile => exact .inl rfl
    · intro f member
      cases d with
      | short => exact List.mem_singleton.mp member ▸ fileRead rfl
      | openFile => exact nomatch member
  apply statusFromCall (caller := ⟨args,Build.pushed prior m d.guard⟩) 1 en status (.inr rfl)
    (store ▸ table) win bottom fs (store ▸ tls) _ (store ▸ reads) (store ▸ tid) (store ▸ space) quiet ag run travel
  intro f h z member
  cases d with
  | openFile => exact nomatch h
  | short => exact List.mem_singleton.mp h ▸ separate rfl z member

/-- A diagnostic can supply any caller's stop predicate. Every exhausted
    extension retains the site observations; every finite suffix is safe
    and has only the frozen terminal events. -/
theorem diagnosticFinish {l : Launch} {ds : List Decision} {s n} (path : ExitPath l s n)
    (at_ : Concrete.atPrefix l ds = s) (stop : KernelState → Prop) :
    ToCut l stop s n ∧
    (∀ tail, (Ladder.trace P l.initial (ds ++ tail)).ending = .exhausted → SiteFacts l (ds ++ tail)) ∧
    ∀ tail, let tr := Ladder.trace P s tail
      Llama2c.Safe l.initial tr.state l.tid l.ports ∧ (tr.events = [] ∨ Llama2c.ExitPrefixAmong l.initial l.tid tr.events) := by
  refine ⟨?_,(at_ ▸ path.sites).atPrefix,path.terminalPrefix⟩
  obtain ⟨seg,k,bound,live⟩ := path.game
  exact ⟨{seg with unfold := fun ok => (seg.unfold ok).imp_left False.elim, facts := fun h _ => seg.facts h id},
    k,bound,live⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
