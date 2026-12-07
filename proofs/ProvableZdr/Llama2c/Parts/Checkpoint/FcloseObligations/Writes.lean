import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Closures
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Shared
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Malloc
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Slot
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Free
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadClosure
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeNextPage
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety
import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry
import ProvableZdr.Llama2c.Main.StartupLegs.TaskKernel
import Lean.Elab.Command
import Lean.Elab.Tactic

/-! # File-page frame (`ClosureWrites`) and non-reply step preservation for `fopen` and `fclose`

Certifies `BuildTokenizerSampler.ClosureWrites` for both the 23-function `fopenClosure` and the
25-function `fcloseClosure` (reusing the 17 allocator/shared symbols from
`WriteForms.*` and the 5 stdio-write/lockfile symbols from `FreadClosure.freadWrites`,
and certifying the 17 remaining symbols directly), and provides `rankStep`
for every non-reply step inside a ranked call over either closure.
-/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Writes

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
open ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Closures
open Lean Elab Tactic Command

/-! ## 1. Indirect-call `OpKeeps` and `certify_file_blocks_cm` -/

theorem callMemKeeps {p am rs} :
    Llama2c.Main.BuildTokenizerSampler.OpKeeps (.exec p (ForAllInputs (DataCallMemPre p am))
      (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am))) rs) := by
  intro args m v k ev start files
  rw [exec_callMem_kernel_ptr] at ev
  split at ev
  · rename_i h
    cases ev
    exact files.store h.1.1
  · cases ev

local elab "check_file_write_cm" : tactic => do
  let goal ← getMainTarget
  let op := goal.getAppArgs.back!
  if op.isAppOf ``OpOn.exec then
    let args := op.getAppArgs
    let pre := args[args.size - 3]!
    if (pre.find? (·.isConstOf ``DataCallMemPre)).isSome then
      evalTactic (← `(tactic| exact callMemKeeps))
      return
  evalTactic (← `(tactic| check_file_write))

local macro "check_file_body_cm" body:ident : tactic => `(tactic|
  (unfold $body
   simp only [cutBlock, Llama2c.Main.BuildTokenizerSampler.BodyKeeps, and_true]
   repeat' apply And.intro
   all_goals first | exact True.intro | check_file_write_cm))

local elab "certify_file_blocks_cm " symbol:ident count:num " as " result:ident : command => do
  let name := symbol.getId
  let path := `ProvableZdr.Llama2c.Img.Fn ++ name
  let ir := mkIdent (path ++ `ir)
  let place := mkIdent (`ProvableZdr.Llama2c.Img ++ Name.mkSimple ("place_" ++ name.toString))
  let theoremName := fun (i : Nat) => mkIdent <| result.getId.appendAfter ("_b" ++ toString i)
  for i in [:count.getNat] do
    let b := mkIdent (path ++ Name.mkSimple ("b" ++ toString i))
    let h := theoremName i
    elabCommand (← `(private theorem $h (π : Placement) : Llama2c.Main.BuildTokenizerSampler.BodyKeeps ($b π) := by check_file_body_cm $b))
  let rec tree (fuel index stride : Nat) : CommandElabM Term := do
    if index ≥ count.getNat then return ← `(tableNil)
    match fuel with
    | 0 => throwError "inconsistent block count"
    | n + 1 =>
      let h := theoremName index
      let left ← tree n (index + stride) (2 * stride)
      let right ← tree n (index + 2 * stride) (2 * stride)
      `(tableNode _ _ _ ($h $place) $left $right)
  let proof ← tree (count.getNat + 1) 0 1
  elabCommand (← `(private theorem $result : ∀ b body, ($ir $place).blocks b = some body → Llama2c.Main.BuildTokenizerSampler.BodyKeeps body :=
    $proof))

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

-- 10 functions new to `fopenClosure`
certify_file_blocks __fdopen 32 as w_fdopen
certify_file_blocks __fmodeflags 10 as w_fmodeflags
certify_file_blocks __ofl_add 5 as w_ofl_add
certify_file_blocks __ofl_lock 2 as w_ofl_lock
certify_file_blocks __ofl_unlock 1 as w_ofl_unlock
certify_file_blocks __strchrnul 15 as w_strchrnul
certify_file_blocks fopen 19 as w_fopen
certify_file_blocks memset 14 as w_memset
certify_file_blocks strchr 2 as w_strchr
certify_file_blocks strlen 12 as w_strlen

-- 7 functions new to `fcloseClosure` (reusing `__ofl_lock` and `__ofl_unlock` above)
private theorem w_aio_close_b0 (π : Placement) : Llama2c.Main.BuildTokenizerSampler.BodyKeeps (Fn.__aio_close.b0 π) := by
  unfold Fn.__aio_close.b0 LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.b0
  simp only [Llama2c.Main.BuildTokenizerSampler.BodyKeeps, and_true]
  repeat' apply And.intro
  all_goals first | exact True.intro | check_file_write

private theorem w_aio_close : ∀ b body, (Fn.__aio_close.ir place___aio_close).blocks b = some body →
    Llama2c.Main.BuildTokenizerSampler.BodyKeeps body :=
  tableNode _ _ _ (w_aio_close_b0 place___aio_close) tableNil tableNil
certify_file_blocks __lseek 3 as w_lseek
certify_file_blocks __stdio_close 5 as w_stdio_close
certify_file_blocks __stdio_seek 1 as w_stdio_seek
certify_file_blocks __unlist_locked_file 1 as w_unlist_locked_file
certify_file_blocks_cm fclose 24 as w_fclose
certify_file_blocks_cm fflush 40 as w_fflush

/-! ## 2. `ClosureWrites` certificates -/

theorem fopenClosureWrites : ClosureWrites fopenClosure.certificate := by
  intro f e member lookup
  have hmem : f ∈ fopenClosureNames := (fopenCount_pos_iff f).mp member
  simp only [fopenClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact sharedWrites (by decide) lookup
  · registered_write lookup "__fdopen" Fn.__fdopen.fn place___fdopen w_fdopen
  · registered_write lookup "__fmodeflags" Fn.__fmodeflags.fn place___fmodeflags w_fmodeflags
  · registered_write lookup "__libc_malloc_impl" Fn.__libc_malloc_impl.fn place___libc_malloc_impl WriteForms.libcMalloc
  · exact sharedWrites (by decide) lookup
  · registered_write lookup "__malloc_alloc_meta" Fn.__malloc_alloc_meta.fn place___malloc_alloc_meta WriteForms.allocMeta
  · registered_write lookup "__mmap" Fn.__mmap.fn place___mmap WriteForms.mmap
  · registered_write lookup "__mprotect" Fn.__mprotect.fn place___mprotect WriteForms.mprotect
  · exact sharedWrites (by decide) lookup
  · registered_write lookup "__ofl_add" Fn.__ofl_add.fn place___ofl_add w_ofl_add
  · registered_write lookup "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock w_ofl_lock
  · registered_write lookup "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock w_ofl_unlock
  · registered_write lookup "__strchrnul" Fn.__strchrnul.fn place___strchrnul w_strchrnul
  · exact sharedWrites (by decide) lookup
  · exact sharedWrites (by decide) lookup
  · exact sharedWrites (by decide) lookup
  · registered_write lookup "alloc_slot" Fn.alloc_slot.fn place_alloc_slot WriteForms.allocSlot
  · registered_write lookup "fopen" Fn.fopen.fn place_fopen w_fopen
  · registered_write lookup "malloc" Fn.malloc.fn place_malloc WriteForms.malloc
  · registered_write lookup "memcpy" Fn.memcpy.fn place_memcpy WriteForms.memcpy
  · registered_write lookup "memset" Fn.memset.fn place_memset w_memset
  · registered_write lookup "strchr" Fn.strchr.fn place_strchr w_strchr
  · registered_write lookup "strlen" Fn.strlen.fn place_strlen w_strlen

theorem fcloseClosureWrites : ClosureWrites fcloseClosure.certificate := by
  intro f e member lookup
  have hmem : f ∈ fcloseClosureNames := (fcloseCount_pos_iff f).mp member
  simp only [fcloseClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · registered_write lookup "__aio_close" Fn.__aio_close.fn place___aio_close w_aio_close
  · exact sharedWrites (by decide) lookup
  · registered_write lookup "__libc_free" Fn.__libc_free.fn place___libc_free WriteForms.libcFree
  · exact sharedWrites (by decide) lookup
  · exact ProvableZdr.Llama2c.BuildTokenizer.Machine.freadWrites (f := "__lockfile") (by decide) lookup
  · registered_write lookup "__lseek" Fn.__lseek.fn place___lseek w_lseek
  · exact sharedWrites (by decide) lookup
  · registered_write lookup "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock w_ofl_lock
  · registered_write lookup "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock w_ofl_unlock
  · registered_write lookup "__stdio_close" Fn.__stdio_close.fn place___stdio_close w_stdio_close
  · registered_write lookup "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek w_stdio_seek
  · exact ProvableZdr.Llama2c.BuildTokenizer.Machine.freadWrites (f := "__stdio_write") (by decide) lookup
  · exact ProvableZdr.Llama2c.BuildTokenizer.Machine.freadWrites (f := "__stdout_write") (by decide) lookup
  · exact sharedWrites (by decide) lookup
  · registered_write lookup "__unlist_locked_file" Fn.__unlist_locked_file.fn place___unlist_locked_file w_unlist_locked_file
  · exact sharedWrites (by decide) lookup
  · exact ProvableZdr.Llama2c.BuildTokenizer.Machine.freadWrites (f := "__unlockfile") (by decide) lookup
  · exact sharedWrites (by decide) lookup
  · registered_write lookup "fclose" Fn.fclose.fn place_fclose w_fclose
  · registered_write lookup "fflush" Fn.fflush.fn place_fflush w_fflush
  · registered_write lookup "free" Fn.free.fn place_free WriteForms.free
  · registered_write lookup "get_meta" Fn.get_meta.fn place_get_meta WriteForms.getMeta
  · registered_write lookup "memcpy" Fn.memcpy.fn place_memcpy WriteForms.memcpy
  · registered_write lookup "nontrivial_free" Fn.nontrivial_free.fn place_nontrivial_free WriteForms.nontrivialFree
  · exact ProvableZdr.Llama2c.BuildTokenizer.Machine.freadWrites (f := "sn_write") (by decide) lookup

/-! ## 3. Non-reply step preservation (`rankStep`) -/

section RankStep
open ProvableZdr.Llama2c.Musl.Stdio.Interior

def Facts (l : Launch) (s : KernelState) : Prop :=
  Spec.Llama2c.Safe l.initial s l.tid l.ports ∧ PipeFrame l s ∧ KernelFacts l s

private theorem kernelFactsBacking {l : Launch} {x y : KernelState}
    (before : KernelFacts l x)
    (store : y.external = { x.external with backing := y.external.backing })
    (nextPage : x.external.backing.nextPage ≤ y.external.backing.nextPage) :
    KernelFacts l y := by
  generalize y.external.backing = b at store nextPage
  cases y; dsimp only at store nextPage; subst store
  obtain ⟨t, p, hs, hge, hsig⟩ := before.staged
  exact ⟨⟨⟨before.noKvm.files, before.noKvm.vms⟩, before.noHandler, before.space, before.process,
     fun p hp => Nat.lt_of_lt_of_le (before.allocatedFiles p hp) nextPage,
     fun a p off loc => Nat.lt_of_lt_of_le (before.allocatedMappings a p off loc) nextPage,
     before.filesApart⟩,
    before.armedBound, before.timers, before.taskProcess, before.dataLimit,
    before.nofileLimit, before.fsContext, before.fileSystem, before.idsMapped,
    before.socketAbsent,
    ⟨t, p, ⟨hs.found, hs.group, hs.alone, hs.robust, hs.outsideInit, hs.children,
      hs.modeled, hs.external, hs.notifying, hs.zombies⟩, hge, hsig⟩,
    before.low, before.quiet⟩

private theorem zombies {l : Launch} {s : KernelState} (kf : KernelFacts l s) :
    NoExternalZombie s.external := by
  obtain ⟨_, _, hs, _, _⟩ := kf.staged
  exact hs.zombies

theorem afterTrigger {l : Launch} {y z : State image} {f : OpenFileId} {a : List Syscalls.Answer}
    (ag : Agrees instrs.lifting y) (facts : Facts l y.machine)
    (go : (linuxUserVM image instrs.knows).step y (.trigger f a) = .next z []) :
    Facts l z.machine := by
  obtain ⟨safe, pipe, kf⟩ := facts
  rcases ag.trigger_every f a with rej | ⟨_, st, dl, tm, found, kind, armed, step, _⟩
  · rw [rej] at go; cases go
  rw [go] at step; cases step
  exact ⟨Llama2c.Main.BuildTokenizerSampler.safeAfterExpiry dl tm safe found kind,
    Llama2c.Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl tm pipe found kind,
    kernelAfterExpiry dl tm kf safe found kind armed⟩

theorem instructionStep {C : Closure} (writes : ClosureWrites C.certificate)
    {l : Launch} {outer : List (Frame KernelData)} {y z : State image} {t u : Thread KernelData}
    {d : Decision}
    (loc : C.certificate.Location l.tid outer y)
    (ag : Agrees instrs.lifting y) (run : Running y l.tid t) (alone : OnlyTask y.machine l.tid)
    (inst : t.step image = .next u) (facts : Facts l y.machine)
    (go : (linuxUserVM image instrs.knows).step y d = .next z []) :
    Facts l z.machine := by
  obtain ⟨safe, pipe, kf⟩ := facts
  rcases ag.lone_running instrs run alone inst d with rej | ⟨rfl, sched⟩ |
    ⟨i, y', rfl, go', hr, ha, _, _⟩ | ⟨f, a, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨_, rfl, never⟩
  · rw [rej] at go; cases go
  · rw [sched] at go; cases go; exact ⟨safe, pipe, kf⟩
  · rw [go'] at go; cases go
    have store := thread_step_store inst
    have pages := Llama2c.Main.BuildTokenizerSampler.threadNextPage inst
    rw [(running_relation ag run).store, (running_relation ha hr).store] at store pages
    have kept := writes.run loc ag run ha hr inst kf.filesApart
    exact ⟨Llama2c.Main.BuildTokenizerSampler.safeBacking safe store kept.2.2,
      Llama2c.Main.BuildTokenizerSampler.pipeFrameBacking pipe store,
      kernelFactsBacking kf store (Nat.le_of_eq pages.symm)⟩
  · exact afterTrigger ag ⟨safe, pipe, kf⟩ go
  · rw [vm_reject (engine_reap_noExternalZombie pid (zombies kf))] at go; cases go
  · rw [vm_reject (engine_network_absent id ev (kf.socketAbsent id))] at go; cases go
  · exact (never _ _ go).elim

theorem syscallStep {l : Launch} {y z : State image} {t : Thread KernelData} {d : Decision}
    {args : Values Value Reg.count} {mem : KernelData} {f : Sym} {F : Func KernelData}
    {site cont : Nat} {s : List (Frame KernelData)}
    (ag : Agrees instrs.lifting y) (run : Running y l.tid t) (alone : OnlyTask y.machine l.tid)
    (inst : t.step image = .kernel args mem (.block f site cont s))
    (sys : SysCall image f F site cont) (facts : Facts l y.machine)
    (go : (linuxUserVM image instrs.knows).step y d = .next z []) :
    Facts l z.machine := by
  obtain ⟨safe, pipe, kf⟩ := facts
  rcases ag.lone_call instrs run alone inst sys d with rej | ⟨rfl, sched⟩ |
    ⟨i, y', rfl, go', _, _, phase, regs, pending, _⟩ | ⟨f, a, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨_, rfl, never⟩
  · rw [rej] at go; cases go
  · rw [sched] at go; cases go; exact ⟨safe, pipe, kf⟩
  · rw [go'] at go; cases go
    have cur : y.machine.external.current = some l.tid := run.current
    have src := Calls.AllocatorReplies.PhysicalFacts.entry safe pipe kf.toKernelStore cur
    obtain ⟨task, e, found, ph, _⟩ := pending.entry
    have after_ := src.phase cur phase ⟨task, found, .inr ⟨e, ph⟩⟩
    exact ⟨after_.safe, after_.pipe, KernelFacts.phase kf cur phase⟩
  · exact afterTrigger ag ⟨safe, pipe, kf⟩ go
  · rw [vm_reject (engine_reap_noExternalZombie pid (zombies kf))] at go; cases go
  · rw [vm_reject (engine_network_absent id ev (kf.socketAbsent id))] at go; cases go
  · exact (never _ _ go).elim

theorem rankStep {C : Closure} (writes : ClosureWrites C.certificate)
    {l : Launch} {ds : List Decision} {x : State image} {outer : List (Frame KernelData)}
    {S : CallsSpec false} {c : S.Ctx} {p : List Decision} {y z : State image} {d : Decision}
    {k : Nat} {acc : List (KernelState × Decision)}
    (walk : Walked C l ds x outer)
    (inside : AllocatorInterior l instrs ds x outer (ds ++ p) y)
    (rank : ScopedRank l S c outer k acc y)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (facts : Facts l y.machine)
    (retOk : ∀ {t out}, Running y l.tid t → ReturnThread image outer out t →
      ∃ v, Thread.ret image outer out = .next v)
    (notReply : ∀ a, d ≠ .reply a)
    (go : (linuxUserVM image instrs.knows).step y d = .next z []) :
    Facts l z.machine := by
  have loc : C.certificate.Location l.tid outer y := by
    obtain ⟨_, i, tid, outerEq, _, states⟩ := walk
    have h := WalkedState.location C (states inside).1
    rw [tid, outerEq] at h
    exact h
  cases rank with
  | running ag run alone suffix =>
    cases suffix with
    | stop endAt =>
      rcases endAt.returnOrStop with ⟨o, _, ret, _⟩ | ⟨_, rs, exit, _⟩
      · obtain ⟨v, pop⟩ := retOk run ret
        exact instructionStep writes loc ag run alone (ret.step.trans pop) facts go
      · exact (noExit _ rs exit).elim
    | step inst _ => exact instructionStep writes loc ag run alone inst facts go
    | call _ _ inst sys _ _ _ => exact syscallStep ag run alone inst sys facts go
  | pending _ call _ _ =>
    obtain ⟨safe, pipe, kf⟩ := facts
    rcases call.pending.any call.agrees d with rej | ⟨rfl, sched⟩ | ⟨a, rfl⟩ |
      ⟨f, a, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨_, rfl, never⟩
    · rw [rej] at go; cases go
    · rw [sched] at go; cases go; exact ⟨safe, pipe, kf⟩
    · exact (notReply a rfl).elim
    · exact afterTrigger call.agrees ⟨safe, pipe, kf⟩ go
    · rw [vm_reject (engine_reap_noExternalZombie pid (zombies kf))] at go; cases go
    · rw [vm_reject (engine_network_absent id ev (kf.socketAbsent id))] at go; cases go
    · exact (never _ _ go).elim

end RankStep

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Writes
