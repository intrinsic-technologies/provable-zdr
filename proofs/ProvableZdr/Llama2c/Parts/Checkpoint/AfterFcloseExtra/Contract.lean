import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Calls.HeapApart
import ProvableZdr.Llama2c.Musl.Stdio.FcloseRetained
import ProvableZdr.Llama2c.Parts.Tokenizer.FilePageBudget.FileBudget
import ProvableZdr.Llama2c.Parts.Tokenizer.FileNtfFrame.Run

/-! `fclose` replayed with the nested `free(FILE)` under the FILE free contract
`Free.fileFreePagesSpec` (no mapped-owner premise), exposing `FileFreeBytes` and
`RetiredPages` at the same physical return. -/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.AfterFcloseExtra

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
open ProvableZdr.Llama2c.Basic ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth ProvableZdr.Mallocng.ScratchDepth.Interior

/-- `fclose` contract exposing the nested `free`'s FILE-pages postcondition. -/
def fcloseFileSpec (tid : Tid) : CallsSpec false where
  Ctx := Fclose.Context
  pre a v m := (Fclose.Timer.spec tid).pre a v m
  post a o rs :=
    ∃ mid records heapCalls w inner result,
      rs = records ++ heapCalls ∧
      Fclose.Timer.Closed a tid mid records ∧
      Fclose.HookArgs .file a.caller (a.beforeFree mid) w inner ∧
      (Free.fileFreePagesSpec (FileHeap.rule tid)).post (a.heap inner) result heapCalls ∧
      TimersExpired result.store o.store

private theorem closeCallback {a o rs tid} (h : Close.TimerReady a)
    (post : Close.timerSpec.post a o rs) (t : CallsTaskEntry a.caller.mem tid) :
    a.caller.Returns o ∧ word o.values 0 = 0 ∧ o.values[22] = a.caller.args[22] ∧
    CallsTaskEntry o.store tid ∧ ∃ e, rs = [e] ∧ CallRecord.Completed tid 3 (a.fd.signExtend 64) 0 e := by
  obtain ⟨start, nominal, before, nominalPost, after_, eq⟩ := post
  obtain ⟨abi, zero, site, ans, id, args, k, m, log, cur, phase, _, _, _, result, back, _, _, _, _, _, store, record, df⟩ := nominalPost
  have initial := Fclose.taskStore t (Close.spillFrame a.caller)
  have startTask := initial.of_tasks before.memory.2.2.1 before.memory.2.2.2
  have same := Option.some.inj (cur.symm.trans (phase.current.trans startTask.current)); subst id
  obtain ⟨_, saved⟩ := (Close.spillFrame a.caller).eq
  have nk := phase.noKvm (expiredNoKvm before (by rw [saved]; exact ⟨h.kvm.files, h.kvm.vms⟩))
  obtain ⟨current, tasks, _, _⟩ := result.kept nk
  have dst : CallsTaskEntry m tid := ⟨back.current.trans (current.trans cur),
    ((startTask.alone.phaseChanged phase).of_tasks tasks).phaseChanged back⟩
  have nominalTask : CallsTaskEntry nominal.store tid := by
    rw [store]; exact Fclose.taskStore dst (KeptBytes.store _ _ _)
  refine ⟨?_, ?_, ?_, nominalTask.of_tasks after_.memory.2.2.1 after_.memory.2.2.2, _, log, record⟩
  all_goals rw [eq]; assumption

theorem fcloseFileContract (tid : Tid) :
    SatisfiesCalls image "fclose" (fcloseFileSpec tid) := by
  obtain ⟨cost, free⟩ := Mallocng.free_file_pages_of_libc (FileHeap.rule tid)
    (Free.filePageBudget_of_frame _ Ntf.FileFrame.frame) 0
  intro _
  refine ⟨cost + 135, fun a v m _ pre s => ?_⟩
  obtain ⟨⟨rfl, rfl⟩, current, h⟩ := pre
  obtain ⟨t, f, cb, u, ent, enter, path, flush, close, bp, dfCb⟩ := Fclose.startDF h.start s
  have ready := h.close f cb flush close
  have activation : Close.timerSpec.pre (a.cb cb) cb.args cb.mem := ⟨⟨rfl, rfl⟩, ready⟩
  obtain ⟨g, callee, run⟩ := Close.timerBudget 0 (a.cb cb) cb.args cb.mem (Nat.le_refl _) activation
    (Fclose.frame 3 Fclose.closePC :: s)
  have same := Option.some.inj (enter.symm.trans callee); subst g
  refine ⟨t, ent, ?_⟩
  intro K L id cur alone α obs base
  have eq := Option.some.inj (cur.symm.trans current); subst id
  have tasks := Fclose.startTask (show CallsTaskEntry a.caller.mem tid from ⟨cur, alone⟩) flush close
  have tail_ : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseFileSpec tid) a s tid obs base)
      (29 + (cost + 65)) base u := by
    apply (run K L tid tasks.current tasks.alone α obs base).thenNext (b := cost + 65)
    intro events state end_
    rcases end_ with ((⟨F, mid, rs, hf, last, stack, out_, post, rfl⟩ | ⟨_, _, stop, _⟩) | ⟨_, _, fault, _⟩)
    · have returned : ReturnThread image (Fclose.frame 3 Fclose.closePC :: s) mid state := ⟨F, hf, last, stack, out_⟩
      have wr := (h.start.callback f flush).2.2
      obtain ⟨ret, zero, df, tasksAfter, record⟩ := closeCallback ready post tasks
      have res := close.closeResume wr ret s
      have reg := close.live ret
      have status := ret.2.2.2.1.trans bp
      have closed : Fclose.Timer.Closed a tid mid rs := ⟨⟨f, cb, flush, close, bp, post⟩, record⟩
      obtain ⟨rep, room⟩ := h.release tid mid rs closed
      obtain ⟨inner, w, t2, enter2, path2, args, r, bp2, flag⟩ :=
        Fclose.releasePathDF reg rep h.regular zero room s
      rw [status] at bp2
      obtain ⟨preFree, footer, _⟩ := h.heap tid mid rs closed inner w args r bp2 (flag.trans (df.trans dfCb))
      have arg : word inner.args 7 = Fclose.fp a.caller := args.arg _ rfl
      have task2 := Fclose.freeTask tasksAfter args
      have mappedPre : (Free.fileFreePagesSpec (FileHeap.rule tid)).pre (a.heap inner) inner.args inner.mem :=
        ⟨preFree, .inr (by rw [arg]; exact h.owned), FileHeap.heapRule task2.current⟩
      obtain ⟨g2, ent2, run2⟩ := free (a.heap inner) inner.args inner.mem (Nat.le_refl _)
        mappedPre (Fclose.frame 22 Fclose.Hook.file.pc :: s)
      have same2 := Option.some.inj (enter2.symm.trans ent2); subst g2
      have tail2 : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseFileSpec tid) a s tid obs base)
          (cost + 7) (base ++ callsObserved obs rs) t2 := by
        apply (run2 K L tid task2.current task2.alone α obs (base ++ callsObserved obs rs)).thenNext (b := 7)
        intro events2 state2 boundary
        rcases boundary.returnOrStop with ⟨out2, heapEvents, returned2, postFree, rfl⟩ | ⟨_, _, stop2, _⟩
        · obtain ⟨o, H', finish_, _, _, store2, _, heap, _, _, _⟩ :=
            Fclose.afterFree footer preFree.inv args r postFree.1
          have pc := args.guard room.free
          have resume2 : Thread.ret image (Fclose.frame 22 Fclose.Hook.file.pc :: s) out2 =
              .next (Fclose.block 22 Fn.fclose.b22 out2.values out2.store s) := by
            have tag : out2.tag = some ⟨64, Fclose.Hook.file.pc⟩ :=
              heap.returns.1.trans (congrArg (fun p => some (⟨64, p⟩ : Value)) pc)
            rw [Thread.ret_call_of_accepts (guard := some ⟨64, Fclose.Hook.file.pc⟩)
              (by rw [tag]; decide), Thread.enter_of_func Fclose.lookup]; rfl
          apply CallsStep.step (returned2.step.trans resume2)
          apply CallReturn.segmentReturning finish_ rfl s (fun loc => loc "fclose" _ 22 _ Fclose.lookup rfl)
          intro z actual elapsed ending
          apply CallsEnd.of_returnThread (rs := rs ++ heapEvents) ending
          · exact ⟨mid, rs, heapEvents, w, inner, out2, rfl, closed, args, postFree, store2 ▸ elapsed⟩
          · simp [callsObserved, List.flatMap_append, List.append_assoc]
        · exact False.elim stop2
      obtain ⟨j2, cap2, steps2⟩ := path2
      have after_ : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseFileSpec tid) a s tid obs base)
          (cost + 64) (base ++ callsObserved obs rs)
          (Fclose.block 3 Fn.fclose.b3 mid.values mid.store s) :=
        (CallsInvariant.steps (fun loc => loc "fclose" _ 3 _ Fclose.lookup rfl) steps2 tail2).mono (by omega)
      exact CallsStep.step (returned.step.trans res) after_
    · exact False.elim stop
    · exact False.elim fault
  obtain ⟨j, cap, steps⟩ := path
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) steps tail_).mono (by omega)

theorem fcloseFile_expiryKeeps (tid : Tid) (a : Fclose.Context)
    (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) :
    ExpiryKeeps (fun k => (fcloseFileSpec tid).post a { o with store := k } rs) := by
  intro k file opened st dl tm found target armed ⟨mid, recs, heapCalls, w, inner, res, hrs, hcl, hhook, hpost, hexp⟩
  exact ⟨mid, recs, heapCalls, w, inner, res, hrs, hcl, hhook, hpost, hexp.appendExpiry tm found target armed⟩

theorem closeTimerReadFrame {a : Close.Activation} {o rs} (h : Close.timerSpec.post a o rs) :
    Memory.space o.store = Memory.space a.caller.mem ∧
    ∀ p bits, p.toNat + bits / 8 ≤ Memory.userLimit →
      Apart a.caller.mem p (bits / 8) (a.caller.rsp - 16) 8 →
      memLoad o.store p bits = memLoad a.caller.mem p bits := by
  obtain ⟨start, nominal, beforeExp, postFrom, afterExp, _⟩ := h
  obtain ⟨_, _, before, _, tid, _, k, m, _, cur, ph, _, _, _, _, _, _, _, _, selected, backing, store, _, _⟩ := postFrom
  have init := Close.spillFrame a.caller
  have finish_ := KeptBytes.store m (a.caller.rsp - 16) (0x40ef27 : Ptr)
  have phase := ph.memory (ph.current.symm.trans cur)
  have sp : m.currentSpace? = (Close.saved a.caller).currentSpace? :=
    selected.trans (phase.1.trans beforeExp.memory.1)
  have bk : m.backing = (Close.saved a.caller).backing :=
    backing.trans (phase.2.trans beforeExp.memory.2.1)
  have viewM : Memory.space m = Memory.space a.caller.mem :=
    (congrArg (·.getD {}) sp).trans init.space
  have viewNom : Memory.space nominal.store = Memory.space a.caller.mem := by
    rw [store]; exact finish_.space.trans viewM
  have viewO : Memory.space o.store = Memory.space a.caller.mem :=
    (congrArg (·.getD {}) afterExp.memory.1).trans viewNom
  refine ⟨viewO, fun p bits low away => ?_⟩
  rw [Musl.memLoad_of_memory afterExp.memory.1 afterExp.memory.2.1, store]
  apply (finish_.load low (by simpa using Apart.of_space' viewM away)).trans
  exact (Musl.memLoad_of_memory sp bk p bits).trans (init.load low (by simpa using away))

end ProvableZdr.Llama2c.Parts.Checkpoint.AfterFcloseExtra
