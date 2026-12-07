import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Cursor
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.History
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Transport
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeNextPage
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior

structure Point (l : Launch) (row p : List Decision) (H : HeapState) (x : State Img.image) : Prop where
  exhausted : (Ladder.trace P l.initial p).ending=.exhausted
  state : atPrefix l p=x.machine
  history : History l row p H
  safe : Safe l.initial x.machine l.tid l.ports
  pipe : PipeFrame l x.machine
  carry : Transport l (atPrefix l row) x.machine.external

theorem Point.kernel {l row p H x} (h : Point l row p H x) : KernelFacts l x.machine :=
  KernelFacts.of_store h.carry.kernel rfl

theorem Point.physical {l row p H x t} (h : Point l row p H x) (run : Running x l.tid t) :
    Calls.AllocatorReplies.PhysicalFacts l x.machine :=
  Calls.AllocatorReplies.PhysicalFacts.entry h.safe h.pipe h.kernel.toKernelStore run.current

private theorem Point.extend {l row p H x y d} (h : Point l row p H x)
    (closed : heapCallsClosed l row) (go : (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [])
    (outside : publicRequest x.machine x.machine.RIP=none)
    (safe : Safe l.initial y.machine l.tid l.ports) (pipe : PipeFrame l y.machine)
    (carry : Transport l (atPrefix l row) y.machine.external) : Point l row (p++[d]) H y := by
  have edge := h.state.symm ▸ (step_next go).1
  have next := rowPrefixNext h.exhausted edge
  exact ⟨next.1,next.2,h.history.advance closed h.exhausted edge (h.state ▸ outside),safe,pipe,carry⟩

theorem Point.schedule {l row p H x tid} (h : Point l row p H x) (closed : heapCallsClosed l row)
    (outside : publicRequest x.machine x.machine.RIP=none)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.schedule tid)=.next x []) :
    Point l row (p++[.schedule tid]) H x := h.extend closed go outside h.safe h.pipe h.carry

theorem Point.expire {l row p H x f opened st dl tm ans} (h : Point l row p H x) (closed : heapCallsClosed l row)
    (outside : publicRequest x.machine x.machine.RIP=none)
    (found : x.machine.external.openFiles.openFiles.get? f=some opened) (target : opened.target=.timerfd st)
    (armed : st.timer=.armed dl)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.trigger f ans)=.next (expiredState x f st dl tm) []) :
    Point l row (p++[.trigger f ans]) H (expiredState x f st dl tm) := by
  apply h.extend closed go outside (safeAfterExpiry dl tm h.safe found target) (pipeFrameAfterExpiry dl tm h.pipe found target)
  exact h.carry.expire (safeOfStore (s:=x.machine) rfl h.safe) found target armed tm

theorem Point.run {l row p H x y t u i} (h : Point l row p H x) (closed : heapCallsClosed l row)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t) (fn : t.fn="free_tokenizer")
    (inst : t.step Img.image=.next u) (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [])
    (ag' : Agrees Img.instrs.lifting y) (run' : Running y l.tid u) : Point l row (p++[.run i]) H y := by
  have src := running_relation ag run
  have dst := running_relation ag' run'
  have forms := (cursor src.boundary fn).1
  have files : Files x.machine.external t.cursor.store := by
    rw [src.store]; exact ⟨h.kernel.filesApart,rfl,fun _ _ _ _ => rfl⟩
  have preserved := forms.next files inst
  have changed := thread_step_store inst
  have frontier := threadNextPage inst
  rw [src.store,dst.store] at changed frontier
  rw [dst.store] at preserved
  exact h.extend closed go (away h.state ag run fn).1 (safeBacking h.safe changed preserved.2.2)
    (pipeFrameBacking h.pipe changed) (h.carry.backing changed frontier)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
