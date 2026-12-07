import ProvableZdr.Llama2c.Musl.Stdio.FreadRegular
import ProvableZdr.Llama2c.Musl.Stdio.FreadPrefixInv
import ProvableZdr.Llama2c.Musl.Stdio.FreadModeInv
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- The static, stack and live heap regions are disjoint from this call's
writes. At each callback the residual destination and TLS errno address
determine the physical footprint. All separation refers to the entry map. -/
structure Persistent (c : Call) (files : List OpenFileSlot) : Prop where
  initial : Retained c files
  room : ModeRoom c c.mem
  mode : RegularRetained c.mem (fp c) files (modePhysical c)
  callback : ∀ {n m log}, History c n m log → ∀ {o}, ModeResult c m o →
    ∀ {v}, Loop c v n → ∀ {a : ReadFile.Activation}, DataChild c n v o.store a.caller → ReadFile.Ready a →
      (∀ w ∈ ReadFile.scratchRanges a.caller a.buf, Apart c.mem w.1 w.2 (fp c) fileBytes) ∧
      RegularRetained c.mem (fp c) files (ReadFile.footprint a.caller a.buf)

private theorem move {k m p files ws us} (g : RegularRetained k p files ws)
    (view : Memory.space m=Memory.space k) (sub : ∀ w ∈ us, w∈ws) : RegularRetained m p files us :=
  ⟨g.distinct,fun r hr w hw => Apart.of_space' view (g.globals r hr w (sub w hw)),
    fun p mem ne w hw => Apart.of_space' view (g.other p mem ne w (sub w hw)),
    fun f mem off ho w hw => Apart.of_space' view (g.links f mem off ho w (sub w hw))⟩

private theorem modeRoom {c m} (g : ModeRoom c c.mem) (view : Memory.space m=Memory.space c.mem) : ModeRoom c m := by
  have rd {p n} (r : Readable c.mem p n) : Readable m p n := ⟨r.1,Accessible.of_space' view r.2⟩
  have wr {p n} (w : Writable code c.mem p n) : Writable code m p n :=
    ⟨w.1,Accessible.of_space' view w.2.1,fun x hx => Apart.of_space' view (w.2.2 x hx)⟩
  exact ⟨WriteRequest.fileAccessOfSpace g.file view,rd g.linkRead,wr g.linkWrite,rd g.saveRead,wr g.saveWrite,
    Apart.of_space' view g.apart,Apart.of_space' view g.linkFile,Apart.of_space' view g.saveFile⟩

theorem RefillStep.preserve {c n m log a o ans s H files phase} (step : RefillStep c n m a o ans)
    (past : History c n m log) (p : Persistent c files) (view : Memory.space m=Memory.space c.mem)
    (inv : StdioInv s (FileHeap.owns H) files phase m) :
    Memory.space o.store=Memory.space c.mem ∧ StdioInv s (FileHeap.owns H) files phase o.store := by
  obtain ⟨oriented,mode,v,regs,child⟩ := step.oriented
  have orientedView := mode.frame.space.trans view
  have room := modeRoom p.room orientedView
  have modeInv := mode.preserve (modeRoom p.room view) inv (move p.mode view (fun _ h => h))
  have input := child.preserve modeInv room.file room.linkFile (move p.mode orientedView (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact List.mem_cons_self))
  have link : KeptBytes oriented.store a.caller.mem [(childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  have innerView := link.space.trans orientedView
  obtain ⟨extra,geometry⟩ := p.callback past mode regs child step.ready
  refine ⟨(step.result.memory step.ready).1.trans innerView,step.result.preserve step.ready input ?_ ?_⟩
  · intro w hw; rw [child.file]; exact Apart.of_space' innerView (extra w hw)
  · rw [child.file]; exact move geometry innerView (fun _ h => h)

theorem History.preserve {c n m log s H files phase} (past : History c n m log) (r : Entry c) (p : Persistent c files)
    (inv : StdioInv s (FileHeap.owns H) files phase c.mem) :
    Memory.space m=Memory.space c.mem ∧ StdioInv s (FileHeap.owns H) files phase m := by
  induction past with
  | start initial => exact ⟨initial.frame.space,initial.preservePrefix r p.initial p.mode.distinct.1.symm inv⟩
  | next past step _ ih => exact step.preserve past p ih.1 ih.2

/-- Preservation at the public return includes a full item, sticky EOF,
and an incomplete item after a kernel EOF or error. -/
theorem Result.preserve {c o log s H files phase} (res : Result c o log) (r : Entry c) (p : Persistent c files)
    (inv : StdioInv s (FileHeap.owns H) files phase c.mem) : StdioInv s (FileHeap.owns H) files phase o.store := by
  cases res with
  | full past _ => exact (past.preserve r p inv).2
  | sticky past _ stop _ =>
    obtain ⟨oriented,state,_,store⟩ := stop
    have ⟨view,held⟩ := past.preserve r p inv
    rw [store]; exact state.preserve (modeRoom p.room view) held (move p.mode view (fun _ h => h))
  | stopped past _ step _ store _ =>
    have ⟨view,held⟩ := past.preserve r p inv
    rw [store]; exact (step.preserve past p view held).2

end ProvableZdr.Llama2c.Musl.Stdio.Fread
