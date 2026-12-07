import ProvableZdr.Llama2c.Main.Exit.InputWalk
import ProvableZdr.Llama2c.Main.Exit.ReadWalk
import ProvableZdr.Llama2c.Musl.Stdio.ExitDrainedReady

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Trace

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

/-- The physical FILE fields used by a close_file visit after a short read.
    The window equations, FILE lock and bounds are all at the stdio entry. -/
structure DrainedFiles (parent : Call) (files : List OpenFileSlot) : Prop where
  entry : Musl.Stdio.Exit.Entry parent
  initial : Musl.Stdio.Exit.Initial parent files
  drained : Musl.Stdio.Exit.Drained ⟨parent,files⟩
  stderr : FileRep parent.mem Musl.Stdio.stderr .stderr
  objects : ∀ p, Musl.Stdio.Exit.Represented files p → ∃ kind, FileRep parent.mem p kind

namespace FileListBlock

theorem placed : image.entry "__stdio_exit" = some ⟨Fn.__stdio_exit.fn,place___stdio_exit⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_exit.fn,place___stdio_exit⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdio_exit")) rfl

theorem block2 : CheckedBlock "__stdio_exit" 2 (Fn.__stdio_exit.b2 place___stdio_exit) :=
  linkedBlock (b:=2) placed (by local_instructions Fn.__stdio_exit.b2)
    (by guarded_ops Fn.__stdio_exit.b2) (by shutdown_decoder)

theorem block3 : CheckedBlock "__stdio_exit" 3 (Fn.__stdio_exit.b3 place___stdio_exit) :=
  linkedBlock (b:=3) placed (by local_instructions Fn.__stdio_exit.b3)
    (by guarded_ops Fn.__stdio_exit.b3) (by shutdown_decoder)

theorem block4 : CheckedBlock "__stdio_exit" 4 (Fn.__stdio_exit.b4 place___stdio_exit) :=
  linkedBlock (b:=4) placed (by local_instructions Fn.__stdio_exit.b4)
    (by guarded_ops Fn.__stdio_exit.b4) (by shutdown_decoder)

private noncomputable def site {b body} (block : (Fn.__stdio_exit.ir place___stdio_exit).blocks b=some body)
    (checked : CheckedBlock "__stdio_exit" b body) : CheckedSite where
  fn := "__stdio_exit"
  label := b
  checked := by
    intro F other found hit
    cases Option.some.inj (Musl.Stdio.Exit.lookup.symm.trans found)
    cases Option.some.inj (block.symm.trans hit)
    exact checked

noncomputable def sites : List CheckedSite :=
  [site rfl block2,site rfl block3,site rfl block4] ++ CloseSites.sites

end FileListBlock

private theorem closeCheck (i : Musl.Stdio.Exit.Site) :
    unchecked (accepts FileListBlock.sites) (.atBlock "__stdio_exit" (i.index+1) [some ("exit",10)]) 17 false
      (.atBlock "close_file" 0 [some ("__stdio_exit",i.index+1),some ("exit",10)]) = false := by
  cases i <;> decide +kernel

/-- Run the actual close_file, including its return to the list or static
    walker. The caller's watched words and the next pointer survive the push. -/
theorem DrainedFiles.close {parent files i v m p inner t}
    (h : DrainedFiles parent files) (rep : Musl.Stdio.Exit.Represented files p)
    (prev : Musl.Stdio.Exit.Scratch parent m) (view : Musl.Stdio.Exit.View parent files m)
    (live : Musl.Stdio.Exit.Live parent v) (child : Musl.Stdio.Exit.Child parent i v m p inner)
    (en : Thread.enterFn image "close_file" inner.args inner.mem
      (Musl.Stdio.Exit.frame (i.index+1) i.pc :: stdioFrames []) = some t) :
    ∃ w k, Musl.Stdio.Exit.Live parent w ∧ word w 3=word v 3 ∧ Musl.Stdio.Exit.Scratch parent k ∧
      Musl.Stdio.Exit.View parent files k ∧ Span 17 t (Musl.Stdio.Exit.block (i.index+1) i.after_ w k (stdioFrames [])) := by
  have wr := prev.writable (h.entry.room.write 2 (by decide))
  have mid := child.scratch h.drained prev
  have last : inner.ret=i.pc := by
    unfold Call.ret; rw [child.sp,child.store]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have ret : inner.Returnable := ⟨child.sp ▸ mid.readable (h.entry.room.read 2),by rw [last]; cases i <;> decide⟩
  have addr := Musl.Stdio.Exit.childSave child.sp
  have apart : Apart inner.mem inner.rsp 8 (inner.rsp-8) 8 := by
    rw [addr,child.sp]; exact Apart.of_space' mid.space (h.entry.room.apart 2 3 (by decide))
  have save := mid.writable (h.entry.room.write 3 (by decide))
  obtain ⟨kind,file⟩ := h.objects p rep
  have viewFile := representedAfter file mid (h.drained.away.streams p rep)
  have access := WriteRequest.fileAccessOfSpace (h.drained.windows p rep).1 mid.space
  have obj := h.drained.away.streams p rep _ (List.mem_map.mpr ⟨(3 : Musl.Stdio.Exit.Slot),by decide,rfl⟩)
  obtain ⟨write,read⟩ := h.drained.fields rep mid
  have room : ExitFile.EmptyRoom inner := by
    refine ⟨⟨?_,?_,?_,addr ▸ save,?_⟩,ret,addr ▸ mid.readable (h.entry.room.read 3),apart,?_,?_⟩
    all_goals rw [show ExitFile.fp inner=p from child.arg]
    · exact access
    · exact viewFile.nonnull
    · exact viewFile.lock
    · rw [addr]; exact Apart.of_space' mid.space obj.symm
    · exact write
    · exact read
  let fs := Musl.Stdio.Exit.frame (i.index+1) i.pc :: stdioFrames []
  obtain ⟨o,⟨returns,stored⟩,_,n,u,ent,limit,walk,exit_⟩ :=
    ExitFile.emptyWithin.under (c:=inner) ⟨⟨rfl,rfl⟩,room⟩ fs
  obtain ⟨restored,bx,back⟩ := child.resume live wr returns (stdioFrames [])
  obtain rfl := Option.some.inj (en.symm.trans ent)
  obtain ⟨F,found,origin,pt⟩ := originOfFunction ent
  cases Option.some.inj (ExitFile.lookup.symm.trans found)
  have steps : StepsLe image 17 _ (Musl.Stdio.Exit.block (i.index+1) i.after_ o.values o.store (stdioFrames [])) :=
    ⟨n+1,by omega,walk.trans (.succ (exit_.trans back) (.zero _))⟩
  refine ⟨o.values,o.store,restored,bx,?_,?_,spanOfChecked (certifiedSites FileListBlock.sites) steps origin ?_⟩
  · rw [stored,ExitFile.pushed,addr]
    exact Musl.Stdio.Exit.scratchStore h.entry.room mid (i:=3) (by decide) _
  · apply view.after (mode:=.drained) h.entry h.initial child _ (show ExitFile.Result inner o [] .drained from ⟨rfl,stored⟩)
    intro ptr member
    refine ⟨?_,trivial⟩
    rw [addr]; apply Apart.of_space' mid.space
    rcases List.mem_append.mp member with slots | outside
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at slots
      rcases slots with rfl|rfl
      · simpa [StackWords.slot] using h.entry.room.apart 0 3 (by decide)
      · exact h.entry.room.apart 1 3 (by decide)
    · exact h.initial.apart _ outside 3
  · rw [pt]; exact closeCheck i

end ProvableZdr.Llama2c.Main.Exit
