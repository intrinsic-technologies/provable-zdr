import ProvableZdr.Llama2c.Main.Exit.DrainedVisit
import ProvableZdr.Llama2c.Main.Exit.ListSites

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Musl.Stdio Trace Exit.History
open LinuxUserProofs.Musl.ExitProof (exitAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

private theorem placed : image.entry "__stdio_exit" = some ⟨Fn.__stdio_exit.fn,place___stdio_exit⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_exit.fn,place___stdio_exit⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdio_exit")) rfl

private theorem block1 : CheckedBlock "__stdio_exit" 1 (Fn.__stdio_exit.b1 place___stdio_exit) :=
  linkedBlock (b:=1) placed (by local_instructions Fn.__stdio_exit.b1)
    (by guarded_ops Fn.__stdio_exit.b1) (by shutdown_decoder)

private theorem block5 : CheckedBlock "__stdio_exit" 5 (Fn.__stdio_exit.b5 place___stdio_exit) :=
  linkedBlock (b:=5) placed (by local_instructions Fn.__stdio_exit.b5)
    (by guarded_ops Fn.__stdio_exit.b5) (by shutdown_decoder)

private theorem block6 : CheckedBlock "__stdio_exit" 6 (Fn.__stdio_exit.b6 place___stdio_exit) :=
  linkedBlock (b:=6) placed (by local_instructions Fn.__stdio_exit.b6)
    (by guarded_ops Fn.__stdio_exit.b6) (by shutdown_decoder)

private theorem entryCheck : unchecked (accepts ListSites.sites)
    (.atBlock "__stdio_exit" 1 [some ("exit",10)]) 14 false (.atBlock "__stdio_exit" 0 [some ("exit",10)]) = false := by
  decide +kernel

private theorem DrainedFiles.visit {parent files v m p} (h : DrainedFiles parent files) (i : Musl.Stdio.Exit.Site)
    (rep : Musl.Stdio.Exit.Represented files p) (prev : Musl.Stdio.Exit.Scratch parent m) (view : Musl.Stdio.Exit.View parent files m)
    (live : Musl.Stdio.Exit.Live parent v) (arg : i.argument v m p) :
    ∃ w k, Musl.Stdio.Exit.Live parent w ∧ word w 3=word v 3 ∧ Musl.Stdio.Exit.Scratch parent k ∧
      Musl.Stdio.Exit.View parent files k ∧ Span 19 (Musl.Stdio.Exit.block i.index i.body v m (stdioFrames []))
        (Musl.Stdio.Exit.block (i.index+1) i.after_ w k (stdioFrames [])) := by
  obtain ⟨inner,t,child,enter,steps⟩ := Musl.Stdio.Exit.dispatch i live arg (view.writable (h.entry.room.write 2 (by decide))) (stdioFrames [])
  have front : Span 2 (Musl.Stdio.Exit.block i.index i.body v m (stdioFrames [])) t := by
    cases i
    · exact FileListBlock.block2.span Musl.Stdio.Exit.lookup steps (by decide)
    · exact block5.span Musl.Stdio.Exit.lookup steps (by decide)
    · exact block6.span Musl.Stdio.Exit.lookup steps (by decide)
  obtain ⟨w,k,reg,bx,fr,view',close⟩ := h.close rep prev view live child enter
  exact ⟨w,k,reg,bx,fr,view',front.trans close⟩

private theorem toStdin {parent files} (h : DrainedFiles parent files)
    (list : files=[] ∨ ∃ f, files=[f]) :
    ∃ t v m, Thread.enterFn image "__stdio_exit" parent.args parent.mem (stdioFrames [])=some t ∧
      Musl.Stdio.Exit.Live parent v ∧ Musl.Stdio.Exit.Scratch parent m ∧ Musl.Stdio.Exit.View parent files m ∧
      Span 40 t (Musl.Stdio.Exit.block 5 Fn.__stdio_exit.b5 v m (stdioFrames [])) := by
  let mem := Musl.Stdio.Exit.locked parent
  have view := Musl.Stdio.Exit.lockedView parent files
  have prev := Musl.Stdio.Exit.scratchLocked parent h.entry.room
  obtain ⟨t,v,enter,lock,reg,ax⟩ := Musl.Stdio.Exit.enter h.entry (stdioFrames [])
  obtain ⟨F,lookup,origin,pt⟩ := originOfFunction enter
  cases Option.some.inj (Musl.Stdio.Exit.lookup.symm.trans lookup)
  have first := spanOfChecked (certifiedSites ListSites.sites) lock origin (by rw [pt]; exact entryCheck)
  have hd := (view.external h.initial (p:=ListAdd.head) (by simp [Musl.Stdio.Exit.externalCells]) h.initial.head.1).trans h.initial.head.2
  obtain ⟨w,cells,reg',bx⟩ := Musl.Stdio.Exit.head reg ax (view.readable h.initial.head.1) hd (stdioFrames [])
  have two := first.trans (block1.span Musl.Stdio.Exit.lookup cells (by decide))
  obtain ⟨z,test,live,bx'⟩ := Musl.Stdio.Exit.cursor (m:=mem) reg' bx (stdioFrames [])
  rcases list with rfl | ⟨f,rfl⟩
  · simp only [Musl.Stdio.Exit.headOf,ite_true] at test
    exact ⟨t,z,mem,enter,live,prev,view,(two.trans (FileListBlock.block4.edge Musl.Stdio.Exit.lookup (by decide) test)).mono (by decide)⟩
  · have nonzero := (h.initial.next f (List.mem_singleton_self _)).1
    simp only [Musl.Stdio.Exit.headOf,nonzero,ite_false] at test
    have atNode := two.trans (FileListBlock.block4.edge Musl.Stdio.Exit.lookup (by decide) test)
    have hp : Musl.Stdio.Exit.Represented [f] f.ptr := .inr (.inr (.inr ⟨f,List.mem_singleton_self _,rfl⟩))
    obtain ⟨a,k,r,bxk,fr,watch,node⟩ := h.visit .node hp prev view live bx'
    have rd := (h.initial.next f (List.mem_singleton_self _)).2
    have member : f.ptr+112 ∈ Musl.Stdio.Exit.externalCells [f] := by simp [Musl.Stdio.Exit.externalCells]
    have next : field k f.ptr 112 64=0 := (watch.external h.initial member rd).trans (h.initial.chain [] f [] rfl)
    obtain ⟨b,load,r',zero⟩ := Musl.Stdio.Exit.advance r (bxk.trans bx') (watch.readable rd) next (stdioFrames [])
    obtain ⟨out,branch,last,_⟩ := Musl.Stdio.Exit.cursor (m:=k) r' zero (stdioFrames [])
    simp only [ite_true] at branch
    have tail := (FileListBlock.block3.span Musl.Stdio.Exit.lookup load (by decide)).trans (FileListBlock.block4.edge Musl.Stdio.Exit.lookup (by decide) branch)
    exact ⟨t,out,k,enter,last,fr,watch,((atNode.trans node).trans tail).mono (by decide)⟩

/-- The checked native sequence visits the singleton when present, followed by
    stdin, stdout and stderr. It returns the status in EBX at exit's _Exit call. -/
theorem DrainedFiles.walk {parent files} (h : DrainedFiles parent files)
    (list : files=[] ∨ ∃ f, files=[f]) (link : parent.ret=pc 19) (wr : Writable code parent.mem parent.rsp 8) :
    ∃ (t : Thread KernelData) (out : CFG.Output Value KernelData Reg.count),
      Thread.enterFn image "__stdio_exit" parent.args parent.mem (stdioFrames [])=some t ∧
      Span 98 t (exitAt 10 (Fn.exit.b10 place_exit) out.values out.store []) ∧
      out.values[3].get 32=(word parent.args 3).setWidth 32 ∧ Writable code out.store (word out.values 4-8) 8 := by
  obtain ⟨t,z,m,en,live,fr,view,front⟩ := toStdin h list
  obtain ⟨a,k,reg,_,fr',view',input⟩ := h.visit .input (.inl rfl) fr view live
    (view.ref h.initial (0x417108,Musl.Stdio.stdin) (by decide))
  obtain ⟨b,j,last,_,fr'',view'',output⟩ := h.visit .output (.inr (.inl rfl)) fr' view' reg
    (view'.ref h.initial (0x417208,Musl.Stdio.stdout) (by decide))
  have err : Musl.Stdio.Exit.Represented files Musl.Stdio.stderr := .inr (.inr (.inl rfl))
  have file := representedAfter h.stderr fr'' (h.drained.away.streams _ err)
  have access := WriteRequest.fileAccessOfSpace (h.drained.windows _ err).1 fr''.space
  have apart := h.drained.away.streams _ err _ (List.mem_map.mpr ⟨(1 : Musl.Stdio.Exit.Slot),by decide,rfl⟩)
  obtain ⟨o,steps,bx,slot⟩ := stderrToExitOfStatus h.entry h.initial view'' last file access
    (Apart.of_space' fr''.space apart.symm) wr link []
  exact ⟨t,o,en,((front.trans input).trans output).trans (stderrSpan steps),bx,slot⟩

end ProvableZdr.Llama2c.Main.Exit
