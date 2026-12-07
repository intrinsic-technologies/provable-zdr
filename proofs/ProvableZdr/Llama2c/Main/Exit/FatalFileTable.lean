import ProvableZdr.Llama2c.Main.Exit.DrainedWalk
import ProvableZdr.Llama2c.Musl.Stdio.PipeInv

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Musl.Stdio Exit.History
open LinuxUserProofs.Musl.ExitProof (exitAt)

/-- FILE-list and seek facts at a diagnostic's call to libc exit. A short
    fread supplies the consumed read window of its still-linked input FILE. -/
structure ExitFileTable (files : List OpenFileSlot) (m : KernelData) : Prop where
  list : files=[] ∨ ∃ f, files=[f] ∧ (f.kind=.checkpoint ∨ f.kind=.tokenizer)
  head : Readable m ListAdd.head 8
  headWritable : Writable code m ListAdd.head 8
  links : Linked m 0 (memLoad m ListAdd.head 64) files
  refs : ∀ r∈Musl.Stdio.Exit.refs, Readable m r.1 8 ∧ memLoad m r.1 64=r.2
  flag : Readable m ListAdd.need 1 ∧ memLoad m ListAdd.need 8=0
  stderr : FileRep m Musl.Stdio.stderr .stderr
  objects : ∀ p, Musl.Stdio.Exit.Represented files p → ∃ kind, FileRep m p kind
  windows : ∀ p, Musl.Stdio.Exit.Represented files p → FileAccess m p ∧ ExitFile.drained m p ∧ ExitFile.consumed m p

/-- For the short-read branch the only extra FILE window is the consumed
    window of its one heap FILE. The other equations are the static windows
    of shortExitReady and the actual pipe stdio invariant. -/
theorem ExitFileTable.ofStdio {l s owns files} (inv : PipeStdioInv l owns files s)
    (list : files=[] ∨ ∃ f, files=[f]) (stdinRead : ExitFile.consumed s.external Musl.Stdio.stdin)
    (stdoutWrite : ExitFile.drained s.external Musl.Stdio.stdout)
    (consumed : ∀ f∈files, ExitFile.consumed s.external f.ptr) (inj : AllInjective s.external) :
    ExitFileTable files s.external := by
  have table : ∀ p, Musl.Stdio.Exit.Represented files p → ∃ kind, FileRep s.external p kind := by
    rintro p (rfl|rfl|rfl|⟨f,h,rfl⟩)
    · exact ⟨_,inv.staticIn⟩
    · exact ⟨_,inv.staticOut⟩
    · exact ⟨_,inv.staticErr⟩
    · exact ⟨_,(inv.heapFiles f h).2.2.1⟩
  refine ⟨list.imp_right (fun ⟨f,eq⟩ => ⟨f,eq,(inv.heapFiles f (eq ▸ List.mem_singleton_self f)).1⟩),
    inv.listHead.1,inv.listHead.2,inv.links,?_,inv.needLocks,inv.staticErr,table,?_⟩
  · intro r hr; apply inv.references
    simp only [Musl.Stdio.Exit.refs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> decide
  · intro p hp; obtain ⟨kind,file⟩ := table p hp
    refine ⟨⟨file.readable,file.writable,fun x y _ _ => inj x y trivial trivial⟩,?_⟩
    rcases hp with rfl|rfl|rfl|⟨f,h,rfl⟩
    · exact ⟨inv.staticIn.noPendingWrite (by decide) (by decide),stdinRead⟩
    · exact ⟨stdoutWrite,inv.staticOut.noPendingRead (.inl rfl)⟩
    · exact ⟨(Llama2c.ReadCheckpoint.stderrBounds inv.staticErr).1,inv.staticErr.noPendingRead (.inr rfl)⟩
    · obtain ⟨kind,_,rep,_⟩ := inv.heapFiles f h
      exact ⟨rep.noPendingWrite (by rcases kind with h|h <;> simp [h]) (by rcases kind with h|h <;> simp [h]),consumed f h⟩

private theorem refsMember {r : Ptr × Ptr} (h : r ∈ Musl.Stdio.Exit.refs) : (r.1,64) ∈ Refill.globalWords := by
  simp only [Musl.Stdio.Exit.refs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> decide

private theorem fieldKept {m k files W p} (tab : ExitFileTable files m) (h : Musl.Stdio.Exit.Represented files p)
    (fr : KeptBytes m k W) (away : StackApart m files W) (off bits : Nat) (fit : off+bits/8≤232) (pos : 0<bits/8) :
    field k p off bits=field m p off bits := by
  have access := (tab.windows p h).1
  exact fr.load (access.readAt off (bits/8) fit pos).1
    (fun r hr => (access.apartFrame (away.streams p h r hr).symm off (bits/8) fit pos).symm)

private theorem stdioCallBlock : CheckedBlock "exit" 9 (Fn.exit.b9 place_exit) := by
  have found : image.entry "exit" = some ⟨Fn.exit.fn,place_exit⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.exit.fn,place_exit⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="exit")) rfl
  exact linkedBlock found (by local_instructions Fn.exit.b9) (by guarded_ops Fn.exit.b9) (by shutdown_decoder)

/-- Transport the original list, including the heap node and its next link,
    through the destructor stores and the actual call to __stdio_exit. -/
theorem ExitFileTable.call {files} {c : ExitCall} {w m} (tab : ExitFileTable files c.mem)
    (geometry : Geometry files c) (slots : Slots c) (stack : StackApart c.mem files [(c.rsp-1024,1024)])
    (hook : HookRegisters c w m) :
    ∃ (parent : Call) (t : Thread KernelData), Thread.enterFn image "__stdio_exit" parent.args parent.mem (stdioFrames [])=some t ∧
      Span 2 (exitAt 9 (Fn.exit.b9 place_exit) w m []) t ∧ DrainedFiles parent files ∧
      parent.ret=pc 19 ∧ Writable code parent.mem parent.rsp 8 ∧ word parent.args 3=c.code.setWidth 64 := by
  obtain ⟨a,go,sp,regs⟩ := Llama2c.Exit.exit_call9 (stack:=[]) hook.slot
  let parent : Call := ⟨a,push w m 19⟩
  have low : StackLow c := ⟨Nat.le_trans (by decide) slots.low.1,slots.low.2⟩
  have fr : KeptBytes c.mem parent.mem (writes c) := hook.inv.pushFrame low 19
  have rsp : parent.rsp=c.rsp-16 := by
    change a[4].get 64 = _; rw [sp,Value.get_mk64]; change word w 4-8 = _; rw [hook.inv.sp]; bv_omega
  have away := geometry.writesApart slots stack
  have cell {p bits} (h : (p,bits) ∈ Refill.globalWords) : memLoad parent.mem p bits = memLoad c.mem p bits := by
    have bounds : ∀ r ∈ Refill.globalWords, r.1.toNat+r.2/8≤Memory.userLimit := by decide +kernel
    exact fr.load (bounds (p,bits) h) (away.cells _ h)
  have sep {p bits} (h : (p,bits) ∈ Refill.globalWords) (i : Musl.Stdio.Exit.Slot) :
      Apart parent.mem p (bits/8) (StackWords.slot parent i) 8 := by
    rw [slotAt rsp]; exact Apart.of_space' fr.space (slots.apartSlot (away.cells _ h _ List.mem_cons_self) (by omega))
  have room := slots.room (a:=parent) fr rsp (by decide : 4≤6)
  have entry : Musl.Stdio.Exit.Entry parent := ⟨room,⟨fr.readable tab.flag.1,(cell (by decide)).trans tab.flag.2⟩,
    fun i => sep (bits:=8) (by decide) i⟩
  have node (f : OpenFileSlot) (h : f∈files) : Musl.Stdio.Exit.Represented files f.ptr := .inr (.inr (.inr ⟨f,h,rfl⟩))
  have init : Musl.Stdio.Exit.Initial parent files := by
    constructor
    · exact ⟨fr.readable tab.head,(cell (by decide)).trans (Musl.Stdio.Exit.linkedHead tab.links)⟩
    · intro f mem; obtain ⟨kind,file⟩ := tab.objects f.ptr (node f mem)
      exact ⟨file.nonnull,fr.readable ((tab.windows f.ptr (node f mem)).1.readAt 112 8 (by decide) (by decide))⟩
    · intro pre f rest split
      have mem : f∈files := split ▸ List.mem_append_right pre List.mem_cons_self
      exact (fieldKept tab (node f mem) fr away 112 64 (by decide) (by decide)).trans (Musl.Stdio.Exit.linkedNext tab.links pre f rest split)
    · intro r h; obtain ⟨rd,val⟩ := tab.refs r h; exact ⟨fr.readable rd,(cell (refsMember h)).trans val⟩
    · intro p member i
      rcases List.mem_append.mp member with fixed | dyn
      · change p∈([ListAdd.head,0x417108,0x417208,0x417008] : List Ptr) at fixed
        simp only [List.mem_cons,List.not_mem_nil,or_false] at fixed
        rcases fixed with rfl|rfl|rfl|rfl <;> exact sep (bits:=64) (by decide) i
      · obtain ⟨f,inside,rfl⟩ := List.mem_map.mp dyn
        have access := (tab.windows f.ptr (node f inside)).1
        rw [slotAt rsp]; apply Apart.of_space' fr.space
        exact slots.apartSlot (i:=i.val) ((access.apartFrame (away.streams f.ptr (node f inside) _ List.mem_cons_self).symm
          112 8 (by decide) (by decide)).symm) (by omega)
  let t := Musl.Stdio.Exit.block 0 Fn.__stdio_exit.b0 a parent.mem (stdioFrames [])
  have enter : Thread.enterFn image "__stdio_exit" parent.args parent.mem (stdioFrames [])=some t := by
    rw [Thread.enterFn_of_func Musl.Stdio.Exit.lookup]; rfl
  change (exitAt 9 _ w m []).blockStep image = .ofOption (Thread.enterFn image "__stdio_exit" parent.args parent.mem _) at go
  rw [enter] at go
  have entered := stdioCallBlock.span ProvableZdr.Llama2c.Exit.func_exit (StepsLe.blockAt (n:=2) ProvableZdr.Llama2c.Exit.func_exit go (by decide)) (by decide)
  have tag : parent.rsp=word w 4-8 := by change a[4].get 64=_; rw [sp]; rfl
  refine ⟨parent,t,enter,entered,⟨entry,init,⟨room,slots.scratchApart rsp fr away,?_⟩,?_,?_⟩,?_,?_,?_⟩
  · intro p h
    obtain ⟨access,drained,consumed⟩ := tab.windows p h
    have eq (off : Nat) (fit : off+8≤232) := fieldKept tab h fr away off 64 fit (by decide)
    exact ⟨WriteRequest.fileAccessOfSpace access fr.space,(eq 40 (by decide)).trans (drained.trans (eq 56 (by decide)).symm),
      (eq 8 (by decide)).trans (consumed.trans (eq 16 (by decide)).symm)⟩
  · exact representedAfter tab.stderr fr (away.streams _ (.inr (.inr (.inl rfl))))
  · intro p h; obtain ⟨kind,obj⟩ := tab.objects p h
    exact ⟨kind,representedAfter obj fr (away.streams _ h)⟩
  · change memLoad parent.mem parent.rsp 64 = _; rw [tag]
    exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ hook.slot
  · rw [tag]; exact (KeptBytes.store m _ (pc 19)).writable hook.slot
  · change a[3].get 64 = _
    rw [regs.get 3 (by decide) (by decide),hook.status]; rfl

end ProvableZdr.Llama2c.Main.Exit
