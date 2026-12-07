import ProvableZdr.Llama2c.Main.Exit.Hooks
import ProvableZdr.Llama2c.Main.Exit.Streams
import ProvableZdr.Llama2c.Musl.Stdio.ExitDispatch
import ProvableZdr.Llama2c.Musl.Stdio.ExitStatic
import ProvableZdr.Llama2c.Main.Cleanup.StdinClose

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl
open LinuxUserProofs.VM Img Musl.Stdio Exit.History Spec Composition
open LinuxUserProofs.Musl.ExitProof (exitAt)

theorem representedAfter {m k p kind W} (rep : FileRep m p kind) (frame : KeptBytes m k W)
    (apart : ∀ w ∈ W, Apart m p Musl.Stdio.fileBytes w.1 w.2) : FileRep k p kind := by
  have fieldKept (off bits) (width : 0 < bits / 8) (fits : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field k p off bits = field m p off bits := by
    have low := rep.readable.1
    have offset := toNat_add_ofNat low (show off < Musl.Stdio.fileBytes by omega)
    apply frame.load (by rw [offset]; omega)
    intro w member
    exact ((apart w member).symm.sub low (by rw [offset]; omega) (by rw [offset]; omega)).symm
  apply rep.ofFieldsWithFlags frame.space
  · rw [fieldKept 0 32 (by decide) (by decide)]; exact rep.flags
  · intro off bits h; exact fieldKept off bits h.2.1 h.2.2

private theorem refsWord {r : Ptr × Ptr} (h : r ∈ Musl.Stdio.Exit.refs) :
    (r.1,64) ∈ Refill.globalWords := by
  simp only [Musl.Stdio.Exit.refs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

/-- Admit the actual stdio call after the destructor. The handoff includes
the empty list head and the three relocated FILE pointers read by its walker. -/
theorem stdioEntry {l : Launch} {s : KernelState} {H} {c : ExitCall} {w m}
    (inv : Concrete.StdioInv l s H) (same : s.external = c.mem)
    (geometry : Geometry [] c) (slots : Slots c) (stack : StackApart c.mem [] [(c.rsp-1024,1024)])
    (hook : HookRegisters c w m) (rs : List (Frame KernelData)) :
    ∃ (child : Call) (t : Thread KernelData),
      Thread.enterFn image "__stdio_exit" child.args child.mem (.call "exit" 10 (some ⟨64,pc 19⟩)::rs) = some t ∧
      StepsLe image 2 (exitAt 9 (Fn.exit.b9 place_exit) w m rs) t ∧ Musl.Stdio.Exit.Entry child ∧ Musl.Stdio.Exit.Initial child [] ∧
      child.rsp = c.rsp-16 ∧ child.ret = pc 19 ∧ RegistersKeptBut [0,4] w child.args ∧
      KeptBytes c.mem child.mem (writes c) ∧ FileRep child.mem Musl.Stdio.stdin .stdin ∧
      FileRep child.mem Musl.Stdio.stdout .stdout ∧ FileRep child.mem Musl.Stdio.stderr .stderr := by
  obtain ⟨a,go,sp,regs⟩ := Llama2c.Exit.exit_call9 (stack:=rs) hook.slot
  let child : Call := ⟨a,push w m 19⟩
  have low : StackLow c := ⟨Nat.le_trans (by decide) slots.low.1,slots.low.2⟩
  have frame : KeptBytes c.mem child.mem (writes c) := hook.inv.pushFrame low 19
  have addr : child.rsp=c.rsp-16 := by change a[4].get 64 = _; rw [sp,Value.get_mk64]; change word w 4-8 = _; rw [hook.inv.sp]; bv_omega
  have away := geometry.writesApart slots stack
  have cell {p bits} (h : (p,bits) ∈ Refill.globalWords) :
      memLoad child.mem p bits = memLoad s.external p bits := by
    rw [same]
    have fits : ∀ r ∈ Refill.globalWords, r.1.toNat+r.2/8≤Memory.userLimit := by decide +kernel
    exact frame.load (fits (p,bits) h) (away.cells _ h)
  have sep {p bits} (h : (p,bits) ∈ Refill.globalWords) (i : Musl.Stdio.Exit.Slot) :
      Apart child.mem p (bits/8) (StackWords.slot child i) 8 := by
    rw [slotAt addr]
    apply Apart.of_space' frame.space
    exact slots.apartSlot (away.cells _ h _ List.mem_cons_self) (by omega)
  have room := slots.room (a:=child) frame addr (by decide : 4≤6)
  have flag : Readable child.mem ListAdd.need 1 ∧ memLoad child.mem ListAdd.need 8=0 :=
    ⟨frame.readable (same ▸ inv.locks.1),(cell (by decide)).trans inv.locks.2⟩
  have initial : Musl.Stdio.Exit.Initial child [] := by
    refine ⟨⟨frame.readable (same ▸ inv.listHead.1),(cell (by decide)).trans inv.noFiles⟩,by simp,?_,?_,?_⟩
    · intro pre f tail impossible; simp at impossible
    · intro r hr
      have member : r ∈ ([(0x416fc8, Musl.Stdio.stdin), (0x417108, Musl.Stdio.stdin), (0x416fd0, Musl.Stdio.stdout),
          (0x417208, Musl.Stdio.stdout), (0x416fc0, Musl.Stdio.stderr), (0x417008, Musl.Stdio.stderr)] : List (Ptr × Ptr)) := by
        simp only [Musl.Stdio.Exit.refs,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl | rfl <;> decide
      have found := inv.references r member
      exact ⟨frame.readable (same ▸ found.1),(cell (refsWord hr)).trans found.2⟩
    · intro ptr hp i
      change ptr ∈ ([ListAdd.head,0x417108,0x417208,0x417008] : List Ptr) at hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact sep (bits:=64) (by decide) i
  let t := Musl.Stdio.Exit.block 0 Fn.__stdio_exit.b0 a child.mem (.call "exit" 10 (some ⟨64,pc 19⟩)::rs)
  have enter : Thread.enterFn image "__stdio_exit" child.args child.mem (.call "exit" 10 (some ⟨64,pc 19⟩)::rs) = some t := by
    rw [Thread.enterFn_of_func Musl.Stdio.Exit.lookup]; rfl
  change (exitAt 9 _ w m rs).blockStep image = .ofOption (Thread.enterFn image "__stdio_exit" child.args child.mem _) at go
  rw [enter] at go
  refine ⟨child,t,enter,StepsLe.blockAt Llama2c.Exit.func_exit go (by decide +revert),
    ⟨room,flag,fun i => sep (bits:=8) (by decide) i⟩,initial,addr,?_,regs,frame,?_,?_,?_⟩
  · change memLoad child.mem child.rsp 64 = pc 19
    have sp' : child.rsp=word w 4-8 := by change a[4].get 64=_; rw [sp]; rfl
    rw [sp']; exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ hook.slot
  · exact representedAfter (same ▸ inv.staticIn) frame (away.streams _ (.inl rfl))
  · exact representedAfter (same ▸ inv.staticOut) frame (away.streams _ (.inr (.inl rfl)))
  · exact representedAfter (same ▸ inv.staticErr) frame (away.streams _ (.inr (.inr (.inl rfl))))

/-- With an empty heap FILE list the first real close_file call uses stdin.
The result retains its parent registers and exact continuation frame. -/
theorem firstStatic {c : Call} (entry : Musl.Stdio.Exit.Entry c) (initial : Musl.Stdio.Exit.Initial c [])
    (rs : List (Frame KernelData)) :
    ∃ t v inner u, Thread.enterFn image "__stdio_exit" c.args c.mem rs = some t ∧
      Musl.Stdio.Exit.Live c v ∧ Musl.Stdio.Exit.Child c .input v (Musl.Stdio.Exit.locked c) Musl.Stdio.stdin inner ∧
      Thread.enterFn image "close_file" inner.args inner.mem (Musl.Stdio.Exit.frame 6 0x411b3e :: rs) = some u ∧
      StepsLe image 20 t u := by
  obtain ⟨t,v,entered,first,live,ax⟩ := Musl.Stdio.Exit.enter entry rs
  have view := Musl.Stdio.Exit.lockedView c []
  have head := (view.external initial (p:=ListAdd.head) (by decide) initial.head.1).trans initial.head.2
  obtain ⟨w,second,live',bx⟩ := Musl.Stdio.Exit.head live ax (view.readable initial.head.1) head rs
  obtain ⟨z,branch,reg,_⟩ := Musl.Stdio.Exit.cursor (m:=Musl.Stdio.Exit.locked c) live' bx rs
  rw [ite_eq_left (show Musl.Stdio.Exit.headOf []=0 from rfl)] at branch
  have third := StepsLe.blockAt Musl.Stdio.Exit.lookup branch (n:=2) (by decide)
  obtain ⟨inner,u,child,close_,last⟩ := Musl.Stdio.Exit.dispatch .input reg
    (view.ref initial (0x417108,Musl.Stdio.stdin) (by decide)) (view.writable (entry.room.write 2 (by decide))) rs
  exact ⟨t,z,inner,u,entered,reg,child,close_,((first.trans second).trans third).trans last⟩

theorem stdinEntry {c v inner} (entry : Musl.Stdio.Exit.Entry c)
    (input : Musl.Stdio.Exit.Child c .input v (Musl.Stdio.Exit.locked c) Musl.Stdio.stdin inner)
    (rep : FileRep c.mem Musl.Stdio.stdin .stdin) (injective : AllInjective c.mem)
    (apart : StackApart c.mem [] (Musl.Stdio.Exit.scratch c)) : Cleanup.StdinClose.Entry inner := by
  have fr : Musl.Stdio.Exit.Scratch c inner.mem := by
    rw [input.store]; exact Musl.Stdio.Exit.scratchStore entry.room (Musl.Stdio.Exit.scratchLocked c entry.room) (i:=2) (by decide) _
  have viewed := representedAfter rep fr (apart.streams _ (.inl rfl))
  have file : FileRep inner.mem (ExitFile.fp inner) .stdin := by rw [show ExitFile.fp inner = Musl.Stdio.stdin from input.arg]; exact viewed
  have inj := AllInjective.of_space fr.space injective
  have access : FileAccess inner.mem (ExitFile.fp inner) :=
    ⟨file.readable,file.writable,fun x y _ _ => inj x y trivial trivial⟩
  have addr := Musl.Stdio.Exit.childSave input.sp
  have object := apart.streams Musl.Stdio.stdin (.inl rfl) _
    (List.mem_map.mpr ⟨(3 : Musl.Stdio.Exit.Slot),by decide,rfl⟩)
  have tag : inner.ret = Musl.Stdio.Exit.Site.input.pc := by
    unfold Call.ret; rw [input.sp,input.store]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _
      ((Musl.Stdio.Exit.lockFrame c).writable (entry.room.write 2 (by decide)))
  refine ⟨⟨access,file.nonnull,file.lock,addr ▸ fr.writable (entry.room.write 3 (by decide)),?_⟩,file,
    ⟨input.sp ▸ fr.readable (entry.room.read 2),by rw [tag]; decide⟩,
    addr ▸ fr.readable (entry.room.read 3),?_⟩
  · rw [addr,show ExitFile.fp inner=Musl.Stdio.stdin from input.arg]; exact Apart.of_space' fr.space object.symm
  · rw [addr,input.sp]; exact Apart.of_space' fr.space (entry.room.apart 2 3 (by decide))

/-- At the actual exit cut, the hooks and empty heap-list branch lead to the
stdin close_file activation. Its return frame names the following stdout visit. -/
theorem inputAtCut {l : Launch} {s : KernelState} (here : Here Concrete.carry l .exit s) :
    ∃ (t : Thread KernelData) (c : ExitCall) (child : Call) (v : Regs) (inner : Call) (u : Thread KernelData),
      Agrees instrs.lifting (launchThread image s l.tid (some t)) ∧
      Running (launchThread image s l.tid (some t)) l.tid t ∧ HookAdmission s c ∧
      Musl.Stdio.Exit.Entry child ∧ Musl.Stdio.Exit.Initial child [] ∧ child.rsp=c.rsp-16 ∧
      Musl.Stdio.Exit.Live child v ∧ Musl.Stdio.Exit.Child child .input v (Musl.Stdio.Exit.locked child) Musl.Stdio.stdin inner ∧
      Cleanup.StdinClose.Entry inner ∧ Thread.enterFn image "close_file" inner.args inner.mem
        [Musl.Stdio.Exit.frame 6 0x411b3e,.call "exit" 10 (some ⟨64,pc 19⟩)] = some u ∧
      StepsLe image 76 t u := by
  obtain ⟨tcall,t,w,m,site,ag,runs,_,hooks,hook⟩ := hooksAtCut here
  obtain ⟨ds,H,_,rfl,cut⟩ := here.2.1
  obtain ⟨child,a,en,call,entry,initial,addr,_,_,frame,rep,_,_⟩ := stdioEntry cut.files site.mem.symm site.geometry site.slots site.apart hook []
  obtain ⟨start,v,inner,u,start_,live,input,enter_,path⟩ := firstStatic entry initial _
  obtain rfl := Option.some.inj (en.symm.trans start_)
  have res : Cleanup.Resources l _ _ := cut.extra
  have inj : AllInjective tcall.mem := site.mem ▸ res.window.injective
  have close_ := stdinEntry entry input rep (AllInjective.of_space frame.space inj)
    (site.slots.scratchApart addr frame (site.geometry.writesApart site.slots site.apart))
  exact ⟨t,tcall,child,v,inner,u,ag,runs,site,entry,initial,addr,live,input,close_,enter_,(hooks.trans call).trans path⟩

end ProvableZdr.Llama2c.Main.Exit
