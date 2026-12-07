import ProvableZdr.Llama2c.Musl.Stdio.ExitStreams

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- Follow exactly the remaining next links. Each iteration contributes one
close_file history, even if its writer takes more than one syscall. -/
theorem walk {K : Knows} {L : Lifting image K} {tid} {α : Type} (obs : KernelState → Decision → List α)
    (base : List α) (s : List (Frame KernelData)) (a : Context) (h : Ready a) (todo : List OpenFileSlot)
    (pre : List OpenFileSlot) (order : a.files=pre++todo) {v m rs}
    (past : Visits a.caller (nodes pre) m rs) (view : View a.caller a.files m) (r : Live a.caller v)
    (bx : word v 3=headOf todo) (tasks : CallsTaskEntry m tid) :
    CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs base) (359+122*todo.length) (base++callsObserved obs rs)
      (block 4 Fn.__stdio_exit.b4 v m s) := by
  induction todo generalizing pre v m rs with
  | nil =>
    obtain ⟨w,branch,reg,_⟩ := cursor (m:=m) r bx s
    change word v 3=0 at bx
    rw [ite_eq_left (show headOf []=0 from rfl)] at branch
    have eq : a.files=pre := by simpa using order
    have tail_ := statics (L:=L) obs base s a h (eq ▸ past) view reg tasks
    obtain ⟨j,cap,path⟩ := StepsLe.blockAt lookup branch (n:=2) (by decide)
    exact (CallsInvariant.steps (fun loc => loc "__stdio_exit" _ 4 _ lookup rfl) path tail_).mono (by simp <;> omega)
  | cons f rest ih =>
    have member : f∈a.files := by rw [order]; exact List.mem_append_right _ (List.mem_cons_self ..)
    obtain ⟨nonnull,read⟩ := h.initial.next f member
    obtain ⟨w,branch,reg,ptr⟩ := cursor (m:=m) r bx s
    change headOf (f::rest)≠0 at nonnull
    rw [ite_eq_right nonnull] at branch
    have inner : CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs base) (119+(1+(359+122*rest.length)))
        (base++callsObserved obs rs) (block 2 Fn.__stdio_exit.b2 w m s) := by
      have after_ : agenda a.files=nodes pre++(.node,f.ptr)::(nodes rest++[(.input,Stdio.stdin),(.output,Stdio.stdout)]) := by
        simp [agenda,order,nodes,List.map_append,List.append_assoc]
      apply visit (i:=.node) obs base s a h past after_ view reg ptr tasks
      intro o more visited lay reg' same task
      have cellMember : f.ptr+112∈externalCells a.files := List.mem_append_right _ (List.mem_map.mpr ⟨f,member,rfl⟩)
      have next : field o.store f.ptr 112 64=headOf rest := (lay.external h.initial cellMember read).trans (h.initial.chain pre f rest order)
      obtain ⟨u,⟨j,cost,path⟩,live,follow⟩ := advance reg' (same.trans ptr) (lay.readable read) next s
      have visits : Visits a.caller (nodes (pre++[f])) o.store (rs++more) := by simpa [nodes] using visited
      have tail_ := ih (pre++[f]) (by simpa [List.append_assoc] using order) visits lay live follow task
      exact (CallsInvariant.steps (fun loc => loc "__stdio_exit" _ 3 _ lookup rfl) path tail_).mono (by omega)
    obtain ⟨j,cost,path⟩ := StepsLe.blockAt lookup branch (n:=2) (by decide)
    exact (CallsInvariant.steps (fun loc => loc "__stdio_exit" _ 4 _ lookup rfl) path inner).mono (by simp [List.length_cons] <;> omega)

end ProvableZdr.Llama2c.Musl.Stdio.Exit
