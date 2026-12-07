import ProvableZdr.Llama2c.Musl.Stdio.ExitClean
import ProvableZdr.Llama2c.Musl.Stdio.ExitKeep
import ProvableZdr.Llama2c.Musl.Stdio.WriterHeadroom
import ProvableZdr.Llama2c.Musl.Stdio.WriteInvKernel

/-!
# `__stdio_exit` with pending stdout

Normal shutdown may find bytes in stdout's write window. musl's exit walk then calls
`close_file(stdout)` in its pending mode: the installed writer (`__stdout_write` on first use,
`__stdio_write` afterwards) is called with zero new bytes. Every other represented FILE is drained
and every FILE consumed, so the rest of the walk only writes its stack scratch.

`pendingSpec` gives, for every writer return (success, partial write or error), the delivered-byte
bound `written s m ≤ written s k ≤ outputUsed s m` against the entry store `m`, the kernel's exit
readiness (`ExitKeep`), the address space and the unarmed timers.
-/

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem WriteRequest.Post.grows {a o rs s tty} (post : WriteRequest.Post a o rs) (target : a.tty=s.pty)
    (entry : a.caller.mem.tty? s.pty=some tty) : written s a.caller.mem≤written s o.store := by
  have out := post.kernel.2.2 tty (target ▸ entry)
  rw [target] at out
  rcases out with same|appended
  · unfold written; rw [same,entry]; exact Nat.le_refl _
  · unfold written; rw [appended,entry]; simp only [Option.map_some,Option.getD_some,List.length_append]; omega

theorem StdoutWrite.Post.grows {a o rs s fs tty} (post : StdoutWrite.Post a o rs) (r : StdoutWrite.Ready a)
    (g : StdoutWrite.Persistent a s fs) (found : a.caller.mem.tty? s.pty=some tty) :
    written s a.caller.mem≤written s o.store := by
  obtain ⟨_,before,_,tid,raw,k,m,inner,mid,_,_,_,io,sub,body,_,store⟩ := post
  have ttys := (sub.kernel io r.window).2.2
  have writtenEq : written s inner.mem=written s a.caller.mem := by unfold written KernelData.tty?; rw [ttys]
  have tty : inner.mem.tty? s.pty=some tty := by unfold KernelData.tty?; rw [ttys]; exact found
  have up := body.grows (g.regular _ _ _ _ _ io _ sub).tty tty
  change written s inner.mem≤written s mid.store at up
  rw [store]; omega

theorem WriterCase.grows {first a s H fs phase o rs} (r : WriterCase.ready first a) (p : WriterCase.post first a o rs)
    (g : WriterCase.Persistent first a s fs) (inv : StdioInv s (FileHeap.owns H) fs phase (WriterCase.caller first a).mem) :
    written s (WriterCase.caller first a).mem≤written s o.store := by
  obtain ⟨tty,found,_⟩ := inv.queue
  cases first with
  | false => exact WriteRequest.Post.grows p (show WriteRequest.Persistent _ _ _ from g).tty found
  | true => exact StdoutWrite.Post.grows p r g found

namespace Exit
open StackWords

theorem readableOfSpace {k m : KernelData} (hs : Memory.space m=Memory.space k) {p n} (h : Readable k p n) : Readable m p n :=
  ⟨h.1,Accessible.of_space' hs h.2⟩

theorem writableOfSpace {k m : KernelData} (hs : Memory.space m=Memory.space k) {p n} (h : Writable code k p n) :
    Writable code m p n :=
  ⟨h.1,Accessible.of_space' hs h.2.1,fun x hx => Apart.of_space' hs (h.2.2 x hx)⟩

/-- What the dirty stdout visit needs from the installed writer at the actual `close_file(stdout)`
call `c`: its readiness, its footprint away from `close_file`'s saved words, stdout's input
cursors, the walk's cells and stderr's fields, and its persistent stdio facts. -/
structure StdoutLayout (a : CleanContext) (c : Call) (first : Bool) : Prop where
  callback : ∀ v inner, ExitFile.Live c v → ExitFile.WriterChild c v (ExitFile.pushed c) inner →
    ∃ x : WriterCase.Activation first, WriterCase.caller first x=inner ∧ WriterCase.ready first x
  saved : ∀ v x, ExitFile.Live c v → ExitFile.WriterChild c v (ExitFile.pushed c) (WriterCase.caller first x) →
    ∀ i : Fin 3, i.val≤1 → WriterCase.Away first x (slot c i) 8
  cursors : ∀ v x, ExitFile.Live c v → ExitFile.WriterChild c v (ExitFile.pushed c) (WriterCase.caller first x) →
    ∀ off∈[8,16], WriterCase.PreciseAway first x (ExitFile.fp c+BitVec.ofNat 64 off) 8
  persistent : ExitFile.WriterRoom c a.session a.files (.pending first)
  cells : ∀ v x, ExitFile.Live c v → ExitFile.WriterChild c v (ExitFile.pushed c) (WriterCase.caller first x) →
    ∀ ptr∈cells a.caller a.files, WriterCase.PreciseAway first x ptr 8
  stderr : ∀ v x, ExitFile.Live c v → ExitFile.WriterChild c v (ExitFile.pushed c) (WriterCase.caller first x) →
    ∀ off∈[8,16,40,56], WriterCase.PreciseAway first x (Stdio.stderr+BitVec.ofNat 64 off) 8
  lock : ∀ v x, ExitFile.Live c v → ExitFile.WriterChild c v (ExitFile.pushed c) (WriterCase.caller first x) →
    WriterCase.PreciseAway first x (Stdio.stderr+BitVec.ofNat 64 140) 4

/-- The pending-stdout entry. As `CleanEntry`, except that stdout need not be drained; at the
stdout visit (any store the walk can reach, `Scratch`) a dirty stdout names an installed writer
and gives its layout. -/
structure PendingEntry (a : CleanContext) : Prop where
  invariant : a.inv a.caller.mem
  room : StackWords.Room 4 a.caller
  away : StackApart a.caller.mem a.files (scratch a.caller)
  windows : ∀ p, Represented a.files p → FileAccess a.caller.mem p ∧ ExitFile.consumed a.caller.mem p ∧
    (p≠Stdio.stdout → ExitFile.drained a.caller.mem p)
  enter : Entry a.caller
  apart : ∀ ptr∈externalCells a.files, ∀ i : Slot, Apart a.caller.mem ptr 8 (slot a.caller i) 8
  ret : a.caller.Returnable
  unarmed : NoArmedTimer a.caller.mem
  installed : ∀ m v c, Scratch a.caller m → Live a.caller v → Child a.caller .output v m Stdio.stdout c →
    ¬ExitFile.drained c.mem Stdio.stdout → ∃ first, field c.mem (ExitFile.fp c) 72 64=link (WriterCase.name first)
  writer : ∀ m v c first, Scratch a.caller m → Live a.caller v → Child a.caller .output v m Stdio.stdout c →
    ¬ExitFile.drained c.mem Stdio.stdout → field c.mem (ExitFile.fp c) 72 64=link (WriterCase.name first) → StdoutLayout a c first

/-- A drained entry is a pending entry. -/
theorem CleanEntry.pending {a : CleanContext} (h : CleanEntry a) : PendingEntry a := by
  refine ⟨h.invariant,h.drained.room,h.drained.away,fun p rep => ?_,h.enter,h.apart,h.ret,h.unarmed,?_,?_⟩
  · obtain ⟨acc,dr,cons⟩ := h.drained.windows p rep; exact ⟨acc,cons,fun _ => dr⟩
  · intro m v c fr _ child dirty
    exact absurd (h.drained.fields (p:=Stdio.stdout) (.inr (.inl rfl)) (child.scratch h.drained fr)).1 dirty
  · intro m v c first fr _ child dirty
    exact absurd (h.drained.fields (p:=Stdio.stdout) (.inr (.inl rfl)) (child.scratch h.drained fr)).1 dirty

section
variable {a : CleanContext}

theorem PendingEntry.fieldAt {p m} (h : PendingEntry a) (rep : Represented a.files p) (fr : Scratch a.caller m)
    (off bits : Nat) (hi : off+bits/8≤fileBytes) (lo : 0<bits/8) : field m p off bits=field a.caller.mem p off bits := by
  obtain ⟨file,_⟩ := h.windows p rep
  apply fr.load (file.readAt off _ hi lo).1
  intro w hw; exact (file.apartFrame (h.away.streams p rep w hw).symm off _ hi lo).symm

theorem PendingEntry.drainedAt {p m} (h : PendingEntry a) (rep : Represented a.files p) (fr : Scratch a.caller m) :
    ExitFile.drained m p ↔ ExitFile.drained a.caller.mem p := by
  unfold ExitFile.drained
  rw [h.fieldAt rep fr 40 64 (by decide) (by decide),h.fieldAt rep fr 56 64 (by decide) (by decide)]

theorem PendingEntry.consumedAt {p m} (h : PendingEntry a) (rep : Represented a.files p) (fr : Scratch a.caller m) :
    ExitFile.consumed m p := by
  unfold ExitFile.consumed
  rw [h.fieldAt rep fr 8 64 (by decide) (by decide),h.fieldAt rep fr 16 64 (by decide) (by decide)]
  exact (h.windows p rep).2.1

theorem PendingEntry.lockAt {p m} (h : PendingEntry a) (rep : Represented a.files p) (fr : Scratch a.caller m) :
    field m p 140 32= -1 := by
  rw [h.fieldAt rep fr 140 32 (by decide) (by decide)]
  obtain ⟨_,file⟩ := representedFile h.invariant rep
  exact file.lock

/-- Every FILE the walk visits before stdout is drained and consumed. -/
def Settled (a : CleanContext) (p : Ptr) : Prop := ExitFile.drained a.caller.mem p ∧ ExitFile.consumed a.caller.mem p

theorem PendingEntry.settled (h : PendingEntry a) {j} (mem : j∈agenda a.files) (out : j.1≠.output) :
    Represented a.files j.2 ∧ Settled a j.2 := by
  refine ⟨representedAgenda mem,?_⟩
  rcases List.mem_append.mp mem with node|stream
  · obtain ⟨f,member,rfl⟩ := List.mem_map.mp node
    obtain ⟨kind,_,file,_⟩ := h.invariant.heapFiles f member
    refine ⟨file.noPendingWrite ?_ ?_,(h.windows _ (.inr (.inr (.inr ⟨f,member,rfl⟩)))).2.1⟩ <;>
      rcases kind with k|k <;> simp [k]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at stream
    rcases stream with rfl|rfl
    · exact ⟨h.invariant.staticIn.noPendingWrite (by decide) (by decide),(h.windows _ (.inl rfl)).2.1⟩
    · exact absurd rfl out

theorem agendaSplit (files : List OpenFileSlot) :
    agenda files=(nodes files++[(.input,Stdio.stdin)])++[(.output,Stdio.stdout)] := by
  simp [agenda]

theorem beforeOutput {files : List OpenFileSlot} : ∀ j∈nodes files++[(.input,Stdio.stdin)], j.1≠Site.output := by
  intro j mem
  rcases List.mem_append.mp mem with node|stdin_
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp node; simp
  · obtain rfl := List.mem_singleton.mp stdin_; simp

/-- A strict prefix of the agenda has no output visit. -/
theorem prefixNoOutput {files : List OpenFileSlot} {done x rest} (order : agenda files=done++x::rest) :
    ∀ j∈done, j∈agenda files ∧ j.1≠.output := by
  intro j mem
  refine ⟨order ▸ List.mem_append_left _ mem,?_⟩
  rw [agendaSplit] at order
  apply beforeOutput j
  rcases List.eq_nil_or_concat rest with rfl|⟨r,z,rfl⟩
  · have := (List.append_inj' order.symm rfl).1
    exact this ▸ mem
  · have eq : (nodes files++[(.input,Stdio.stdin)])++[(.output,Stdio.stdout)]=(done++x::r)++[z] := by
      rw [order]; simp
    have := (List.append_inj' eq rfl).1
    rw [this]; exact List.mem_append_left _ mem

theorem visitsSettled {done m rs} (h : PendingEntry a) (past : Visits a.caller done m rs)
    (all : ∀ j∈done, Represented a.files j.2 ∧ Settled a j.2) : Scratch a.caller m ∧ rs=[] := by
  induction past with
  | start => exact ⟨scratchLocked _ h.room,rfl⟩
  | @call done m rs v i p inner mode o more previous _ _ child ready _ out ih =>
    obtain ⟨fr,history⟩ := ih (fun j mem => all j (List.mem_append_left _ mem))
    have mid : Scratch a.caller inner.mem := by rw [child.store]; exact scratchStore h.room fr (i:=2) (by decide) _
    obtain ⟨rep,dr,_⟩ := all (i,p) (List.mem_append_right _ (List.mem_singleton_self _))
    have win : ExitFile.drained inner.mem p := (h.drainedAt rep mid).mpr dr
    have file : ExitFile.fp inner=p := child.arg
    cases mode with
    | pending first => exact False.elim (ready.dirty (file ▸ win))
    | drained =>
      obtain ⟨events,store⟩ := out
      refine ⟨?_,by simp [events,history]⟩
      rw [store,ExitFile.pushed,childSave child.sp]
      exact scratchStore h.room mid (i:=3) (by decide) _

/-- The final visit of the agenda is the stdout one. -/
theorem visitsLast {m rs} (past : Visits a.caller (agenda a.files) m rs) :
    ∃ m0 rs0 v inner mode o more, Visits a.caller (nodes a.files++[(.input,Stdio.stdin)]) m0 rs0 ∧ Live a.caller v ∧
      Child a.caller .output v m0 Stdio.stdout inner ∧ ExitFile.Ready inner mode ∧ inner.Returns o ∧
      ExitFile.Result inner o more mode ∧ m=o.store ∧ rs=rs0++more := by
  generalize e : agenda a.files=L at past
  cases past with
  | start => simp [agenda] at e
  | @call done m0 rs0 v i p inner mode o more previous live _ child ready ret out =>
    rw [agendaSplit] at e
    obtain ⟨d,last⟩ := List.append_inj' e.symm rfl
    simp only [List.cons.injEq,Prod.mk.injEq,and_true] at last
    obtain ⟨rfl,rfl⟩ := last
    subst d
    exact ⟨m0,rs0,v,inner,mode,o,more,previous,live,child,ready,ret,out,rfl,rfl⟩

/-- The walk's facts after stdout's visit. -/
structure Settle (a : CleanContext) (m : KernelData) : Prop where
  space : Memory.space m=Memory.space a.caller.mem
  unarmed : NoArmedTimer m
  errDrained : ExitFile.drained m Stdio.stderr
  errConsumed : ExitFile.consumed m Stdio.stderr
  errLock : field m Stdio.stderr 140 32= -1
  low : written a.session a.caller.mem≤written a.session m
  used : outputUsed a.session m≤outputUsed a.session a.caller.mem
  keep : ExitKeep a.caller.mem m

theorem errRep : Represented a.files Stdio.stderr := .inr (.inr (.inl rfl))
theorem outRep : Represented a.files Stdio.stdout := .inr (.inl rfl)

theorem PendingEntry.errSettled (h : PendingEntry a) : Settled a Stdio.stderr :=
  ⟨(h.windows _ errRep).2.2 (by decide),(h.windows _ errRep).2.1⟩

theorem Settle.of_scratch {m} (h : PendingEntry a) (fr : Scratch a.caller m) : Settle a m := by
  obtain ⟨b,eq⟩ := fr.eq
  have writtenEq : written a.session m=written a.session a.caller.mem := by rw [eq]; rfl
  have out := KeptBytes.pending fr h.invariant.staticOut (h.away.streams _ outRep)
  have err := KeptBytes.pending fr h.invariant.staticErr (h.away.streams _ errRep)
  refine ⟨fr.space,by rw [eq]; exact h.unarmed,(h.drainedAt errRep fr).mpr h.errSettled.1,h.consumedAt errRep fr,
    h.lockAt errRep fr,by omega,?_,ExitKeep.of_kept fr⟩
  unfold outputUsed; omega

theorem slotFour {c : Call} {inner : Call} (sp : inner.rsp=childSlot c) : ExitFile.childSlot inner=slot c (4 : Slot) := by
  unfold ExitFile.childSlot; rw [sp]; unfold childSlot slot; dsimp; bv_omega

theorem settleWriter {c first v x o rs} (h : PendingEntry a) (L : StdoutLayout a c first) (live : ExitFile.Live c v)
    (child : ExitFile.WriterChild c v (ExitFile.pushed c) (WriterCase.caller first x)) (ready : WriterCase.ready first x)
    (post : WriterCase.post first x o rs) (fr : Scratch a.caller (WriterCase.caller first x).mem) : Settle a o.store := by
  have base := Settle.of_scratch h fr
  have keep := WriterCase.preciseLoad ready post
  have g := L.persistent v x live child ready
  have inv := h.invariant.afterStack fr h.away
  have cost := WriterCase.cost ready post g inv
  rw [child.count] at cost
  have grows := WriterCase.grows ready post g inv
  have errField (off : Nat) (mem : off∈[8,16,40,56]) : field o.store Stdio.stderr off 64=
      field (WriterCase.caller first x).mem Stdio.stderr off 64 :=
    keep.2 _ 64 (by simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl|rfl|rfl|rfl <;> decide)
      (L.stderr v x live child off mem)
  have lockField : field o.store Stdio.stderr 140 32=field (WriterCase.caller first x).mem Stdio.stderr 140 32 :=
    keep.2 _ 32 (by decide) (L.lock v x live child)
  refine ⟨keep.1.trans base.space,(WriterCase.postReturn ready post).2.2,?_,?_,lockField.trans base.errLock,
    Nat.le_trans base.low grows,?_,base.keep.trans (WriterCase.exitKeep post)⟩
  · have d := base.errDrained; unfold ExitFile.drained at d ⊢
    rw [errField 40 (by decide),errField 56 (by decide)]; exact d
  · have d := base.errConsumed; unfold ExitFile.consumed at d ⊢
    rw [errField 8 (by decide),errField 16 (by decide)]; exact d
  · have := base.used; rw [show (0 : BitVec 64).toNat=0 from rfl] at cost; omega

/-- The stdout visit, drained or dirty, ends in a `Settle` store. -/
theorem outputVisit {m0 v c mode o more} (h : PendingEntry a) (fr : Scratch a.caller m0) (live : Live a.caller v)
    (child : Child a.caller .output v m0 Stdio.stdout c) (ready : ExitFile.Ready c mode)
    (out : ExitFile.Result c o more mode) : Settle a o.store := by
  have mid : Scratch a.caller c.mem := by rw [child.store]; exact scratchStore h.room fr (i:=2) (by decide) _
  have pushedScratch : Scratch a.caller (ExitFile.pushed c) := by
    unfold ExitFile.pushed; rw [childSave child.sp]; exact scratchStore h.room mid (i:=3) (by decide) _
  cases mode with
  | drained =>
    obtain ⟨_,store⟩ := out
    rw [store]; exact Settle.of_scratch h pushedScratch
  | pending first =>
    obtain ⟨_,v',x,mid',live',wchild,wready,wpost,store⟩ := out
    have file : ExitFile.fp c=Stdio.stdout := child.arg
    have L := h.writer m0 v c first fr live child (by rw [← file]; exact ready.dirty) ready.target
    have wfr : Scratch a.caller (WriterCase.caller first x).mem := by
      rw [wchild.memory,slotFour child.sp]; exact scratchStore h.room pushedScratch (i:=4) (by decide) _
    rw [store]; exact settleWriter h L live' wchild wready wpost wfr

end

section
variable {a : CleanContext}

theorem PendingEntry.fileRoom {p inner} (h : PendingEntry a) (pfile : ExitFile.fp inner=p) (rep : Represented a.files p)
    (space : Memory.space inner.mem=Memory.space a.caller.mem)
    (i : Slot) (member : i∈([1,2,3,4] : List Slot)) (addr : inner.rsp-8=slot a.caller i)
    (lock : field inner.mem p 140 32= -1) : ExitFile.Room inner := by
  have acc := WriteRequest.fileAccessOfSpace (h.windows p rep).1 space
  have obj := Apart.of_space' space (h.away.streams p rep _ (List.mem_map.mpr ⟨i,member,rfl⟩)).symm
  obtain ⟨kind,file⟩ := representedFile h.invariant rep
  have sub : i≠0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member; rcases member with rfl|rfl|rfl|rfl <;> decide
  exact ⟨pfile ▸ acc,pfile ▸ file.nonnull,pfile ▸ lock,addr ▸ writableOfSpace space (h.room.write i sub),
    by rw [addr,pfile]; exact obj⟩

theorem PendingEntry.empty {p inner} (h : PendingEntry a) (pfile : ExitFile.fp inner=p) (rep : Represented a.files p)
    (space : Memory.space inner.mem=Memory.space a.caller.mem) (ret : inner.Returnable)
    (i : Slot) (member : i∈([1,2,3,4] : List Slot)) (addr : inner.rsp-8=slot a.caller i)
    (apart : Apart inner.mem inner.rsp 8 (inner.rsp-8) 8)
    (lock : field inner.mem p 140 32= -1) (dr : ExitFile.drained inner.mem p) (cons : ExitFile.consumed inner.mem p) :
    ExitFile.EmptyRoom inner :=
  ⟨h.fileRoom pfile rep space i member addr lock,ret,addr ▸ readableOfSpace space (h.room.read i),apart,pfile ▸ dr,pfile ▸ cons⟩

theorem childRoom {c inner : Call} (room : StackWords.Room 4 c) (sp : inner.rsp=childSlot c)
    (space : Memory.space inner.mem=Memory.space c.mem) : StackWords.Room 2 inner := by
  have shift (i : Fin 3) : slot inner i=slot c (⟨i.val+2,by omega⟩ : Slot) := by
    rcases i with ⟨_|_|_|n,hi⟩
    all_goals first | omega | (unfold slot; rw [sp]; unfold childSlot slot; dsimp; bv_omega)
  refine ⟨fun i => ?_,fun i ne => ?_,fun i j ne => ?_⟩
  · rw [shift]; exact readableOfSpace space (room.read _)
  · rw [shift]; exact writableOfSpace space (room.write _ (by intro e; have h := congrArg Fin.val e; change i.val+2=0 at h; omega))
  · rw [shift,shift]; exact Apart.of_space' space (room.apart _ _ (by intro e; apply ne; apply Fin.ext; have h := congrArg Fin.val e; change i.val+2=j.val+2 at h; omega))

/-- All visits end in a `Settle` store. -/
theorem settleAll {m rs} (h : PendingEntry a) (past : Visits a.caller (agenda a.files) m rs) : Settle a m := by
  obtain ⟨m0,rs0,v,c,mode,o,more,previous,live,child,ready,_,out,rfl,rfl⟩ := visitsLast past
  have fr := (visitsSettled h previous (fun j jm => h.settled (by rw [agendaSplit]; exact List.mem_append_left _ jm)
    (beforeOutput j jm))).1
  exact outputVisit h fr live child ready out

/-- **Every reached callback of the exit walk is ready** at a pending-stdout entry. -/
theorem readyPending (h : PendingEntry a) : Ready a.toContext := by
  have init := initialOfInv h.invariant h.apart
  refine ⟨h.enter,init,h.invariant.two,?_,?_⟩
  · intro done m rs past i p rest order v inner reg arg child
    have prior := visitsSettled h past (fun j mem => let q := prefixNoOutput order j mem; h.settled q.1 q.2)
    have jmem : (i,p)∈agenda a.files := order ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have rep : Represented a.files p := representedAgenda jmem
    have mid : Scratch a.caller inner.mem := by rw [child.store]; exact scratchStore h.room prior.1 (i:=2) (by decide) _
    have last : inner.ret=i.pc := by
      unfold Call.ret; rw [child.sp,child.store]
      exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (prior.1.writable (h.room.write 2 (by decide)))
    have ok : inner.Returnable := ⟨child.sp ▸ mid.readable (h.room.read 2),by rw [last]; cases i <;> decide⟩
    have addr := childSave child.sp
    have apart : Apart inner.mem inner.rsp 8 (inner.rsp-8) 8 := by
      rw [addr,child.sp]; exact Apart.of_space' mid.space (h.room.apart 2 3 (by decide))
    have protectAt (k : Slot) (hk : k=3 ∨ k=4) (ptr) (member : ptr∈cells a.caller a.files) :
        Apart inner.mem ptr 8 (slot a.caller k) 8 := by
      apply Apart.of_space' mid.space
      rcases List.mem_append.mp member with stack|outside
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at stack
        rcases stack with rfl|rfl
        · simpa [slot] using h.room.apart 0 k (by rcases hk with rfl|rfl <;> decide)
        · exact h.room.apart 1 k (by rcases hk with rfl|rfl <;> decide)
      · exact init.apart _ outside k
    have file : ExitFile.fp inner=p := child.arg
    have unarmed : NoArmedTimer inner.mem := by obtain ⟨_,eq⟩ := mid.eq; rw [eq]; exact h.unarmed
    have drainedCase (dr : ExitFile.drained inner.mem p) :
        ∃ mode, ExitFile.Ready inner mode ∧ ∀ ptr∈cells a.caller a.files, ExitFile.Protects inner mode ptr :=
      ⟨.drained,⟨h.empty file rep mid.space ok 3 (by decide) addr apart (h.lockAt rep mid) dr (h.consumedAt rep mid),unarmed⟩,
        fun ptr mem => ⟨addr ▸ protectAt 3 (.inl rfl) ptr mem,trivial⟩⟩
    by_cases isOut : i=.output
    · subst isOut
      have pout : p=Stdio.stdout := by
        simp [agenda,nodes] at jmem; exact jmem
      subst pout
      by_cases dr : ExitFile.drained inner.mem Stdio.stdout
      · exact drainedCase dr
      · obtain ⟨first,target⟩ := h.installed m v inner prior.1 reg child dr
        have L := h.writer m v inner first prior.1 reg child dr target
        have four := slotFour child.sp
        refine ⟨.pending first,⟨h.fileRoom file rep mid.space 3 (by decide) addr (h.lockAt rep mid),ok,
          childRoom h.room child.sp mid.space,?_,file ▸ dr,file ▸ h.consumedAt rep mid,target,L.callback,L.saved,L.cursors⟩,
          fun ptr mem => ⟨addr ▸ protectAt 3 (.inl rfl) ptr mem,four ▸ protectAt 4 (.inr rfl) ptr mem,
            fun v x l c => L.cells v x l c ptr mem⟩⟩
        rw [four,file]
        exact Apart.of_space' mid.space (h.away.streams _ outRep _ (List.mem_map.mpr ⟨4,by decide,rfl⟩)).symm
    · exact drainedCase ((h.drainedAt rep mid).mpr (h.settled jmem isOut).2.1)
  · intro m rs past inner tail_ mem
    have S := mem ▸ settleAll h past
    have ok : inner.Returnable := ⟨tail_.sp ▸ readableOfSpace S.space h.ret.1,tail_.ret ▸ h.ret.2⟩
    have addr : inner.rsp-8=slot a.caller (1 : Slot) := by rw [tail_.sp]; rfl
    have apart : Apart inner.mem inner.rsp 8 (inner.rsp-8) 8 := by
      rw [addr,tail_.sp]; simpa [slot] using Apart.of_space' S.space (h.room.apart 0 1 (by decide))
    exact ⟨.drained,h.empty tail_.arg errRep S.space ok 1 (by decide) addr apart S.errLock S.errDrained S.errConsumed,S.unarmed⟩

end

/-- **`__stdio_exit` with pending stdout.** Every return keeps the timers unarmed, the address
space and exit readiness, and delivers between none and all of the entry's pending output. -/
def pendingExitSpec : CallsSpec true where
  Ctx := CleanContext
  pre a v m := a.caller.Holds v m ∧ PendingEntry a
  post a o _ := a.caller.Returns o ∧ NoArmedTimer o.store ∧ Memory.space o.store=Memory.space a.caller.mem ∧
    written a.session a.caller.mem≤written a.session o.store ∧
    written a.session o.store≤outputUsed a.session a.caller.mem ∧ ExitKeep a.caller.mem o.store

theorem pendingFinal {a : CleanContext} {o rs} (h : PendingEntry a) (post : spec.post a.toContext o rs) :
    pendingExitSpec.post a o rs := by
  obtain ⟨ret,m,seen,inner,mode,final_,past,tail_,mem,ready,out,rfl⟩ := post
  have S := mem ▸ settleAll h past
  have file : ExitFile.fp inner=Stdio.stderr := tail_.arg
  cases mode with
  | pending first => exact False.elim (ready.dirty (file ▸ S.errDrained))
  | drained =>
    obtain ⟨_,store⟩ := out
    have fr : KeptBytes inner.mem o.store [(inner.rsp-8,8)] := store ▸ ExitFile.pushFrame inner
    obtain ⟨b,eq⟩ := fr.eq
    have writtenEq : written a.session o.store=written a.session inner.mem := by rw [eq]; rfl
    refine ⟨ret,by rw [eq]; exact S.unarmed,fr.space.trans S.space,writtenEq ▸ S.low,?_,S.keep.trans (ExitKeep.of_kept fr)⟩
    have := S.used; unfold outputUsed at this ⊢; omega

theorem pendingBudget (limit : Nat) : CallsBudgetAt image "__stdio_exit" pendingExitSpec limit 619 := by
  intro a v m bound pre s
  obtain ⟨holds,h⟩ := pre
  obtain ⟨t,ent,game⟩ := budget limit a.toContext v m bound ⟨holds,readyPending h⟩ s
  refine ⟨t,ent,?_⟩
  intro K L tid cur alone α obs base
  apply Calls.mapEnd (game K L tid cur alone α obs base)
  rintro events u ((⟨F,o,rs,fun_,last,stk,out,post,log⟩ | ⟨_,_,no,_⟩) | ⟨_,_,no,_⟩)
  · exact CallsEnd.of_returnThread ⟨F,fun_,last,stk,out⟩ (pendingFinal h post) log
  · exact no.elim
  · exact no.elim

theorem pendingContract : SatisfiesCalls image "__stdio_exit" pendingExitSpec := fun lim => ⟨619,pendingBudget lim⟩

end Exit
end ProvableZdr.Llama2c.Musl.Stdio
