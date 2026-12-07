import ProvableZdr.Llama2c.Musl.Stdio.PipeInv
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderLinks
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointStaticWindows

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Mallocng Composition Calls

private abbrev dataRange : Range := (BitVec.ofNat 64 dataBase,dataLen)

private theorem keptPipes {m k W} (fr : KeptBytes m k W) : k.pipes=m.pipes := by
  obtain ⟨_,rfl⟩ := fr.eq; rfl

private theorem timerPipes {m k} (elapsed : TimersExpired m k) : k.pipes=m.pipes := by
  induction elapsed with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem callbackPipes {a : ReadFile.Activation} {o rs}
    (ready : ReadFile.TimerReady a) (post : ReadFile.timerSpec.post a o rs) : o.store.pipes=a.caller.mem.pipes := by
  obtain ⟨start,nominal,prior,core,elapsed,_⟩ := post
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := core
  have copied : out.pipes=before.external.pipes := by
    cases data with
    | error => rfl
    | copied _ mid _ _ _ fr _ _ => exact keptPipes (k:=mid) fr
  obtain ⟨_,fr,_⟩ := actual.writes ready.scratch (ReadFile.Across.of_dataAfter prior inc cur data back)
  exact (timerPipes elapsed).trans ((keptPipes fr).trans ((congrArg KernelData.pipes back.eq_tasks).trans
    (copied.trans ((congrArg KernelData.pipes inc.eq_tasks).trans ((timerPipes prior).trans
    (keptPipes (ReadRequest.frame a.caller a.buf)))))))

private theorem refillPipes {c n m a out log} (step : Fread.Timer.RefillStep c n m a out log) :
    out.store.pipes=m.pipes := by
  obtain ⟨mid,orient,_,_,child⟩ := step.oriented
  have link : KeptBytes mid.store a.caller.mem [(Fread.childSlot c,8)] := child.memory ▸ KeptBytes.store ..
  exact (callbackPipes step.ready step.result).trans ((keptPipes link).trans (keptPipes orient.frame))

theorem headerPipes {c o rs} (post : Fread.Timer.regularSpec.post c o rs) : o.store.pipes=c.mem.pipes := by
  have history {n m log} (past : Fread.Timer.History c n m log) : m.pipes=c.mem.pipes := by
    induction past with
    | start buf => exact keptPipes buf.frame
    | next _ step _ ih => exact (refillPipes step).trans ih
  obtain ⟨nominal,_,result,_,elapsed,_⟩ := post
  apply (timerPipes elapsed).trans
  cases result with
  | full past _ => exact history past
  | sticky past _ stop _ =>
    obtain ⟨_,mode,_,store⟩ := stop
    rw [store]; exact (keptPipes mode.frame).trans (history past)
  | stopped past _ step _ store _ => rw [store]; exact (refillPipes step).trans (history past)

set_option maxHeartbeats 800000 in
theorem TimerItem.singletonAtPush {l s t c above initial pages body pos o rs w H}
    (it : TimerItem c above initial l.ports.model pages body pos)
    (inv : PipeStdioInv l (FileHeap.owns H) [⟨Fread.fp c,.checkpoint⟩] s)
    (entry : s.external=c.mem) (empty : ExitFile.consumed s.external stdin)
    (errno : Musl.errnoSlotOf c.args c.mem=0x4180ac)
    (post : Fread.Timer.regularSpec.post c o rs) (regs : HeaderRegs o.values w) (pc : Ptr)
    (actual : t.external=memStore o.store (slot w) pc)
    (pipes : PipeFrame l t) :
    PipeStdioInv l (FileHeap.owns H) [⟨Fread.fp c,.checkpoint⟩] t := by
  let live := it.returnedState post
  let push := KeptBytes.store o.store (slot w) pc
  have samePipes : t.external.pipes = s.external.pipes := actual ▸ entry ▸ (keptPipes push).trans (headerPipes post)
  have queues (id) : Spec.Llama2c.pipeBytes t id=Spec.Llama2c.pipeBytes s id := by
    simp only [Spec.Llama2c.pipeBytes,KernelData.pipe?,samePipes]
  have view : Memory.space t.external=Memory.space s.external := actual ▸ entry ▸ push.space.trans live.view
  have static {p : Ptr} {bits : Nat} (rd : Readable s.external p (bits/8))
      (within : Within (p,bits/8) dataRange) : memLoad t.external p bits=memLoad s.external p bits := by
    rw [entry] at rd ⊢
    rw [actual]
    apply Eq.trans _ (it.staticLoad post rd within (errno ▸ by decide))
    apply push.load rd.1
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    rw [(it.returnSlot post regs).1]
    apply (it.room.window.injective.of_space live.view).apart rd.1 (it.locals.sub (Nat.le_refl _) (by omega : c.rsp.toNat+8≤c.rsp.toNat+96)).1
    left
    change p.toNat + bits/8 ≤ c.rsp.toNat
    have top : p.toNat+bits/8 ≤ dataBase+dataLen := within.2
    have := it.below
    omega
  have fields {p kind} (rep : FileRep s.external p kind) (region : Within (p,Musl.Stdio.fileBytes) dataRange)
      (off bits : Nat) (nz : 0<bits/8) (fit : off+bits/8 ≤ Musl.Stdio.fileBytes) :
      field t.external p off bits=field s.external p off bits := by
    have addr := toNat_add_ofNat rep.readable.1 (i:=off) (by omega)
    have rd := (fileAccessOf rep (entry ▸ it.room.window.injective)).readAt off _ fit nz
    apply static rd
    obtain ⟨lo,hi⟩ := region
    constructor <;> dsimp only [Prod.fst,Prod.snd] at * <;> rw [addr] <;> omega
  have rep {p kind} (r : FileRep s.external p kind) (region : Within (p,Musl.Stdio.fileBytes) dataRange) :
      FileRep t.external p kind := by
    apply r.ofFieldsWithFlags view
    · rw [fields r region 0 32 (by decide) (by decide)]; exact r.flags
    · exact fun off bits fit => fields r region off bits fit.2.1 fit.2.2
  have ins := fields inv.staticIn (by unfold Within; decide)
  have outs := fields inv.staticOut (by unfold Within; decide)
  have errs := fields inv.staticErr (by unfold Within; decide)
  have cell {p n v} (old : Readable s.external p (n/8) ∧ memLoad s.external p n=v)
      (inside : Within (p,n/8) dataRange) : Readable t.external p (n/8) ∧ memLoad t.external p n=v :=
    ⟨Musl.Stdio.Exit.readableOfSpace view old.1,(static old.1 inside).trans old.2⟩
  refine ⟨rep inv.staticIn (by unfold Within; decide),rep inv.staticOut (by unfold Within; decide),
    rep inv.staticErr (by unfold Within; decide),?_,pipes,(errs 144 32 (by decide) (by decide)).trans inv.stderrLbf,
    cell (n:=8) (p:=0x417361) inv.noThreads (by unfold Within; decide),cell (n:=8) (p:=0x417363) inv.needLocks (by unfold Within; decide),
    cell (n:=32) (p:=0x4177b8) inv.listLock (by unfold Within; decide),⟨Musl.Stdio.Exit.readableOfSpace view inv.listHead.1,Musl.Stdio.Exit.writableOfSpace view inv.listHead.2⟩,
    actual ▸ it.linksAtPush errno post regs pc (entry ▸ inv.listHead.1) (entry ▸ inv.links),
    inv.distinct,inv.kinds,inv.two,?_,?_,?_,?_,?_⟩
  · intro pair member
    apply cell (n:=64) (inv.references pair member)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Within <;> decide
  · intro f member; obtain rfl := List.mem_singleton.mp member
    have sep := Apart.of_space' live.view (it.room.stackFile (k:=0) (n:=8) (by decide) (by have := it.localsFit; omega))
    have access := fileAccessOf live.file (it.room.window.injective.of_space live.view)
    have file : FileRep t.external (Fread.fp c) .checkpoint := by
      rw [actual]
      apply Fdopen.repAfterLinks live.file push.space
      intro off bits nz fit _
      apply push.load (access.readAt off _ fit nz).1
      intro r hr; obtain rfl := List.mem_singleton.mp hr; rw [(it.returnSlot post regs).1]
      simpa using (access.apartFrame sep off _ fit nz).symm
    obtain ⟨n,_,offset⟩ := live.position
    obtain ⟨table,en,selected,number,found⟩ := offset.kept push
    exact ⟨.inl rfl,(inv.heapFiles _ (by simp)).2.1,file,actual ▸ ⟨table,en,_,selected,number,found,rfl⟩⟩
  · intro f hf g hg ne; exact (ne (congrArg OpenFileSlot.ptr ((List.mem_singleton.mp hf).trans (List.mem_singleton.mp hg).symm))).elim
  · intro f hf r hr; exact Apart.of_space' view (inv.staticApart f hf r hr)
  · obtain ⟨n,buf,bufOk,tail⟩ := inv.input
    have extent := bufOk.extent
    rw [empty] at extent
    have zero : buf.length=0 := by omega
    obtain rfl := List.length_eq_zero_iff.mp zero
    refine ⟨n,[],⟨?_,by simp,by simp⟩,?_⟩
    · rw [ins 8 64 (by decide) (by decide),ins 16 64 (by decide) (by decide),empty]; simp
    · rw [queues]; exact tail
  · change (Spec.Llama2c.pipeBytes t l.ports.sink).length + pending t.external stdout + pending t.external stderr ≤ _
    unfold pending
    rw [queues,outs 40 64 (by decide) (by decide),outs 56 64 (by decide) (by decide),
      errs 40 64 (by decide) (by decide),errs 56 64 (by decide) (by decide)]
    exact inv.budget

end ProvableZdr.Llama2c.ReadCheckpoint
