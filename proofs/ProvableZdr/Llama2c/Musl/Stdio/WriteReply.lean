import ProvableZdr.Llama2c.Musl.Stdio.WriteKernel

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

theorem Effect.frame {k id bs raw out} (e : Effect k id bs raw out) :
    out.current=k.current ∧ out.tasks=k.tasks ∧ out.spaces=k.spaces ∧ out.processes=k.processes ∧
    out.backing=k.backing ∧ out.allKvmReferenced=k.allKvmReferenced ∧ out.currentTask?=k.currentTask? := by
  cases e <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The tty returns a listed errno or a transfer count bounded by maxRwCount. -/
theorem Buffers.noRestart {c k sp bs id v out} (h : Buffers c k sp bs) (e : Effect k id bs v out) :
    Errno.restartCode? v = none := by
  cases e <;> try decide
  apply restartCode?_eq_none_of_lt
  have len := contentsLength h.contents
  have small := h.small
  have limit : maxRwCount < 2 ^ 64 - 516 := by decide
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem Buffers.hasTask {c k sp bs} (h : Buffers c k sp bs) : k.currentTask?.isSome=true := by
  cases ht : k.currentTask? with
  | none => have sel := h.selected; simp [KernelData.currentSpace?,ht] at sel
  | some => rfl

/-- The dispatched syscall, including stack-growth handling, driver release and
rejection of unused answers. Every accepted reply has exactly the stated effect. -/
theorem everyReply {c k sp bs id} (h : Buffers c k sp bs) (a : RawArguments)
    (fd : TtyFd k (a.arg1.setWidth 32).toNat id) (vec : a.arg2=iovAddr c) (cnt : a.arg3=iovCount c)
    (kvm : k.allKvmReferenced=true) (answers : List Answer) (cpu : CpuInfo) :
    (∃ e, Syscalls.execute k 20 a answers cpu=.error (.input e)) ∨
    ∃ raw out, Effect k id bs raw out ∧ Syscalls.execute k 20 a answers cpu=.ok ⟨.returns raw,out,[]⟩ := by
  let body := Writev.execute (Writev.Arguments.decode a)
  rcases execute (growths:=some []) (cpu:=cpu) h a fd vec cnt answers with ⟨err,ng,refused⟩|⟨v,out,rest,e,ran⟩
  · have rejected := growingStacks_run_refused body ⟨k,answers,[],none,cpu⟩ err ng refused
    exact .inl ⟨err,runOutcome_release_error k answers (growingStacks body) _ rejected⟩
  · have grown := growingStacks_run_ok body ⟨k,answers,[],none,cpu⟩ _ _ ran
    have used := e.frame
    apply runOutcome_release_every (body:=growingStacks body) (Effect k id bs) e (rest:=rest)
      (growths:=none) (cpu':=cpu) _ (used.2.2.2.2.2.1.trans kvm)
      (by rw [used.2.2.2.2.2.2]; exact h.hasTask)
    exact grown

private theorem choiceClean {nb k growths cpu} (off : nb=false) (req bound : Nat) (check : Nat → SysM Unit)
    (window : min req maxRwCount≠0) (checked : (check (min req maxRwCount)).run ⟨k,[],[],growths,cpu⟩ =
      .ok ((),⟨k,[],[],growths,cpu⟩)) :
    (TtyWriteChoice.read nb req bound check).run ⟨k,[],[],growths,cpu⟩ =
      .ok (.blocking off,⟨k,[],[],growths,cpu⟩) := by
  have alloc : (TtyWriteAllocationChoice.read req).run ⟨k,[],[],growths,cpu⟩ =
      .ok (.available,⟨k,[],[],growths,cpu⟩) := by
    rcases ttyAllocation_run (growths:=growths) (cpu:=cpu) req k [] with ⟨_,_,eq,_⟩|ok
    · cases eq
    · exact ok
  have okBind : ∀ {α β : Type} (v : α) (f : α → Except Stop β), (Except.ok v >>= f)=f v := fun _ _ => rfl
  rw [ttyWriteChoice_read_blocking off]
  simp only [StateT.run_bind,alloc,okBind,StateT.run_get,pure_bind]
  change check (min req maxRwCount) _=_ at checked
  simp [window,checked,StateT.run,bind,StateT.bind,pure,StateT.pure,
    Except.pure,Except.bind]

/-- The answer with one ok per entry and no allocation failure returns the full
count for a writable descriptor, including the empty-request case. -/
theorem clean {c k sp bs id growths cpu} (h : Buffers c k sp bs) (a : RawArguments)
    (fd : TtyFd k (a.arg1.setWidth 32).toNat id) (vec : a.arg2=iovAddr c) (cnt : a.arg3=iovCount c)
    {w} (permission : fd.descriptor.openFile.writable?=some w) :
    (Writev.execute (Writev.Arguments.decode a)).run ⟨k,List.replicate (entries c).length .ok,[],growths,cpu⟩=
      .ok (.returns (BitVec.ofNat 64 bs.length),⟨if bs=[] then k else emitted k id bs,[],[],growths,cpu⟩) := by
  let answers := List.replicate (entries c).length Answer.ok
  have imp := VectorImport.run (growths:=growths) (cpu:=cpu) h.selected h.atVec h.low h.allocated
    (countOfEntries c).2.1 (countOfEntries c).2.2 (entriesSigned h.small) answers
  have scan : VectorImport.scan (entries c).length answers=.ok (true,[]) := by
    simpa [answers] using VectorImport.scan_ok (entries c).length []
  rw [scan,unclamped h.small h.source h.pending] at imp
  rw [vfs a fd h.selected,permission]
  rw [mapReturn_ok]
  simp only [Writev.executeTty,Tty.role,fd.found,fd.slave,Bool.false_eq_true,↓reduceIte,StateT.run_bind,vec,cnt,(countOfEntries c).1]
  have total := contentsLength h.contents
  by_cases zero : byteCount c=0
  · have nil : bs=[] := List.length_eq_zero_iff.mp (by omega)
    rw [nil]; simp only [zero,↓reduceIte] at imp
    rw [imp]; rfl
  · have ne : bs≠[] := fun eq => zero (total.trans (eq ▸ rfl))
    have okBind : ∀ {α β : Type} (v : α) (f : α → Except Stop β), (Except.ok v >>= f)=f v := fun _ _ => rfl
    simp only [zero,↓reduceIte] at imp
    dsimp only [answers] at imp
    simp only [imp,okBind,pure_bind,ne,↓reduceIte]
    let io : ImportedIovecs := ⟨entries c,byteCount c⟩
    let ctx : Writev.TtyTarget.Context k fd.table := { fd.descriptor with
      space := sp, ttyId := id, tty := fd.tty, targetIsTty := fd.target, writable := w.down
      iovecs := io, readablePrefix := _, readablePrefix_eq := rfl, bound := _, bound_eq := rfl }
    let check := fun n => checkIovecsAccess .read io.buffers (min n (ctx.readablePrefix+1))
    have checked := checkIovecsAccess_run_of_ok (growths:=growths) (cpu:=cpu) k .read io.buffers
      (min (min io.request maxRwCount) (ctx.readablePrefix+1)) [] (h.access _)
    have window : min io.request maxRwCount≠0 := by change _≠0; rw [Nat.min_eq_left h.small]; exact zero
    have enough := h.contents.full
    have bound : ctx.bound=bs.length := by
      change Files.ttyWriteBound (fd.descriptor.openFile.hasFlag OpenFlags.O_NONBLOCK) (byteCount c) (iovecsAccessible sp k .read (entries c))=_
      rw [fd.blocking,enough.1,total]
      simp [Files.ttyWriteBound,Files.ttyWriteCount,Nat.min_eq_left (total ▸ h.small)]
    have reachable : ¬(ctx.iovecs.request≠0 ∧ ctx.bound=0) := by rw [bound]; exact fun both => zero (total.trans both.2)
    change ((do let choice ← TtyWriteChoice.read _ io.request ctx.bound check
                applyEffect (Writev.effect k (.tty ctx) choice)) : SysM (BitVec 64)).run _=_
    have choose := choiceClean (growths:=growths) (cpu:=cpu) (k:=k) (nb:=ctx.openFile.hasFlag OpenFlags.O_NONBLOCK)
      fd.blocking io.request ctx.bound check window checked
    rw [StateT.run_bind,choose,okBind,writev_effect_tty]
    rw [writevTtyEffect,ite_eq_right reachable,bound]
    rw [show readIovecBytes ctx.space k ctx.iovecs.buffers bs.length=bs from enough.2]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
