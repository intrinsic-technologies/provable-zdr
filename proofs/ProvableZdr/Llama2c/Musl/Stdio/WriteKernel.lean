import ProvableZdr.Llama2c.Musl.Stdio.WriteTarget
import ProvableZdr.Llama2c.Musl.Stdio.VectorAnswers

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

private theorem okBind {α β : Type} (v : α) (f : α → Except Stop β) : (Except.ok v >>= f)=f v := rfl
private theorem errBind {α β : Type} (e : Stop) (f : α → Except Stop β) : (Except.error e >>= f)=.error e := rfl

theorem mapReturn_ok (body : SysM (BitVec 64)) (src dst : Context) (v : BitVec 64) :
    (Outcome.returns <$> body).run src = .ok (.returns v, dst) ↔ body.run src = .ok (v, dst) := by
  rw [StateT.run_map]
  cases body.run src with
  | error => simp [Functor.map, Except.map]
  | ok pair => rcases pair with ⟨word, ctx⟩; simp [Functor.map, Except.map]

private theorem mapReturn_error (body : SysM (BitVec 64)) (src : Context) (stop : Stop) :
    (Outcome.returns <$> body).run src = .error stop ↔ body.run src = .error stop := by
  rw [StateT.run_map]
  cases body.run src <;> simp [Functor.map, Except.map]

/-- SYS_writev on the live release fd. This includes the entire VFS lookup,
user array import and descriptor-specific tty handler for every answer list. -/
theorem execute {c k sp bs id growths cpu} (h : Buffers c k sp bs) (a : RawArguments)
    (fd : TtyFd k (a.arg1.setWidth 32).toNat id) (vec : a.arg2=iovAddr c) (cnt : a.arg3=iovCount c)
    (answers : List Answer) :
    (∃ e, NotGrowth e ∧ (Writev.execute (Writev.Arguments.decode a)).run ⟨k,answers,[],growths,cpu⟩=.error (.input e)) ∨
    ∃ v out rest, Effect k id bs v out ∧ (Writev.execute (Writev.Arguments.decode a)).run ⟨k,answers,[],growths,cpu⟩ =
      .ok (.returns v,⟨out,rest,[],growths,cpu⟩) := by
  let d := fd.descriptor
  rw [vfs a fd h.selected]
  cases permission : fd.descriptor.openFile.writable? with
  | none => exact .inr ⟨_,_,answers,.badFd,rfl⟩
  | some w =>
    simp only [mapReturn_ok, mapReturn_error]
    simp only [Writev.executeTty,Tty.role,fd.found,fd.slave,Bool.false_eq_true,↓reduceIte,StateT.run_bind,vec,cnt,(countOfEntries c).1]
    have imported := VectorImport.run (growths:=growths) (cpu:=cpu) h.selected h.atVec h.low h.allocated
      (countOfEntries c).2.1 (countOfEntries c).2.2 (entriesSigned h.small) answers
    rw [unclamped h.small h.source h.pending] at imported
    cases scan : VectorImport.scan (entries c).length answers with
    | error e =>
      rw [scan] at imported
      refine .inl ⟨e,?_,by simp only [imported,errBind]⟩
      rcases VectorImport.scan_refused scan with rfl|rfl <;> exact fun _ _ _ _ => nofun
    | ok pair =>
      obtain ⟨ok,rest⟩ := pair
      rw [scan] at imported
      cases ok
      · exact .inr ⟨_,_,rest,.fault,by simp only [imported,okBind]; rfl⟩
      · have total := contentsLength h.contents
        by_cases zero : byteCount c=0
        · simp only [zero,↓reduceIte] at imported
          exact .inr ⟨_,_,rest,.empty (List.length_eq_zero_iff.mp (by omega)),by simp only [imported,okBind]; rfl⟩
        · simp only [zero,↓reduceIte] at imported
          let io : ImportedIovecs := ⟨entries c,byteCount c⟩
          let ctx : Writev.TtyTarget.Context k fd.table := { d with
            space := sp, ttyId := id, tty := fd.tty, targetIsTty := fd.target, writable := w.down
            iovecs := io, readablePrefix := _, readablePrefix_eq := rfl, bound := _, bound_eq := rfl }
          let check := fun n => checkIovecsAccess .read io.buffers (min n (ctx.readablePrefix+1))
          have access := checkIovecsAccess_run_of_ok (growths:=growths) (cpu:=cpu) k .read io.buffers
            (min (min io.request maxRwCount) (ctx.readablePrefix+1)) rest (h.access _)
          rcases writev_tty_transfer_answers k ctx fd.blocking rest check access with refused|⟨v,out,left,effect,run⟩
          · exact .inl ⟨.invalid,(fun _ _ _ _ => nofun),by simp only [imported,okBind,pure_bind]; exact refused⟩
          · obtain fail|⟨rfl,rfl⟩ := ttyOutcome fd.blocking h.contents total (total ▸ h.small) effect
            · obtain ⟨rfl,rfl,ne⟩ := fail
              exact .inr ⟨_,_,left,.noMemory ne,by simp only [imported,okBind,pure_bind]; exact run⟩
            · exact .inr ⟨_,_,left,.output,by simp only [imported,okBind,pure_bind]; exact run⟩

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
