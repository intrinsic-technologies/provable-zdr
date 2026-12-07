import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteCopyPass
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteTransfer

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.WriteCopy
open ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs.EngineProjection LinuxUserProofs.EngineProjection.PipeVector

private abbrev Same {α : Type} (j s : KernelData) (x y : α) (kj ks : KernelData) :=
  x = y ∧ kj = j ∧ ks = s

private theorem readEntry {j s ji si cpu} (src : PipePass.SourcePair j s)
    (check : Checks j s ji si cpu) (p : BitVec 64) (answers : List Answer) («ends» : List Nat) :
    Step ji si cpu (Same j s) ((readUserBytes p Iovec.size).run ⟨j,answers,[],failures ji «ends»,cpu⟩)
      ((readUserBytes p Iovec.size).run ⟨s,answers,[],failures si «ends»,cpu⟩) := by
  unfold readUserBytes
  apply Step.bind (check p.toNat Iovec.size answers «ends»)
  rintro ⟨⟩ ⟨⟩ kj ks now rest ⟨rfl,rfl⟩
  simp only [show (Iovec.size == 0) = false from rfl,Bool.false_eq_true,↓reduceIte,
    StateT.run_bind,PipePass.getAddressSpace_run src.jointSelected,PipePass.getAddressSpace_run src.soloSelected,
    PipePass.ok_bind,StateT.run_get,pure_bind,src.same]
  cases found : (if AddressSpace.isUserRange p.toNat Iovec.size then
      src.soloSpace.readBytes ks.backing p.toNat Iovec.size else none) with
  | none => exact .both _ _ _ _ now _ ⟨rfl,rfl,rfl⟩
  | some bytes =>
    cases rest with
    | nil => exact .refused _ _ (fun _ _ _ _ => nofun)
    | cons head tail =>
      simp only [readSucceedsOr,StateT.run_bind,PipePass.readAnswer_run,PipePass.ok_bind]
      cases result : head.succeedsOr? Errno.EFAULT with
      | none => exact .refused _ _ (fun _ _ _ _ => nofun)
      | some ok => cases ok <;> exact .both _ _ _ _ now _ ⟨rfl,rfl,rfl⟩

private theorem copyEntries {j s ji si cpu} (src : PipePass.SourcePair j s) (check : Checks j s ji si cpu)
    (p n : Nat) (copied : List Iovec) (answers : List Answer) («ends» : List Nat) :
    Step ji si cpu (Same j s)
      ((copyIovecs.loop p n copied).run ⟨j,answers,[],failures ji «ends»,cpu⟩)
      ((copyIovecs.loop p n copied).run ⟨s,answers,[],failures si «ends»,cpu⟩) := by
  induction n generalizing copied answers «ends» with
  | zero => exact .both _ _ _ _ «ends» _ ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [copyIovecs.loop]
    -- lean-x86: the entry's length word is checked and read before the entry itself.
    apply Step.bind (check _ wordSize answers «ends»)
    rintro ⟨⟩ ⟨⟩ kj ks now rest ⟨rfl,rfl⟩
    simp only [StateT.run_bind,PipePass.getAddressSpace_run src.jointSelected,
      PipePass.getAddressSpace_run src.soloSelected,PipePass.ok_bind,StateT.run_get,pure_bind,src.same]
    by_cases word : (src.soloSpace.readBytes ks.backing (p + Iovec.size * copied.length + Iovec.lengthOffset)
        wordSize).isSome = true
    case neg =>
      simp only [if_neg word]
      exact .both _ _ _ _ now _ ⟨rfl,rfl,rfl⟩
    simp only [if_pos word]
    apply Step.bind (readEntry src check _ rest now)
    rintro result _ kj ks after tail ⟨rfl,rfl,rfl⟩
    cases result with
    | none => exact .both _ _ _ _ after _ ⟨rfl,rfl,rfl⟩
    | some bytes =>
      by_cases long : 2^63 ≤ (decodeIovec bytes).length
      · simp only [long,↓reduceIte]
        exact .both _ _ _ _ after _ ⟨rfl,rfl,rfl⟩
      · simpa only [long,↓reduceIte] using ih (decodeIovec bytes :: copied) tail after

/-- The fast iovec import, including a real stack fault on either half of a vector entry. -/
theorem import_step {j s ji si cpu} (src : PipePass.SourcePair j s) (check : Checks j s ji si cpu)
    (p : BitVec 64) (count : Nat) (small : count ≤ fastIovCount) (answers : List Answer) («ends» : List Nat) :
    Step ji si cpu (Same j s)
      ((importUserIovecs p count).run ⟨j,answers,[],failures ji «ends»,cpu⟩)
      ((importUserIovecs p count).run ⟨s,answers,[],failures si «ends»,cpu⟩) := by
  have valid : ¬ maxIovCount < count := Nat.not_lt_of_ge (Nat.le_trans small (by decide))
  by_cases zero : count = 0
  · subst count; exact .both _ _ _ _ «ends» _ ⟨rfl,rfl,rfl⟩
  have fast {k : KernelData} (growths) : (IovecAllocationChoice.read count).run ⟨k,answers,[],growths,cpu⟩ =
      .ok (.available,⟨k,answers,[],growths,cpu⟩) := by simp [IovecAllocationChoice.read,Nat.not_lt_of_ge small]; rfl
  simp only [importUserIovecs,valid,zero,ite_false,StateT.run_bind,fast,PipePass.ok_bind]
  let parse : Except Errno (List Iovec) → SysM IovecImport := fun result =>
    match result with
    | .error err => pure (.failed err)
    | .ok bufs => match importIovecs bufs with
      | .error err => pure (.failed err)
      | .ok iter => pure (if iter.request = 0 then .empty else .imported iter)
  change Step ji si cpu (Same j s)
    (((copyIovecs p.toNat count) >>= parse).run ⟨j,answers,[],failures ji «ends»,cpu⟩)
    (((copyIovecs p.toNat count) >>= parse).run ⟨s,answers,[],failures si «ends»,cpu⟩)
  apply Step.bind (Q := Same j s)
  · by_cases range : AddressSpace.isUserRange p.toNat (Iovec.size*count) = true
    · simpa only [copyIovecs,range,↓reduceIte] using copyEntries src check p.toNat count [] answers «ends»
    · simp only [copyIovecs,range]; exact .both _ _ _ _ «ends» _ ⟨rfl,rfl,rfl⟩
  · rintro parsed _ kj ks now rest ⟨rfl,rfl,rfl⟩
    dsimp only [parse]
    cases parsed with
    | error => exact .both _ _ _ _ now _ ⟨rfl,rfl,rfl⟩
    | ok bufs =>
      cases imported : importIovecs bufs <;> simp only [imported] <;> exact .both _ _ _ _ now _ ⟨rfl,rfl,rfl⟩


/-- Each attempt ends before a pipe transfer or with the transfer's concrete effect. -/
inductive BodyResult (j s : KernelData) (jid sid : PipeId) (tid : Tid) (entry : SyscallEntry) :
    Outcome → KernelData → KernelData → Prop where
  | plain (v : BitVec 64) : BodyResult j s jid sid tid entry (.returns v) j s
  | pass {out kj ks} : WriteChunks.PairedPass j s jid sid tid entry out kj ks →
      BodyResult j s jid sid tid entry out kj ks

theorem Step.mapPost {α β : Type} {ji si cpu} {l r}
    {Q R : α → β → KernelData → KernelData → Prop}
    (h : Step ji si cpu Q l r) (imp : ∀ x y j s, Q x y j s → R x y j s) : Step ji si cpu R l r := by
  cases h with
  | refused stop other quiet => exact .refused _ _ quiet
  | soloFileEnd other => exact .soloFileEnd _
  | grows start count remain => exact .grows _ _ _
  | both x y kj ks «ends» rest ok => exact .both _ _ _ _ «ends» rest (imp _ _ _ _ ok)

/-- A full scalar or vector sink-write attempt follows the same buffers, iovec parsing,
and growth decisions, including failures that change the failed-growth list mid-vector. -/
theorem writeBody_step {j s : KernelData} {raw jid sid cpu tid jt st entry}
    (call : WriteCall) (a : SinkWriteFile j raw jid) (b : SinkWriteFile s raw sid)
    (src : PipePass.SourcePair j s) (check : Checks j s jt.space st.space cpu)
    (p q : LinuxUser.Pipe) (jq : j.pipe? jid = some p) (sq : s.pipe? sid = some q)
    (bufs : p.buffers = q.buffers) (cache : p.cachedPages = q.cachedPages)
    (jr : j.pipeHasReader jid = true) (sr : s.pipeHasReader sid = true)
    (flags : a.desc.openFile.hasFlag OpenFlags.O_NONBLOCK = b.desc.openFile.hasFlag OpenFlags.O_NONBLOCK)
    (jc : j.current = some tid) (sc : s.current = some tid) (jf : j.task? tid = some jt) (sf : s.task? tid = some st)
    (jp : jt.phase = .syscall entry) (sp : st.phase = .syscall entry) (quietJ : jt.signalPending = false)
    (quietS : st.signalPending = false) (range : call = .scalar → AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true)
    (small : call = .vector → (raw.arg3.setWidth 32).toNat ≤ fastIovCount)
    (answers : List Answer) («ends» : List Nat) :
    Step jt.space st.space cpu (fun x y kj ks => x = y ∧ BodyResult j s jid sid tid entry x kj ks)
      ((call.body raw).run ⟨j,answers,[],failures jt.space «ends»,cpu⟩)
      ((call.body raw).run ⟨s,answers,[],failures st.space «ends»,cpu⟩) := by
  have pass (buffers : List UserBuffer) (count : Nat) (rest : List Answer) (now : List Nat) :=
    (writePass_step (fileJ := a.desc.entry.openFileId) (fileS := b.desc.entry.openFileId)
      src buffers p q bufs cache count rest jq sq jr sr check now flags jc sc jf sf jp sp quietJ quietS).mapPost
        (R := fun x y kj ks => x = y ∧ BodyResult j s jid sid tid entry x kj ks)
        (fun _ _ _ _ h => ⟨h.1,.pass h.2⟩)
  cases call with
  | scalar =>
    rw [WriteCall.body,write_pipe _ a.desc _ a.number a.selectedTable a.selectedSpace a.target a.writable (range rfl),
      write_pipe _ b.desc _ b.number b.selectedTable b.selectedSpace b.target b.writable (range rfl),
      PipePass.write_eq,PipePass.write_eq]
    change Step _ _ _ _ (StateT.run (if (min raw.arg3.toNat maxRwCount == 0) = true then _ else _) _)
      (StateT.run (if (min raw.arg3.toNat maxRwCount == 0) = true then _ else _) _)
    cases (min raw.arg3.toNat maxRwCount == 0) with
    | true => exact .both _ _ _ _ «ends» _ ⟨rfl,.plain 0⟩
    | false => exact pass _ _ _ _
  | vector =>
    rw [WriteCall.body,writev_pipe _ a.desc _ a.number a.selectedTable a.selectedSpace a.target a.writable,
      writev_pipe _ b.desc _ b.number b.selectedTable b.selectedSpace b.target b.writable,
      PipePass.vector_eq,PipePass.vector_eq]
    apply Step.bind (import_step src check _ _ (small rfl) answers «ends»)
    rintro result _ kj ks now rest ⟨rfl,rfl,rfl⟩
    cases result with
    | failed error => exact .both _ _ _ _ now _ ⟨rfl,.plain error.result⟩
    | empty => exact .both _ _ _ _ now _ ⟨rfl,.plain 0⟩
    | imported iter => exact pass _ _ _ _

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.WriteCopy
