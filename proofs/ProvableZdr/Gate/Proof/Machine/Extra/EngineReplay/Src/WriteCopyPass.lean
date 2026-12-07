import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteChunks
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteRetry

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.WriteCopy
open ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files WriteChunks

/-- Every source-buffer read compares the two kernel copies, including retry requests. -/
def Checks (j s : KernelData) (ji si : AddressSpaceId) (cpu : CpuInfo) : Prop :=
  ∀ address length answers «ends», Step ji si cpu (fun _ _ kj ks => kj = j ∧ ks = s)
    ((checkUserAccess .read address length).run ⟨j,answers,[],failures ji «ends»,cpu⟩)
    ((checkUserAccess .read address length).run ⟨s,answers,[],failures si «ends»,cpu⟩)

/-- The cursors agree up to the second queue's node and outside readers; the first queue keeps its
own outside readers. -/
def Paired (node : Recorded LinuxUser.Pipe.Node) (outsideJ outsideS : Nat) (a b : WriteChunks.Cursor) : Prop :=
  b = withNode a node outsideS ∧ a.2.1.externalReaders = outsideJ

private theorem copyChunk_step {j s ji si cpu} (src : PipePass.SourcePair j s)
    (check : Checks j s ji si cpu) (merges dJ dS : Bool) (failure)
    (node : Recorded LinuxUser.Pipe.Node) (outsideS : Nat)
    (chunk) (x : WriteChunks.Cursor) (answers : List Answer) («ends» : List Nat) :
    Step ji si cpu (fun l r kj ks => Iter (Paired node x.2.1.externalReaders outsideS) l r ∧ kj = j ∧ ks = s)
      ((copyChunk merges dJ failure chunk x).run ⟨j,answers,[],failures ji «ends»,cpu⟩)
      ((copyChunk merges dS failure chunk (withNode x node outsideS)).run ⟨s,answers,[],failures si «ends»,cpu⟩) := by
  obtain ⟨size,index⟩ := chunk
  obtain ⟨remaining,queue,placed,stopped⟩ := x
  dsimp only [copyChunk,withNode]
  generalize (merges && index == 0) = merge
  generalize Option.map Prod.snd (Option.filter (fun x => x.fst == index) failure) = chosen
  cases nomem : (Option.map Prod.fst chosen == some Errno.ENOMEM) with
  | true =>
    cases bad : (merge || queue.cachedPages != 0) with
    | true => exact .refused _ _ (fun _ _ _ _ => nofun)
    | false => exact .both _ _ _ _ «ends» _ ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    apply Step.bind (readBuffers_pair src check remaining size (Option.map Prod.snd chosen) answers «ends»)
    rintro bytes _ kj ks after rest ⟨rfl,rfl,rfl⟩
    cases bytes with
    | none =>
      cases bad : (failure.isSome && (Option.map Prod.fst chosen).isNone) with
      | true => exact .refused _ _ (fun _ _ _ _ => nofun)
      | false => cases merge <;> exact .both _ _ _ _ after _ ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    | some bytes =>
      cases merge
      · cases joint : (queue.externalReaders != 0 && dJ) with
        | true =>
          simp only [Bool.not_false, Bool.true_and, ↓reduceIte, joint]
          exact .refused _ _ (fun _ _ _ _ => nofun)
        | false =>
          cases solo : (outsideS != 0 && dS) with
          | true =>
            simp only [Bool.not_false, Bool.true_and, ↓reduceIte, joint, solo, Bool.false_eq_true]
            exact .soloFileEnd _
          | false =>
            simp only [Bool.not_false, Bool.true_and, ↓reduceIte, joint, solo, Bool.false_eq_true]
            exact .both _ _ _ _ after _ ⟨⟨rfl,rfl⟩,rfl,rfl⟩
      · exact .both _ _ _ _ after _ ⟨⟨by simp [withNode,mergeNode],merge_outside _ _⟩,rfl,rfl⟩


private theorem fromResolved {cpu ji si «ends» rest} {α : Type} {post : α → KernelData → KernelData → Prop} {l r}
    (h : Resolved (failures ji «ends») (failures si «ends») cpu rest post l r) :
    Step ji si cpu (fun x y kj ks => x = y ∧ post x kj ks) l r := by
  cases h with
  | both x kj ks ok => exact .both _ _ _ _ «ends» rest ⟨rfl,ok⟩

theorem passTail_step {j s : KernelData} {ji si cpu fileJ fileS openedJ openedS jid sid tid e jt st}
    (src : PipePass.SourcePair j s) (buffers : List UserBuffer) (p q : LinuxUser.Pipe)
    (bufs : p.buffers = q.buffers) (cache : p.cachedPages = q.cachedPages)
    (count : Nat) (failure : Option (Nat × Errno × Nat)) (answers : List Answer)
    (check : Checks j s ji si cpu) («ends» : List Nat)
    (keepJ : KeepsOutside j jid p) (keepS : KeepsOutside s sid q)
    (flags : openedJ.hasFlag OpenFlags.O_NONBLOCK = openedS.hasFlag OpenFlags.O_NONBLOCK)
    (jc : j.current = some tid) (sc : s.current = some tid) (jf : j.task? tid = some jt)
    (sf : s.task? tid = some st) (jp : jt.phase = .syscall e) (sp : st.phase = .syscall e)
    (quietJ : jt.signalPending = false) (quietS : st.signalPending = false) :
    Step ji si cpu (fun x y kj ks => x = y ∧ PairedPass j s jid sid tid e x kj ks)
      ((PipePass.passTail fileJ openedJ jid buffers count 0 true p failure).run ⟨j,answers,[],failures ji «ends»,cpu⟩)
      ((PipePass.passTail fileS openedS sid buffers count 0 true q failure).run ⟨s,answers,[],failures si «ends»,cpu⟩) := by
  rw [passTail_eq,passTail_eq]
  have chunks : q.writeChunks count true = p.writeChunks count true := by
    simp only [LinuxUser.Pipe.writeChunks,LinuxUser.Pipe.mergeLength,LinuxUser.Pipe.freeSlots,bufs]
  have merge : q.mergeLength count = p.mergeLength count := by simp only [LinuxUser.Pipe.mergeLength,bufs]
  rw [chunks,merge]
  apply Step.bind (Q := fun x y kj ks => Paired q.node p.externalReaders q.externalReaders x y ∧ kj = j ∧ ks = s)
  · refine Step.forIn _ _ (Paired q.node p.externalReaders q.externalReaders) ?_ _ _ _ «ends» answers ?_
    · rintro chunk x y now rest ⟨rfl,outside⟩
      have step := copyChunk_step src check (true && p.mergeLength count != 0)
        (openedJ.hasFlag OpenFlags.O_DIRECT) (openedS.hasFlag OpenFlags.O_DIRECT) failure q.node
        q.externalReaders chunk x rest now
      rw [outside] at step
      exact step
    · exact ⟨by cases p; cases q; simp_all [withNode],rfl⟩
  · rintro x y kj ks now rest ⟨⟨rfl,outside⟩,rfl,rfl⟩
    have keepPipe : KeepsOutside kj jid x.2.1 := by
      unfold KeepsOutside at keepJ ⊢
      rw [keepJ, outside]
    exact fromResolved (finishPass_pair count p q bufs x rest keepPipe keepS flags jc sc jf sf jp sp quietJ quietS)

/-- Pair the entire first pipe write pass with copy-time stack retries. -/
theorem writePass_step {j s : KernelData} {ji si cpu fileJ fileS openedJ openedS jid sid tid e jt st}
    (src : PipePass.SourcePair j s) (buffers : List UserBuffer) (p q : LinuxUser.Pipe)
    (bufs : p.buffers = q.buffers) (cache : p.cachedPages = q.cachedPages)
    (count : Nat) (answers : List Answer)
    (jq : j.pipe? jid = some p) (sq : s.pipe? sid = some q)
    (jr : j.pipeHasReader jid = true) (sr : s.pipeHasReader sid = true)
    (check : Checks j s ji si cpu) («ends» : List Nat)
    (flags : openedJ.hasFlag OpenFlags.O_NONBLOCK = openedS.hasFlag OpenFlags.O_NONBLOCK)
    (jc : j.current = some tid) (sc : s.current = some tid) (jf : j.task? tid = some jt)
    (sf : s.task? tid = some st) (jp : jt.phase = .syscall e) (sp : st.phase = .syscall e)
    (quietJ : jt.signalPending = false) (quietS : st.signalPending = false) :
    Step ji si cpu (fun x y kj ks => x = y ∧ PairedPass j s jid sid tid e x kj ks)
      ((PipePass.writePass fileJ openedJ jid buffers count 0 true).run ⟨j,answers,[],failures ji «ends»,cpu⟩)
      ((PipePass.writePass fileS openedS sid buffers count 0 true).run ⟨s,answers,[],failures si «ends»,cpu⟩) := by
  have tail (failure : Option (Nat × Errno × Nat)) (rest : List Answer) :=
    passTail_step (ji := ji) (si := si) (cpu := cpu) (fileJ := fileJ) (fileS := fileS) (jid := jid) (sid := sid)
      src buffers p q bufs cache count failure rest check «ends» (.of_found jq rfl) (.of_found sq rfl) flags
      jc sc jf sf jp sp quietJ quietS
  have chunks : q.writeChunks count true = p.writeChunks count true := by
    simp only [LinuxUser.Pipe.writeChunks,LinuxUser.Pipe.mergeLength,LinuxUser.Pipe.freeSlots,bufs]
  unfold PipePass.writePass
  simp only [StateT.run_bind,PipePass.pipeOf_run jq,PipePass.pipeOf_run sq,PipePass.ok_bind,
    StateT.run_get,pure_bind,jr,sr,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  generalize length : (q.writeChunks count true).length = n
  rw [chunks] at length
  subst length
  rcases PipePass.writeChoice_read_run (p.writeChunks count true).length answers with
    ⟨stop, quiet, err⟩ | ⟨c, rest, ok⟩
  · simp only [StateT.run_bind, err]
    exact .refused _ _ quiet
  · simp only [StateT.run_bind, ok, PipePass.ok_bind]
    exact tail _ _

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.WriteCopy
