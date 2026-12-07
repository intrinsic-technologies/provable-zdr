import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.OneBirth
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeLifetime

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Pid1OpenSites Pid1FdSources Pid1FdSources.PipeLifetime

/-- Carry the numbered slot along every edge before its first close. -/
theorem slotHistory {base o tail s w fd key id flags}
    (inv : Invariant installed (base ++ o :: tail) s w)
    (slot : PipeSlot o.after fd key id flags) (keep : ∀ x ∈ tail, ¬Closed fd x) :
    PipeSlot s fd key id flags := by
  induction tail generalizing base o with
  | nil =>
    have finish := (CallSetup.last_segment (e := o) inv.reached).2
    cases finish; exact slot
  | cons z xs ih =>
    have cut : base ++ o :: z :: xs = (base ++ [o]) ++ z :: xs := by simp
    obtain ⟨_,_,prior,_⟩ := cutInv inv cut
    obtain ⟨step,path⟩ := CallSetup.last_segment (e := z) (cut ▸ inv.reached)
    have together : o.after = z.before := by
      have suffix := (CallSetup.last_segment (e := o) inv.reached).2
      cases suffix <;> rfl
    have next := pipeSlotStep prior step (together ▸ slot) (fun a call dec pending nr eq =>
      keep z (by simp) ⟨a,call,dec,pending,nr,eq⟩)
    exact ih (base := base ++ [o]) (o := z) (cut ▸ inv) next
      (fun x mem => keep x (List.mem_cons_of_mem _ mem))

/-- Read the numeric identity and the open-file key from the same kernel descriptor. -/
theorem slotOfFile {s fd f id flags} (look : descriptorFile? s pid1 fd = some f)
    (tg : f.target = .pipe id) (st : f.status = flags) : ∃ k, PipeSlot s fd k id flags := by
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at look
  obtain ⟨t,atT,tbl,tab,e,entry,opened⟩ := look
  exact ⟨e.openFileId,_,_,_,_,atT,tab,entry,rfl,opened,tg,st⟩

private theorem smallWordEq {s a x y} (wx : Pid1FdSources.WordAt s a x) (wy : Pid1FdSources.WordAt s a y)
    (sx : x < 256) (sy : y < 256) : x = y := by
  have left := wx 0 (by simp [Extra.leBytes])
  have right := wy 0 (by simp [Extra.leBytes])
  have eq := congrArg UInt8.toNat (Option.some.inj (left.symm.trans right))
  simpa [Extra.leBytes,UInt8.toNat_ofNat',Nat.mod_eq_of_lt sx,Nat.mod_eq_of_lt sy] using eq

/-- Physical and observed data at the allocation of a still-open parent slot.
A readable end is the descriptor in the observer's first return word. -/
structure SlotBirth (o : Edge) (fd : Nat) (key : OpenFileId) (id : PipeId) (flags : BitVec 32) : Prop where
  slot : PipeSlot o.after fd key id flags
  evidence : ∃ c bytes, o.call = some c ∧ c.tid = pid1 ∧ createdPipe o c = some id ∧
    memory o.after pid1 c.args.arg1.toNat 4 = some bytes ∧
    (flags = 0 → fd = little bytes) ∧ (flags = 0 ∨ flags = 1)

theorem installedBirth {pre o w v fd which writer} (inv : Invariant installed pre o.before w)
    (after : Invariant installed (pre ++ [o]) o.after v) (step : Engine.step P o.before o.decision = .next o.after o.events)
    (atBirth : Installed fd which writer pre o) :
    ∃ key flags, SlotBirth o fd key o.before.external.freshPipe flags := by
  obtain ⟨a,ref,dec,pending,nr,buf,_,zero,_,small,word⟩ := atBirth
  cases o with | mk s d u es =>
  change d = .reply a at dec; subst d
  obtain ⟨_,actual,_,pend,_⟩ := PipeSlots.pending_allocation inv inv.sourceFacts ref nr
  obtain ⟨other,row,_,fildes,_,_⟩ := pend.call
  cases Option.some.inj (pending.symm.trans row)
  obtain ⟨_,_,_,_,_,_,_,_,keys,i,q,phase,old,_,_,bad | ⟨_,_,q',qAt,pushed,_⟩⟩ :=
    Proof.Launch.pipe2_reply_step inv inv.machineInv after after.machineInv actual.fildes_cases pend step
  · obtain ⟨negative,_⟩ := bad; rw [zero] at negative; contradiction
  obtain ⟨q'',atQ,same | ⟨_,c,id,seen,who,num,created,added⟩⟩ :=
    Marker.active_pipes (e := ⟨s,.reply a,u,es⟩) inv after phase old
  · cases Option.some.inj (qAt.symm.trans atQ)
    have len := congrArg Array.size (same.symm.trans pushed); simp at len
  obtain ⟨_,_,x,y,_,_,_,pair⟩ := observedPair inv after.machineInv.fds.1 step seen who created
  obtain ⟨bytes,f,_,mem,opened,target⟩ := Marker.created_descriptor num created
  rw [who] at mem opened
  obtain ⟨readKey,rdSlot⟩ := slotOfFile opened target rfl
  obtain ⟨fresh,_⟩ := observedPipeBirth inv after.machineInv.fds.1 step seen who created mem rdSlot.key
  cases fresh
  obtain ⟨_,_,_,_,pair'⟩ := pair.tables
  have lt := pair'.choice.ordered
  have lim := pair.range.2
  have arg := Marker.reply_call_args ref.selected pending seen
  have atBuf : c.args.arg1 = which.fildes := arg ▸ buf
  have bytesEq := Marker.memory_of_taskBytes pair.words mem
  have decoded : little bytes = x := bytesEq ▸ Marker.little_leBytes4 (by omega)
  have four (n : Nat) : (Extra.leBytes 4 n).length = 4 := by simp [Extra.leBytes]
  cases writer with
  | false =>
    have first : Pid1FdSources.WordAt u c.args.arg1.toNat x := by
      intro j bound
      have hit := pair.words j (by rw [List.length_append]; omega)
      simpa only [List.getElem_append_left bound] using hit
    have emitted : Pid1FdSources.WordAt u c.args.arg1.toNat fd := by simpa [atBuf] using word
    have atFd := smallWordEq emitted first (by omega) (by omega)
    have look := pair.files x
    simp only [ite_eq_right (Nat.ne_of_lt lt),ite_true] at look
    obtain ⟨k,registered⟩ := slotOfFile look rfl rfl
    exact ⟨k,0,atFd ▸ registered,_,_,seen,who,created,mem,fun _ => atFd.trans decoded.symm,Or.inl rfl⟩
  | true =>
    have second : Pid1FdSources.WordAt u (c.args.arg1.toNat+4) y := by
      intro j bound
      have hit := pair.words (4+j) (by rw [List.length_append,four,four]; rw [four] at bound; omega)
      have right : (Extra.leBytes 4 x).length ≤ 4+j := by rw [four]; omega
      simpa only [List.getElem_append_right right,four,Nat.add_sub_cancel_left,Nat.add_assoc] using hit
    have emitted : Pid1FdSources.WordAt u (c.args.arg1.toNat+4) fd := by simpa [atBuf] using word
    have atFd := smallWordEq emitted second (by omega) (by omega)
    have look := pair.files y
    simp only [ite_true] at look
    obtain ⟨k,registered⟩ := slotOfFile look rfl rfl
    exact ⟨k,1,atFd ▸ registered,_,_,seen,who,created,mem,fun h => by contradiction,Or.inr rfl⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
