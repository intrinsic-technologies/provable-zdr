import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.SlotOrigin
import ProvableZdr.Gate.Proof.Machine.Extra.OpenPipe
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkPipe2

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Pid1OpenSites Pid1FdSources Pid1FdSources.PipeLifetime

theorem PipeSlot.resolve {s fd key id flags} (slot : PipeSlot s fd key id flags) :
    ∃ f, descriptorFile? s pid1 fd = some f ∧ s.external.openFiles.openFiles.get? key = some f ∧
      f.target = .pipe id ∧ f.status = flags := by
  obtain ⟨t,tbl,ent,f,atT,atTbl,atEnt,rfl,atF,target,st⟩ := slot.held
  exact ⟨f,by simp only [descriptorFile?,atT,atTbl,atEnt,atF,Option.bind_some,Option.bind_eq_bind],atF,target,st⟩

theorem reachedSlotBirth {h s w fd key id flags} (inv : Invariant installed h s w)
    (slot : PipeSlot s fd key id flags) :
    ∃ pre o tail, h = pre ++ o :: tail ∧ SlotBirth o fd key id flags ∧ ∀ x ∈ tail, ¬Closed fd x := by
  have src := inv.sourceFacts
  obtain ⟨f,held,atF,tg,st⟩ := slot.resolve
  have live : ¬ModelOpen.NoPipeAt (pid1FdLedger h) fd := by
    intro no
    exact (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCreateSlots
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.noPipe_state)
      (ledgerAt inv src.prefixMachine descriptorFrame) no f id held tg
  obtain ⟨pre,o,tail,which,writer,cut,born,keep⟩ := PipeLifetime.origin descriptorFrame inv src live
  obtain ⟨_,_,before,after⟩ := cutInv inv cut
  have step := (CallSetup.last_segment (e := o) (cut ▸ inv.reached)).1
  obtain ⟨k,flags',birth⟩ := installedBirth before after step born
  have here := slotHistory (cut ▸ inv) birth.slot keep
  cases Option.some.inj (slot.key.symm.trans here.key)
  obtain ⟨_,_,atCurrent,target,status⟩ := here.resolve
  cases Option.some.inj (atF.symm.trans atCurrent)
  cases OpenTarget.pipe.inj (tg.symm.trans target)
  cases st.symm.trans status
  exact ⟨pre,o,tail,cut,birth,keep⟩

private theorem orderedCuts {p b : List Edge} {o z : Edge} {t u : List Edge}
    (cuts : p ++ o :: t = b ++ z :: u) (lt : p.length < b.length) :
    ∃ m, b = p ++ o :: m ∧ t = m ++ z :: u := by
  rcases List.append_eq_append_iff.mp cuts with ⟨a,rfl,eq⟩ | ⟨a,rfl,_⟩
  · cases a with
    | nil => simp at lt
    | cons x xs =>
      cases List.cons.inj eq |>.1
      exact ⟨xs,rfl,(List.cons.inj eq).2⟩
  · simp only [List.length_append] at lt; omega

/-- A pipe that is about to be freshly allocated cannot already be held in a
live descriptor carried across the preceding edges. -/
private theorem notEarlier {h s w pre o m z tail fd key id flags c bs r} (inv : Invariant installed h s w)
    (cut : h = pre ++ o :: (m ++ z :: tail)) (born : SlotBirth o fd key id flags)
    (keep : ∀ x ∈ m, ¬Closed fd x) (call : z.call = some c) (pid : c.tid = pid1)
    (created : createdPipe z c = some id) (read : memory z.after pid1 c.args.arg1.toNat 4 = some bs)
    (recorded : descriptorId z.after pid1 (little bs) = some r) : False := by
  have later : h = (pre ++ o :: m) ++ z :: tail := by simpa using cut
  obtain ⟨_,_,before,after⟩ := cutInv inv later
  have atZ := slotHistory before born.slot keep
  obtain ⟨_,_,atF,tg,_⟩ := atZ.resolve
  have live := Extra.OpenPipe.of_source before before.sourceFacts atF tg
  obtain ⟨fresh,_⟩ := observedPipeBirth before after.machineInv.fds.1
    (CallSetup.last_segment (e := z) (later ▸ inv.reached)).1 call pid created read recorded
  have absent := KfFields.SinkPipe2.fresh_absent z.before.external
  rw [fresh] at live
  have present : (z.before.external.pipe? z.before.external.freshPipe).isSome = true := by
    simpa only [KernelData.pipe?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.contains_eq_isSome_getElem?] using live
  rw [absent] at present; cases present

/-- The allocation of any slot still holding this pipe was the observed allocation
inside the active attempt. In particular the descriptor stays open across the tail. -/
theorem slotAtAllocation {h s w i q tid sink r fd key st p o tail c bs}
    (inv : Invariant installed h s w) (active : Launch.Active h i q) (child : q.child = some tid)
    (slot : PipeSlot s fd key sink st) (split : h = p ++ o :: tail) (inside : q.beginAt < p.length)
    (seen : o.call = some c) (pid : c.tid = pid1) (alloc : createdPipe o c = some sink)
    (read : memory o.after pid1 c.args.arg1.toNat 4 = some bs)
    (atId : descriptorId o.after pid1 (little bs) = some r) :
    SlotBirth o fd key sink st ∧ ∀ x ∈ tail, ¬Closed fd x := by
  obtain ⟨b,z,rest,cut,birth,keep⟩ := reachedSlotBirth inv slot
  obtain ⟨c',bs',call,who,made,bytes,isRead,mode⟩ := birth.evidence
  rcases Nat.lt_trichotomy p.length b.length with lt | eq | gt
  · obtain ⟨m,mid,more⟩ := orderedCuts (split.symm.trans cut) lt
    exact (noSecondBirth inv active child inside (more ▸ split) seen pid alloc call who made).elim
  · obtain ⟨_,same⟩ := (List.append_eq_append_iff_of_size_eq_left eq).mp (split.symm.trans cut)
    constructor
    · exact (List.cons.inj same).1 ▸ birth
    · exact (List.cons.inj same).2 ▸ keep
  · obtain ⟨m,middle,restEq⟩ := orderedCuts (cut.symm.trans split) gt
    exact (notEarlier inv (restEq ▸ cut) birth
      (fun x mem => keep x (restEq ▸ List.mem_append_left _ mem)) seen pid alloc read atId).elim

/-- Every readable parent slot on this fork's recorded output pipe has the very
key read from the allocation edge, including when the kernel reuses numeric pipe IDs. -/
theorem readerSlotAgrees {h s w i q tid sink r fd key st} (inv : Invariant installed h s w)
    (active : Launch.Active h i q) (child : q.child = some tid) (origin : OutputReader (history h) q sink r)
    (slot : PipeSlot s fd key sink st) (access : (Llama2c.pipeFile sink st).Readable) :
    key = r := by
  obtain ⟨o,member,c,bs,seen,pid,alloc,read,atId,_⟩ := origin.birth
  have finish := ((ReadParts.strictWindow_of_invariant inv).win.open_iff i q active.2).2 active.1
  have win : attemptEdges (history h) q = h.drop (q.beginAt + 1) := by
    simp [attemptEdges,finish,List.take_of_length_le (Nat.le_succ h.length)]
  obtain ⟨x,y,edges⟩ := List.append_of_mem (win ▸ member)
  let p := h.take (q.beginAt+1) ++ x
  have split : h = p ++ o :: y := by
    simp only [p,List.append_assoc,← edges,List.take_append_drop]
  have start := (ReadParts.strictWindow_of_invariant inv).lt i q active.2
  have inside : q.beginAt < p.length := by simp [p]; omega
  obtain ⟨birth,_⟩ := slotAtAllocation inv active child slot split inside seen pid alloc read atId
  obtain ⟨c',bs',call,who,made,bytes,isRead,mode⟩ := birth.evidence
  cases Option.some.inj (seen.symm.trans call)
  cases Option.some.inj (read.symm.trans bytes)
  have zero : st = 0 := mode.resolve_right (fun wr => by subst st; exact (by decide : ¬(Llama2c.pipeFile 0 1).Readable) access)
  have look := birth.slot.key
  rw [isRead zero] at look
  exact Option.some.inj (look.symm.trans atId)

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
