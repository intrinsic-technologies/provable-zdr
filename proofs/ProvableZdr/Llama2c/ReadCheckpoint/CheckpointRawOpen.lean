import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReplies
import ProvableZdr.Llama2c.ReadCheckpoint.ReopenPre
import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Img ProvableZdr.Llama2c.Musl.Stdio

private theorem withBacking {k m} (hist : TimersExpired k m) (b : BackingStore) :
    TimersExpired {k with backing := b} {m with backing := b} := by
  induction hist with
  | refl => exact .refl _
  | expire time found target armed _ ih => exact .expire time found target armed ih

theorem PathBytes.checkpointFacts (l : Composition.Launch)
    (k : KernelData) (fs : k.fileSystem=l.initial.external.fileSystem) (mapped : k.hostFacts.fileIdentitiesMapped=.known true)
    (r : Open.Resources) (ptr createMode : BitVec 64) (bytes : PathBytes r.space k.backing ptr false) :
    Nonempty (OpenLookup.Facts k r (OpenLookup.readOnlyRequest ptr createMode) l.ports.model) := by
  obtain ⟨md,found,look⟩ := checkpointLookup (.atLaunch l) k fs mapped r ptr createMode
  obtain ⟨_,_,known,kind,_⟩ := l.ok.files.regular _ _ (.inl ⟨rfl,rfl⟩)
  rw [fs] at found
  have reg : md.kind=.regular := (Option.some.inj (found.symm.trans known)) ▸ kind
  refine ⟨⟨_,md,bytes.prepared createMode,look,?_,rfl,?_⟩⟩
  · simp only [Open.openTarget,reg]; split <;> rfl
  · intro d; change (OpenLookup.readOnlyRequest 0).truncates d=false; cases d <;> decide +kernel

theorem PathBytes.checkpointRelease (l : Composition.Launch)
    (k : KernelData) (fs : k.fileSystem=l.initial.external.fileSystem) (mapped : k.hostFacts.fileIdentitiesMapped=.known true)
    (a : RawArguments) (flags : a.arg2=Spec.Llama2c.openFlagsRO)
    (word : ∀ sp, k.currentSpace?=some sp → PathBytes sp k.backing a.arg1 false) :
    OpenLookup.Release k a l.ports.model := by
  intro task proc limit space table ctx _ _ _ sel _ _
  have q : (Open.Arguments.decode a).toRequest=OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode,Open.Arguments.toRequest,flags,OpenLookup.readOnlyRequest]
  rw [q]; exact PathBytes.checkpointFacts l k fs mapped _ _ _ (word _ sel)

theorem rawCheckpointOpenPre (l : Composition.Launch)
    (c : Call) (room : OpenEntry.KernelRoom c.mem (word c.args 7) false)
    (fs : c.mem.fileSystem = l.initial.external.fileSystem) (flags : word c.args 6 = 0)
    (wide : RegsWide [3] c.args) (entry : Musl.WrapperEntry image.code c.args c.mem Musl.openDepth)
    (apart : Apart c.mem (word c.args 7) 8 (Musl.wrapperFrame c.args Musl.openDepth).1
      (Musl.wrapperFrame c.args Musl.openDepth).2) :
    (Musl.openSpec image.code).pre (c.args,c.mem) c.args c.mem := by
  refine ⟨rfl,rfl,wide,entry,?_⟩
  intro k kept
  have load := kept.2 (word c.args 7) (Nat.le_trans room.path.low (by decide : AddressSpace.userAddressLimit ≤ Memory.userLimit))
    (fun w hw => List.mem_singleton.mp hw ▸ apart)
  have selected : Memory.space c.mem = room.space := by simp [Memory.space,room.selected]
  have bytes := (PathBytes.ofWord room.path).ofLoad selected (kept.space.trans selected) load
  obtain ⟨backing,rfl⟩ := kept.1
  let a := Musl.openArguments c.args
  have ro : a.arg2 = Spec.Llama2c.openFlagsRO := by
    change BitVec.signExtend 64 ((word c.args 6).setWidth 32 ||| OpenFlags.O_LARGEFILE) = _
    rw [flags]; decide
  have decoded : (Open.Arguments.decode a).toRequest = OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode,Open.Arguments.toRequest,ro,OpenLookup.readOnlyRequest]
  obtain ⟨f⟩ := bytes.checkpointFacts l {c.mem with backing := backing} fs room.mapped (reopenResources room) _ a.arg3
  refine ⟨room.task,room.proc,room.limit,room.space,room.table,room.ctx,room.current,room.process,
    room.descriptorLimit,room.selected,room.descriptors,room.cwd,?_,?_,?_,?_⟩
  · intro reservation
    obtain ⟨free, _⟩ := room.available _ room.descriptors
    apply Classical.byContradiction
    intro high
    change ¬ reservation.descriptor < 2147483648 at high
    change room.table.descriptors.get? 3 = none at free
    have gt : 3 < reservation.descriptor := Nat.lt_of_lt_of_le (by decide : 3 < 2147483648) (Nat.le_of_not_gt high)
    have low := reservation.lowest
    simp only [FileTable.LowestFree,FileTable.lowestFree,Bool.and_eq_true,Nat.zero_le,decide_true,
      Bool.true_and,List.all_eq_true,List.mem_range,Bool.or_eq_true,Nat.not_lt_zero,decide_false,
      Bool.false_eq_true,false_or] at low
    have occupied := low.2 3 gt
    rw [free] at occupied
    contradiction
  · change Musl.OpenPathAccess _ room.space (Open.Arguments.decode a).toRequest
    rw [decoded]
    exact bytes.openAccess room.selected room.path.word a.arg3
  · intro p hp parent name md created
    change Open.prepare _ _ (Open.Arguments.decode a).toRequest = _ at hp
    rw [decoded] at hp created
    cases f.prepared.symm.trans hp
    cases f.lookup.symm.trans created
  · change Musl.OpenNoGap _ _ (Open.Arguments.decode a).toRequest ∧
      OpenTruncateTargets _ _ _ _ ∧ Musl.OpenNoKvm _ _ _
    rw [decoded]
    -- The read-only open modifies nothing, so it reaches no ELF-interpreter gap.
    refine ⟨⟨?_,?_,?_,OpenTruncateTargets.of_no_truncate f.noTruncate,
      OpenInterpreterNoGap.of_readOnly (by
        change (OpenLookup.readOnlyRequest 0).modifies = false; decide +kernel)⟩,
      OpenTruncateTargets.of_no_truncate f.noTruncate,?_⟩
    · intro reason bad; cases f.prepared.symm.trans bad
    · intro p hp reason bad; cases f.prepared.symm.trans hp
      cases f.lookup.symm.trans bad
    · intro p hp file md found reason bad; cases f.prepared.symm.trans hp
      cases f.lookup.symm.trans found; cases f.opened.symm.trans bad
    · intro p hp file md found target k' opened object
      cases f.prepared.symm.trans hp; cases f.lookup.symm.trans found
      cases f.opened.symm.trans opened; intro eq; cases eq

theorem rawCheckpointOpenReturned (l : Composition.Launch)
    {c : CFG.Values Value Reg.count × KernelData} {v : Regs} {m : KernelData} {o : CFG.Output Value KernelData Reg.count} {rs : List (KernelState × Decision)}
    (pre : (Musl.openSpec image.code).pre c v m) (post : (Musl.openSpec image.code).post c o rs)
    (room : OpenEntry.KernelRoom c.2 (word c.1 7) false) (fs : c.2.fileSystem = l.initial.external.fileSystem)
    (flags : word c.1 6 = 0)
    (apart : ∀ w ∈ [Musl.wrapperFrame c.1 Musl.openDepth], Apart c.2 (word c.1 7) 8 w.1 w.2) :
    ∃ (t : Tid) (task : Task) (phase : Task.Phase) (s : KernelState) (d : Decision) (value : BitVec 64) (k' : KernelData), c.2.current = some t ∧ c.2.task? t = some task ∧ rs = [(s, d)] ∧
      (∃ k, TimersExpired (c.2.setTask t {task with phase}) k ∧ s.external = {k with backing := s.external.backing}) ∧
      Musl.CallsKeptApart c.2 s.external t id [Musl.wrapperFrame c.1 Musl.openDepth] ∧
      OpenEntry.Returned s.external false l.ports.model l.ports.tokenizer value k' ∧
      Musl.WrapperReturned c.1 c.2 Musl.openDepth (Musl.openResult value) k' t o := by
  obtain ⟨rfl, rfl, -, -, readyKept⟩ := pre
  obtain ⟨t, s, d, value, k', cur, before, call, rest⟩ := post.1
  obtain ⟨task, phase, k, found, hist, hs⟩ := before.1
  have loads := before.2
  let b := s.external.backing
  let k₀ : KernelData := {c.2 with backing := b}
  have sp₀ : (c.2.setTask t {task with phase}).currentSpace? = c.2.currentSpace? :=
    currentSpace_setTask_of_found _ t task _ found rfl
  have spS : s.external.currentSpace? = c.2.currentSpace? := by rw [hs]; exact hist.memory.1.trans sp₀
  have kept : Musl.KeptApart c.2 k₀ [Musl.wrapperFrame c.1 Musl.openDepth] := by
    refine ⟨⟨b, rfl⟩, fun a low ap => ?_⟩
    rw [Musl.memLoad_of_memory (b := k₀) (a := s.external) spS.symm rfl]
    exact loads a low ap
  have ready₀ := readyKept k₀ kept
  have ready : Musl.OpenReady s.external (Musl.openArguments c.1) := by
    have h := openReady_setTask (k := k₀) cur found phase ready₀
    have H := (Musl.openReadyKept (Musl.openArguments c.1)).along (withBacking hist b) h
    rw [hs]; exact H
  -- The path bytes at the syscall's backing.
  have path := room.path
  have low := path.low
  have load : memLoad s.external (word c.1 7) 64 = memLoad c.2 (word c.1 7) 64 :=
    loads _ (by unfold AddressSpace.userAddressLimit at low; unfold Memory.userLimit; omega) apart
  have spaceS : Memory.space s.external = room.space := by simp only [Memory.space, spS, room.selected, Option.getD_some]
  have spaceC : Memory.space c.2 = room.space := by simp only [Memory.space, room.selected, Option.getD_some]
  have bytes := (PathBytes.ofWord path).ofLoad spaceC spaceS load
  have flagsRO : (Musl.openArguments c.1).arg2 = Spec.Llama2c.openFlagsRO := by
    change BitVec.signExtend 64 ((c.1[6].get 64).setWidth 32 ||| OpenFlags.O_LARGEFILE) = _
    have f : c.1[6].get 64 = 0 := flags
    rw [f]; decide
  have rel := PathBytes.checkpointRelease l s.external (by rw [hs]; exact (expiredFileFrame hist).1.trans fs) (by rw [hs]; change k.hostFacts.fileIdentitiesMapped = _; rw [(expiredFileFrame hist).2.1]; exact room.mapped)
    (Musl.openArguments c.1) flagsRO (fun sp sel => by
      obtain rfl := Option.some.inj (sel.symm.trans (spS.trans room.selected)); exact bytes)
  have nk : NoKvm s.external := by rw [hs]; have nk := expiredNoKvm hist (show NoKvm (c.2.setTask t {task with phase}) from ⟨room.noKvm.files,room.noKvm.vms⟩); exact ⟨nk.files,nk.vms⟩
  obtain ⟨a, rfl, -, answers, -, ran⟩ := call
  rcases OpenLookup.every (OpenLookup.Ready.ofRegistry ready) rel nk answers profileCpu with ⟨e, bad⟩ | ⟨value', dst, reply, ran'⟩
  · rw [ran] at bad; cases bad
  rw [ran] at ran'
  cases ran'
  have ct : c.2.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
  have ct' : (c.2.setTask t {task with phase}).currentTask? = some {task with phase} := by
    simp [KernelData.currentTask?, cur, task?_setTask]
  have tbl : (c.2.setTask t {task with phase}).currentFileTable? = c.2.currentFileTable? := by
    simp only [KernelData.currentFileTable?, ct, ct']; rfl
  have avail : OpenLookup.Available s.external 3 := by
    rw [hs]; exact fun tab found' => room.available tab (tbl.symm.trans ((expiredSelection hist).1.symm.trans found'))
  have ret := OpenLookup.descriptors reply avail
  rcases rest with ⟨cl, -⟩ | ⟨-, hrs, wr⟩
  · have f : c.1[6].get 64 = 0 := flags
    have := cl.1
    simp only [Musl.openFlags, f] at this
    exact absurd this (by decide)
  exact ⟨t, task, phase, s, d, value, k', cur, found, hrs, ⟨k,hist,hs⟩, before, ret, wr⟩

end ProvableZdr.Llama2c.ReadCheckpoint
