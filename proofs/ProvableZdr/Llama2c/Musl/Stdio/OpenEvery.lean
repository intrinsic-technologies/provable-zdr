import ProvableZdr.Llama2c.Musl.Stdio.OpenChoice

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
open X86 LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

/-- Each live resource tuple has its corresponding path walk. The file table id,
used to install the description, belongs to the selected task. -/
def Release (k : KernelData) (a : RawArguments) (file : FileId) : Prop :=
  ∀ task proc limit space table ctx, k.currentTask?=some task → k.currentProcess?=some proc →
    (Open.nofileLimit proc).toOption=some limit → k.currentSpace?=some space → k.currentFileTable?=some table →
    k.currentFsContext?=some ctx → Nonempty (Facts k
      ⟨space,table,ctx,task.credentials,task.fileTable,limit,k.descriptorCeilingNat⟩ (Open.Arguments.decode a).toRequest file)

theorem release {s : KernelState} {tid body ckpt tok} (files : Spec.Llama2c.FilesAre s tid body ckpt tok)
    (k : KernelData) (fs : k.fileSystem=s.external.fileSystem) (mapped : k.hostFacts.fileIdentitiesMapped=.known true)
    (a : RawArguments) (flags : a.arg2=Spec.Llama2c.openFlagsRO) (token : Bool)
    (word : ∀ sp, k.currentSpace?=some sp → PathWord sp k.backing a.arg1 token) :
    Release k a (if token then tok else ckpt) := by
  intro task proc limit space table ctx _ _ _ sel _ _
  have q : (Open.Arguments.decode a).toRequest=readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode,Open.Arguments.toRequest,flags,readOnlyRequest]
  rw [q]; exact facts files k fs mapped _ _ _ token (word _ sel)

def Reply (k : KernelData) (file : FileId) (v : BitVec 64) (dst : KernelData) : Prop :=
  ∃ task r, k.currentTask?=some task ∧ k.currentFileTable?=some r.fileTable ∧
    r.fileTableId=task.fileTable ∧ Result k r file v dst

theorem Result.task {k r file v dst} (h : Result k r file v dst) : dst.currentTask?=k.currentTask? := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> rfl

theorem Result.noKvm {k r file v dst} (h : Result k r file v dst) (ok : NoKvm k) : NoKvm dst := by
  rcases h with ⟨_,_,rfl⟩ | ⟨d,_,_,rfl⟩
  · exact ok
  · refine ⟨?_,ok.vms⟩
    intro id description found obj
    change (k.openFiles.openFiles.insert k.freshOpenFile (releaseFile file)).get? id=some description at found
    rw [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; intro eq; cases eq
    · exact ok.files id description found obj

/-- Decode every raw reply packet. Resource failures retain the kernel, while a
successful reply installs exactly the read-only description for the selected inode. -/
theorem every {k a file} (ready : Ready k a) (rel : Release k a file) (ok : NoKvm k)
    (answers : List Answer) (cpu : CpuInfo) :
    (∃ err, Syscalls.execute k Open.number a answers cpu=.error (.input err)) ∨
    ∃ v dst, Reply k file v dst ∧ Syscalls.execute k Open.number a answers cpu=.ok ⟨.returns v,dst,[]⟩ := by
  obtain ⟨t,p,l,s,tab,fs,ht,hp,hl,hs,htab,hf,acc,gap⟩ := ready
  let r : Open.Resources := ⟨s,tab,fs,t.credentials,t.fileTable,l,k.descriptorCeilingNat⟩
  let args := Open.Arguments.decode a
  obtain ⟨e,ng,ran⟩ | ⟨ch,rest,ran⟩ := open_choice_every_truncation (growths:=some []) (cpu:=cpu)
    k r args.toRequest gap.1 gap.2.1 gap.2.2.1 gap.2.2.2.1 gap.2.2.2.2 answers []
  · have fail : (Open.execute args).run ⟨k,answers,[],some [],cpu⟩=.error (.input e) := by
      rw [Musl.open_run _ _ _ _ _ _ _ ht hp hl hs htab hf acc,StateT.run_bind,ran]; rfl
    have refused := growingStacks_run_refused _ ⟨k,answers,[],none,cpu⟩ _ ng fail
    refine .inl ⟨e,runOutcome_release_error k answers (Outcome.returns <$> growingStacks (Open.execute args)) _ ?_⟩
    simp only [StateT.run_map,refused]; rfl
  · obtain ⟨f⟩ := rel t p l s tab fs ht hp hl hs htab hf
    have chosen := effect f ch
    let e := Open.effect k r args.toRequest ch
    have reply : Reply k file e.value e.kernel := ⟨t,r,ht,htab,rfl,chosen⟩
    have run := Musl.acceptedChoice args _ _ _ _ _ _ ht hp hl hs htab hf acc answers rest r ch rfl ran
    have grown := growingStacks_run_ok _ ⟨k,answers,[],none,cpu⟩ _ _ run
    have body : (Outcome.returns <$> growingStacks (Open.execute args)).run ⟨k,answers,[],none,cpu⟩ =
        .ok (.returns e.value,⟨e.kernel,rest,[],none,cpu⟩) := by rw [StateT.run_map,grown]; rfl
    exact runOutcome_release_every _ reply body (chosen.noKvm ok).allKvmReferenced
      (by change e.kernel.currentTask?.isSome=true; rw [chosen.task,ht]; rfl)

theorem someReply {k a file} (ready : Ready k a) (rel : Release k a file) (ok : NoKvm k) (cpu : CpuInfo) :
    ∃ ans v dst, Reply k file v dst ∧ Syscalls.execute k Open.number a ans cpu=.ok ⟨.returns v,dst,[]⟩ := by
  obtain ⟨t,p,l,s,tab,fs,ht,hp,hl,hs,htab,hf,acc,gap⟩ := ready
  let r : Open.Resources := ⟨s,tab,fs,t.credentials,t.fileTable,l,k.descriptorCeilingNat⟩
  let args := Open.Arguments.decode a
  obtain ⟨answers,ch,ran⟩ := open_choice_exists (cpu:=cpu) k r args.toRequest gap.1
  obtain ⟨f⟩ := rel t p l s tab fs ht hp hl hs htab hf
  have chosen := effect f ch
  let e := Open.effect k r args.toRequest ch
  have run := Musl.acceptedChoice args _ _ _ _ _ _ ht hp hl hs htab hf acc answers [] r ch rfl ran
  have grown := growingStacks_run_ok _ ⟨k,answers,[],none,cpu⟩ _ _ run
  have body : (Outcome.returns <$> growingStacks (Open.execute args)).run ⟨k,answers,[],none,cpu⟩ =
      .ok (.returns e.value,⟨e.kernel,[],[],none,cpu⟩) := by rw [StateT.run_map,grown]; rfl
  exact ⟨answers,e.value,e.kernel,⟨t,r,ht,htab,rfl,chosen⟩,
    runOutcome_release_returns _ _ _ _ _ body (chosen.noKvm ok).allKvmReferenced
      (by change e.kernel.currentTask?.isSome=true; rw [chosen.task,ht]; rfl)⟩

end ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
