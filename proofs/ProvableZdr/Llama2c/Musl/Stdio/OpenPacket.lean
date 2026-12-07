import ProvableZdr.Llama2c.Musl.Stdio.OpenCpu

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
open X86 LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

/-- The open interpreter gives the same result on the VM profile CPU and the
CPU used by the release trace recorder. Both consume the identical packet. -/
theorem cpu {k a file} (ready : Ready k a) (rel : Release k a file) (ok : NoKvm k)
    (answers : List Answer) (cpu₁ cpu₂ : CpuInfo) :
    Syscalls.execute k Open.number a answers cpu₁=Syscalls.execute k Open.number a answers cpu₂ := by
  obtain ⟨t,p,l,s,tab,fs,ht,hp,hl,hs,htab,hf,acc,gap⟩ := ready
  let r : Open.Resources := ⟨s,tab,fs,t.credentials,t.fileTable,l,k.descriptorCeilingNat⟩
  let args := Open.Arguments.decode a
  have parser := OpenCpu.choice k r args.toRequest ⟨k,answers,[],some [],cpu₁⟩
  obtain ⟨e,ng,ran⟩ | ⟨ch,rest,ran⟩ := open_choice_every_truncation (growths:=some []) (cpu:=cpu₁)
    k r args.toRequest gap.1 gap.2.1 gap.2.2.1 gap.2.2.2.1 gap.2.2.2.2 answers []
  · have parse (μ : CpuInfo) : (Open.Choice.read k r args.toRequest).run ⟨k,answers,[],some [],μ⟩=.error (.input e) := by
      have h := parser μ; dsimp only at h; rw [ran] at h; exact h
    have refuse (μ : CpuInfo) : Syscalls.execute k Open.number a answers μ=.error (.input e) := by
      have fail : (Open.execute args).run ⟨k,answers,[],some [],μ⟩=.error (.input e) := by
        rw [Musl.open_run _ _ _ _ _ _ _ ht hp hl hs htab hf acc,StateT.run_bind,parse μ]; rfl
      have no := growingStacks_run_refused _ ⟨k,answers,[],none,μ⟩ _ ng fail
      apply runOutcome_release_error k answers (Outcome.returns <$> growingStacks (Open.execute args))
      simp only [StateT.run_map,no]; rfl
    exact (refuse cpu₁).trans (refuse cpu₂).symm
  · obtain ⟨f⟩ := rel t p l s tab fs ht hp hl hs htab hf
    have chosen := effect f ch
    let e := Open.effect k r args.toRequest ch
    have parse (μ : CpuInfo) : (Open.Choice.read k r args.toRequest).run ⟨k,answers,[],some [],μ⟩=
        .ok (ch,⟨k,rest,[],some [],μ⟩) := by
      have h := parser μ; dsimp only at h; rw [ran] at h; exact h
    have result (μ : CpuInfo) : Syscalls.execute k Open.number a answers μ=
        (if rest=[] then .ok ⟨.returns e.value,e.kernel,[]⟩ else .error (.input .extra)) := by
      have run := Musl.acceptedChoice args _ _ _ _ _ _ ht hp hl hs htab hf acc answers rest r ch rfl (parse μ)
      have grown := growingStacks_run_ok _ ⟨k,answers,[],none,μ⟩ _ _ run
      have body : (Outcome.returns <$> growingStacks (Open.execute args)).run ⟨k,answers,[],none,μ⟩ =
          .ok (.returns e.value,⟨e.kernel,rest,[],none,μ⟩) := by rw [StateT.run_map,grown]; rfl
      exact runOutcome_release_rest k e.kernel answers rest _ e.value body (chosen.noKvm ok).allKvmReferenced
        (by change e.kernel.currentTask?.isSome=true; rw [chosen.task,ht]; rfl)
    exact (result cpu₁).trans (result cpu₂).symm

end ProvableZdr.Llama2c.Musl.Stdio.OpenLookup

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenEntry
open X86 LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

theorem sameCpu {s₀ : KernelState} {tid body ckpt tok k token c v} (files : Spec.Llama2c.FilesAre s₀ tid body ckpt tok)
    (req : Request c v) (env : KernelRoom k (word c.args 7) token) (fs : k.fileSystem=s₀.external.fileSystem)
    (answers : List Answer) (a b : CpuInfo) :
    Syscalls.execute k (callNumber v) (callArguments v) answers a=Syscalls.execute k (callNumber v) (callArguments v) answers b := by
  have path : OpenLookup.PathWord env.space k.backing (callArguments v).arg1 token := by rw [req.path]; exact env.path
  have ready := OpenLookup.readyForMode files k fs env.mapped env.current env.process env.descriptorLimit env.selected
    env.descriptors env.cwd (callArguments v) req.flags token path
  have rel := OpenLookup.release files k fs env.mapped (callArguments v) req.flags token (by intro sp sel; cases env.selected.symm.trans sel; exact path)
  rw [req.number]; exact OpenLookup.cpu ready rel env.noKvm answers a b

end ProvableZdr.Llama2c.Musl.Stdio.OpenEntry
