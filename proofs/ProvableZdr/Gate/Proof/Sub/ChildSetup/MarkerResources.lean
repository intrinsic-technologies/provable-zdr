import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeEdits
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ReleasePipes
import ProvableZdr.Gate.Proof.Machine.Extra.DupChannels

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop Extra.KernelStop.IoFrames
open Quiet.Handlers

/-- A status write may change the state of an epoll description watching the
pipe. All pipe descriptions and the task's descriptor and cwd slots survive. -/
structure MarkerResources (k u : KernelData) : Prop where
  tables : u.fileTables = k.fileTables
  contexts : u.fsContexts = k.fsContexts
  tasks : ∀ id, (u.task? id).map (fun t => (t.fileTable, t.fsContext)) = (k.task? id).map (fun t => (t.fileTable, t.fsContext))
  pipes : ∀ id f p, k.openFiles.openFiles.get? id = some f → f.target = .pipe p →
    u.openFiles.openFiles.get? id = some f

theorem MarkerResources.refl (k : KernelData) : MarkerResources k k :=
  ⟨rfl,rfl,fun _ => rfl,fun _ _ _ hit _ => hit⟩

theorem MarkerResources.trans {k m u} (a : MarkerResources k m)
    (b : MarkerResources m u) : MarkerResources k u :=
  ⟨b.tables.trans a.tables,b.contexts.trans a.contexts,fun id => (b.tasks id).trans (a.tasks id),
    fun id f p hit kind => b.pipes id f p (a.pipes id f p hit kind) kind⟩

private theorem pipeResources {k u} (edit : PipeEdit k u) : MarkerResources k u := by
  induction edit with
  | refl | store => exact ⟨rfl,rfl,fun _ => rfl,fun _ _ _ hit _ => hit⟩
  | epolls k f =>
    exact ⟨rfl,rfl,fun _ => rfl,fun _ _ _ hit kind => (ExecIsolation.mapEpolls_pipe _ f kind).2 hit⟩
  | @block k tid t entry wait cur found phase =>
    refine ⟨rfl,rfl,?_,fun _ _ _ hit _ => hit⟩
    intro id
    rw [task?_setTask]
    split <;> first | rfl | subst id; rw [found]; rfl
  | @queue k tid info cur number =>
    refine ⟨rfl,rfl,?_,fun _ _ _ hit _ => hit⟩
    intro id
    rw [task?_modifyTask]
    split <;> first | rfl | subst id; cases k.task? tid <;> rfl
  | trans _ _ a b => exact a.trans b

/-- The scalar write body uses the pipe selected at its source. Preserve the
full descriptions at the method boundary before applying the driver sweep. -/
private theorem writeResources {ctx last : Context} {v} (args : Files.Write.Arguments)
    (nf : PipeFd args.descriptor.toNat ctx.kernel)
    (ran : (Files.Write.execute args).run ctx = .ok (v,last)) (alive : v ≠ .exits) :
    MarkerResources ctx.kernel last.kernel := by
  unfold Files.Write.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table,c1,tableRun,tail⟩ := Walk.run_bind_ok tail
  obtain ⟨rfl,found⟩ := Transfers.run_getFileTable tableRun
  obtain ⟨space,c2,spaceRun,tail⟩ := Walk.run_bind_ok tail
  obtain ⟨d,c3,fdRun,tail⟩ := Walk.run_bind_ok tail
  have kernel := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fdRun).trans
    (ProvableZdr.Gate.Proof.Walk.Reads.space spaceRun)
  cases d with
  | none => cases tail; exact kernel ▸ MarkerResources.refl _
  | some d =>
    dsimp only at tail
    have fdEq := Transfers.run_descriptorContext fdRun
    obtain ⟨id,pipe⟩ := nf table d.entry d.openFile found (fdEq ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨choice,c4,checked,tail⟩ := Walk.run_bind_ok tail
    have k4 := (Transfers.checkedWrite _ _ _ _ checked).trans kernel
    cases choice with
    | error err => cases tail; exact k4 ▸ MarkerResources.refl _
    | ok access =>
      change (Files.FileOperations.write d space args.buffer args.count access).run c4 = .ok (v,last) at tail
      unfold Files.FileOperations.write at tail
      split at tail <;> try (rename_i kind; rw [pipe] at kind; contradiction)
      exact k4 ▸ pipeResources (PipeEdit.scalar _ _ _ _ _ tail alive)

theorem marker_resources {k : KernelData} {raw answers r cpu}
    (target : PipeFd (raw.arg1.setWidth 32).toNat k) (clean : VM.NoKvm k)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) (alive : r.outcome ≠ .exits) :
    MarkerResources k r.kernel := by
  let action := Files.Write.execute (Files.Write.Arguments.decode raw)
  have which : catalog.lookup 1 = some (fun a => growingStacks (Files.Write.execute (.decode a))) := rfl
  obtain ⟨last,completed,result⟩ := execute_handler which (fun ok =>
    (sn_growingOf (NoFileFd (raw.arg1.setWidth 32).toNat) (fun _ id start count perm kind h => h.grow id start count perm kind)
      (fun nf done_ => sn_writeNoFile (Files.Write.Arguments.decode raw) nf done_) target.noFile ok).2 clean) ran
  rw [result]
  apply Contracts.Attempt.growing_stacks_post action
    (fun g => MarkerResources k g ∧ PipeFd (raw.arg1.setWidth 32).toNat g)
    (fun v u => v ≠ .exits → MarkerResources k u) _ _ ⟨.refl _,target⟩ completed alive
  · intro c v next held body live
    exact held.1.trans (writeResources _ held.2 body live)
  · intro g id start count perm kind held
    refine ⟨held.1.trans ?_,held.2.grow id start count perm kind⟩
    unfold StackGrowth.grow
    split <;> exact ⟨rfl,rfl,fun _ => rfl,fun _ _ _ hit _ => hit⟩

/-- Descheduling a blocked caller only refreshes its rseq bit. -/
theorem MarkerResources.park {k u : KernelData} (rows : MarkerResources k u) (tid : Tid) :
    MarkerResources k {Rseq.scheduleRefreshFor u tid with current := none} := by
  apply rows.trans
  refine ⟨rfl,rfl,?_,fun _ _ _ hit _ => hit⟩
  intro id
  change ((Rseq.scheduleRefreshFor u tid).task? id).map _ = _
  unfold Rseq.scheduleRefreshFor
  rw [task?_modifyTask]
  split <;> first | rfl | subst id; cases u.task? tid <;> rfl

open Extra ChildTrack LinuxUserPrelude in
theorem MarkerResources.setup {s u : KernelState} {tid p j} (rows : MarkerResources s.external u.external)
    (table : SetupTable s tid j) (channels : SetupChannels s tid p j) :
    (∀ n, descriptorId u tid n = descriptorId s tid n) ∧ SetupTable u tid j ∧ SetupChannels u tid p j := by
  obtain ⟨t,tab,fi,fo,a,b,input,output,found,tabled,getI,pipeI,modeI,getO,pipeO,rest⟩ := table
  have eq := rows.tasks tid
  rw [found,Option.map_some] at eq
  obtain ⟨after,hit,last⟩ := Option.map_eq_some_iff.mp eq
  have files := congrArg Prod.fst last
  have fs := congrArg Prod.snd last
  change after.fileTable = t.fileTable at files
  change after.fsContext = t.fsContext at fs
  have idEq (n) : descriptorId u tid n = descriptorId s tid n := by
    simp only [descriptorId,hit,found,Option.bind_eq_bind,Option.bind_some,files,KernelData.fileTable?,rows.tables]
  have descriptor {n pipe mode} (old : descriptorFile? s tid n = some (Llama2c.pipeFile pipe mode)) :
      descriptorFile? u tid n = some (Llama2c.pipeFile pipe mode) := by
    simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at old ⊢
    obtain ⟨_,src,table,look,e,slot,file⟩ := old
    cases Option.some.inj (found.symm.trans src)
    exact ⟨after,hit,table,by simpa only [KernelData.fileTable?,rows.tables,files] using look,
      e,slot,rows.pipes _ _ _ file rfl⟩
  obtain ⟨⟨_,root,atTask,atFs,zero⟩,inp,out,status,flag⟩ := channels
  cases Option.some.inj (found.symm.trans atTask)
  exact ⟨idEq,⟨after,tab,fi,fo,a,b,input,output,hit,by simpa only [KernelData.fileTable?,rows.tables,files] using tabled,
      rows.pipes _ _ _ getI pipeI,pipeI,modeI,rows.pipes _ _ _ getO pipeO,pipeO,rest⟩,
    ⟨after,root,hit,by simpa only [KernelData.fsContext?,rows.contexts,fs] using atFs,zero⟩,
    descriptor inp,descriptor out,descriptor status,by
      simpa only [descriptorCloexec,hit,found,Option.bind_eq_bind,Option.bind_some,files,KernelData.fileTable?,rows.tables] using flag⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
