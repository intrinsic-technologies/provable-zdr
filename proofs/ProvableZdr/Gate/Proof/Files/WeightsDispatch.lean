import ProvableZdr.Gate.Proof.Files.WeightsHandler
import ProvableZdr.Gate.Proof.Files.WriteDescriptorResult
import ProvableZdr.Gate.Proof.Files.WeightsReturn
import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.Proof.ReceiveWeightsWrite

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Identify the open file at the fd used by the descriptor dispatcher. -/
def WriteDescription (k : KernelData) (fd : Nat) (f : OpenFile) : Prop :=
  ∀ table, k.currentFileTable? = some table → ∀ d : DescriptorContext k table,
    d.descriptor = fd → d.openFile = f

theorem weights_reply_description {s u answers es c}
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (desc : Receive.WeightsFileDescriptor ⟨s,.reply answers,u,es⟩ c) :
    ∃ f, (Edge.mk s (.reply answers) u es).callFile c = some f ∧ f.target = .file 7 ∧
      WriteDescription s.external (c.args.arg1.setWidth 32).toNat f := by
  obtain ⟨f,got,model⟩ := desc
  refine ⟨f,got,model,?_⟩
  intro table found d number
  have current : s.external.current = some c.tid := actor_of_call call
  unfold KernelData.currentFileTable? KernelData.currentTask? at found
  simp only [current,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨t,task,tab⟩ := found
  have entry := d.descriptorPresent
  rw [number] at entry
  change descriptorFile? s c.tid _ = some f at got
  simp only [descriptorFile?,task,tab,entry,d.openFilePresent,bind,Option.bind] at got
  exact Option.some.inj got

private theorem body {first : Nat} {f : OpenFile} {args : Write.Arguments} {ctx last : Context} {v}
    (old : WeightsStorage first ctx.kernel) (ro : modelReadOnly ctx.kernel) (target : f.target = .file 7)
    (desc : WriteDescription ctx.kernel args.descriptor.toNat f)
    (ran : (Write.execute args).run ctx = .ok (v,last)) :
    ∃ result, v = .returns result ∧ (WeightsResultBound ctx.kernel f result →
      WeightsStorage first last.kernel ∧ WeightsFileFrame first ctx.kernel last.kernel) := by
  let pre := weightsProperty first ctx.kernel
  let post := fun val fs store => WeightsResultBound ctx.kernel f val → pre fs store
  obtain ⟨result,out,after⟩ := WriteActions.descriptor_result (pre := pre) (post := post) args
    (fun _ _ good _ => good) (fun table tab d fd => by
      have file := desc table tab d fd
      have id : d.openFile.target = .file 7 := file ▸ target
      refine ⟨⟨7,id⟩,fun space => ?_⟩
      intro start finish out prior ran
      obtain ⟨n,tag,good⟩ := weights_file_result old ro d id space args.buffer args.count prior ran
      exact ⟨n,tag,fun bound => good (file ▸ bound)⟩)
    (weightsProperty_of_frame old (.refl _)) ran
  exact ⟨result,out,fun bound => frame_of_weightsProperty (after bound)⟩

theorem WriteDescription.grow {k f fd} (desc : WriteDescription k fd f) (sid start n perms kind) :
    WriteDescription (StackGrowth.grow k sid start n perms kind) fd f := by
  unfold StackGrowth.grow
  split <;> intro table found d actual <;>
    exact desc table found ⟨_,_,_,d.descriptorPresent,d.openFilePresent⟩ actual

private theorem retry {first : Nat} {f : OpenFile} (args : Write.Arguments) {ctx last : Context} {v}
    (old : WeightsStorage first ctx.kernel) (ro : modelReadOnly ctx.kernel) (target : f.target = .file 7)
    (desc : WriteDescription ctx.kernel args.descriptor.toNat f)
    (ran : (growingStacks (Write.execute args)).run ctx = .ok (v,last)) :
    ∃ result, v = .returns result ∧ (WeightsResultBound ctx.kernel f result →
      WeightsStorage first last.kernel ∧ WeightsFileFrame first ctx.kernel last.kernel) := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at old ro desc ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · generalize grownEq : StackGrowth.grow state _ _ _ _ _ = next at ran
        have grown : WeightsStorage first next ∧ WeightsFileFrame first state next := by
          rw [←grownEq]; exact weights_grow old ..
        have ro' : modelReadOnly next := fun md found => ro md ((grown.2.metadata 7).symm.trans found)
        have desc' : WriteDescription next args.descriptor.toNat f := by rw [←grownEq]; exact desc.grow _ _ _ _ _
        obtain ⟨value,out,keep⟩ := ih next grown.1 ro' desc' _ ran
        refine ⟨value,out,fun fits => ?_⟩
        have same : next.fileSystem = state.fileSystem := by
          rw [←grownEq]; unfold StackGrowth.grow; split <;> rfl
        have fit' : WeightsResultBound next f value := by
          intro pos eq
          apply fits pos
          simpa only [writePosition?,same] using eq
        obtain ⟨store,frame⟩ := keep fit'
        exact ⟨store,grown.2.trans frame⟩
      · contradiction
    · rename_i value mid handler
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact body old ro target desc handler
    · contradiction

/-- Invert a completed SYS_write whose resolved handler returned a value.
The recorded intermediate context is the input to the actual driver sweep. -/
theorem write_dispatch_return {k : KernelData} {raw : RawArguments} {answers cpu r}
    {property : BitVec 64 → KernelData → Prop}
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r)
    (returns : ∀ {out last}, (growingStacks (Write.execute (Write.Arguments.decode raw))).run
      ⟨k,answers,[],none,cpu⟩ = .ok (out,last) → ∃ v, out = .returns v ∧ property v last.kernel) :
    ∃ v last space post, (growingStacks (Write.execute (Write.Arguments.decode raw))).run
      ⟨k,answers,[],none,cpu⟩ = .ok (.returns v,last) ∧ property v last.kernel ∧
      r.outcome = .returns v ∧ (Driver.releaseUnheld space).run last = .ok ((),post) ∧ r.kernel = post.kernel := by
  have which : catalog.lookup 1 = some (fun raw => growingStacks (Write.execute (Write.Arguments.decode raw))) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair actual
  obtain ⟨out,last⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at actual
  obtain ⟨intermediate,mid,handler,rest⟩ := sysm_bind_ok actual
  obtain ⟨v,rfl,kept⟩ := returns handler
  obtain ⟨task,pre,taskRan,releaseThen⟩ := sysm_bind_ok rest
  unfold getCurrentTask at taskRan
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at taskRan
  split at taskRan <;> try contradiction
  cases taskRan
  obtain ⟨⟨⟩,post,sweep,finished⟩ := sysm_bind_ok releaseThen
  cases finished
  exact ⟨v,mid,_,_,handler,kept,rfl,sweep,rfl⟩

/-- An actual SYS_write dispatch, including stack retries and the driver
sweep, preserves every byte on pages below `first` for the count Linux returned. -/
theorem weights_write_dispatch {k : KernelData} {raw : RawArguments} {first answers cpu r} {f : OpenFile}
    (old : WeightsStorage first k) (ro : modelReadOnly k) (target : f.target = .file 7)
    (desc : WriteDescription k (raw.arg1.setWidth 32).toNat f)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) :
    ∃ value, r.outcome = .returns value ∧ (WeightsResultBound k f value →
      WeightsStorage first r.kernel ∧ WeightsFileFrame first k r.kernel) := by
  obtain ⟨v,last,space,post,_,keep,out,sweep,eq⟩ := write_dispatch_return
    (property := fun value next => WeightsResultBound k f value →
      WeightsStorage first next ∧ WeightsFileFrame first k next)
    ran (fun body => retry _ old ro target desc body)
  rw [eq]
  refine ⟨_,out,fun bound => ?_⟩
  obtain ⟨store,written⟩ := keep bound
  obtain ⟨final,clean⟩ := weights_driver_release store sweep
  exact ⟨final,written.trans clean⟩

end ProvableZdr.Gate.Proof.Files
