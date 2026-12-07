import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeStall
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipePark
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadRetryStorage

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts Extra.KernelStop
open Receive HandlerWalks

/-- A resumed read uses the buffer of the parked scalar call. Activation, recording
the result, restoring the previous selection and the driver sweep all preserve its
copy and queue update. The observable count may exceed the saved iterator length. -/
theorem pipeReport_resume (source : ReachedSource) {h s w u es a task en file addr len total f id}
    (inv : Invariant installed h s w)
    (step : Engine.step P s (.resume pid1 a) = .next u es) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked en (.pipeRead file addr len))
    (atFile : s.external.openFiles.openFiles.get? file = some f) (target : f.target = .pipe id)
    (cap : len ≤ total) (span : ReadSpan addr.toNat total) :
    PipeReadEffect s.external u.external id addr.toNat total ((Attempt.callValue u pid1).map BitVec.toInt) ∧
      ReadStallFrame s.external u.external ((Attempt.callValue u pid1).map BitVec.toInt) := by
  have src := source inv
  let base : Context := ⟨s.external,a,[],none,Engine.cpuInfo P⟩
  let ctx := {base with failedGrowths := some []}
  let k := pipeCaller s.external task en
  let active := {ctx with kernel := k}
  let caller := {task with phase := Task.Phase.syscall en}
  let bs : List UserBuffer := [⟨addr.toNat,len⟩]
  have kind : PipeReadWait file (.pipeRead file addr len) bs len := .scalar addr len
  have off := pid1_resume_off_cpu found phase step
  have quiet := inv.endpoint.pid1Quiet.not_pending found
  have normal : a.head? ≠ some .interrupt := by
    intro head
    obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp head
    have rejected := quiet_interruptible_resume_reject rest found phase off quiet (by rfl)
    rw [rejected] at step; contradiction
  obtain ⟨opened,pipeId,q,sp,openedAt,tag,live,blocking,current,space,home,pages,_,_⟩ :=
    pipe_read_inputs inv src.machine src.extra.stop found phase kind KernelFrame.Grows.refl
  cases Option.some.inj (atFile.symm.trans openedAt)
  cases OpenTarget.pipe.inj (target.symm.trans tag)
  have row : k.task? pid1 = some caller := by simp [k,caller,pipeCaller,task?_setTask]
  have ready : BssSpaceReady k := BssSpaceReady.of_resumeKernel inv rfl rfl home
  have short := span.prefix cap
  have storage := resuming_pipe_storage (c := active) ready row (by rfl : caller.phase = .syscall en)
    file f id openedAt tag addr.toNat len short
  have files : PipeFiles file k := by
    refine ⟨⟨f,id,openedAt,tag⟩,?_,⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩⟩
    intro key f atF ep shape
    have ok := src.extra.stop.files key f atF
    rw [shape] at ok; exact ok
  have bound : len ≤ Files.maxRwCount := by
    simpa only [Nat.zero_add] using (src.extra.stop.blocked _ _ _ _ found phase (.inl rfl)).1.1
  have small : len < 2^63 := Nat.lt_of_le_of_lt bound (by decide)
  obtain ⟨r,raw,rfl⟩ := Resume.resume_cases step
  obtain ⟨v,final,wrapped,kernel⟩ := Resume.run_value raw
  change (growingStacks (withDriverReleaseOnCompletion pid1 (resumeStep pid1))).run base = .ok (v,final) at wrapped
  cases actual : (Pipe.resumeRead file bs len).run active with
  | error why =>
    have stopped := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeReadGrowth ProvableZdr.Gate.Proof.Extra.KernelStop.forward_error)
      found phase off normal kind actual
    have noGrowth : ∀ id st n rem, why ≠ .input (.grewStack id st n rem) := by
      rintro id st n rem rfl; exact storage.no_growth actual
    rw [VM.growingStacks_run_error _ base why stopped noGrowth] at wrapped; contradiction
  | ok pair =>
    obtain ⟨out,mid⟩ := pair
    have done_ := pipe_read_done (c := active) pages (by simp [active,ctx]) files openedAt tag live blocking
      rfl current space home rfl bound actual
    have tables := pipeRetry_tables openedAt tag live addr.toNat len short.1 actual
    obtain ⟨last,native,clean,pipe,bytes,observed⟩ := pipeRetry_park (ctx := ctx) found phase off quiet normal
      (fun z same => pipeRetry_held source inv found phase (same.trans tables)) actual done_
    have swept := resume_sweep_ok found native clean
    rw [VM.growingStacks_run_ok _ base last 0 swept] at wrapped
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj wrapped)
    have effect : PipeReadEffect k mid.kernel id addr.toNat total (readResult out) := by
      cases empty : q.isEmpty with
      | false => exact (nonemptyCopy_retry openedAt tag live empty _ _ short.1 actual).effect inv ready rfl live short.2 cap small
      | true => exact (emptyRead_retry openedAt tag rfl live empty _ _ actual).effect live
    have stalled := pipeStall_retry openedAt tag (rfl : k.current = some pid1) live addr.toNat len short.1 small actual
    have queues (p : PipeId) : pipeContent last.kernel p = pipeContent mid.kernel p := by
      simp only [pipeContent,KernelData.pipe?,pipe]
    have after := effect.finish (fun n _ _ => bytes n) (queues id)
    have prior (a : Nat) : gateByteData k a = gateByteData s.external a := by
      simp only [gateByteData,row,found,Option.bind_eq_bind,Option.bind_some]; rfl
    change PipeReadEffect s.external r.kernel id addr.toNat total ((Attempt.callValue {s with external := r.kernel} pid1).map BitVec.toInt)
      ∧ ReadStallFrame s.external r.kernel ((Attempt.callValue {s with external := r.kernel} pid1).map BitVec.toInt)
    rw [kernel,observed]
    refine ⟨?_,?_⟩
    · obtain ⟨copied,used,fit,avail,le,copy,keep,drop,res,pend,eof⟩ := after
      exact ⟨copied,used,fit,avail,le,copy,fun a lo hi => (keep a lo hi).trans (prior a),drop,res,pend,eof⟩
    · intro pending
      obtain ⟨kept,unchanged⟩ := stalled pending
      exact ⟨fun p => (queues p).trans (kept p),fun a => (bytes a).trans ((unchanged a).trans (prior a))⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
