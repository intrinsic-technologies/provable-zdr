import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeRetry
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ResumeCopy
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadFinish

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts Receive
open Extra.KernelStop

/-- A parked scalar pipe read uses its original checked buffer. A successful native pass
either blocks again or records the return, then releases the wait's retained pipe end. -/
theorem read_retry_layout {h s w u es a task en file addr len} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : Extra.KernelStop h s) (step : Engine.step P s (.resume pid1 a) = .next u es)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked en (.pipeRead file addr len))
    (span : ReadSpan addr.toNat len) :
    Control.ImageLayout (h ++ [⟨s,.resume pid1 a,u,es⟩]) u ∧ Control.PrivateBacking u ∧ Control.PrivateWrites u.external := by
  apply CopyMemory.layout (e := ⟨s,.resume pid1 a,u,es⟩) inv _ (resume_home inv mi step)
  let ctx : Context := ⟨s.external,a,[],some [],Engine.cpuInfo P⟩
  let k := pipeCaller s.external task en
  let active := {ctx with kernel := k}
  let caller := {task with phase := Task.Phase.syscall en}
  let bs : List UserBuffer := [⟨addr.toNat,len⟩]
  let wait := Wait.pipeRead file addr len
  have kind : PipeReadWait file wait bs len := .scalar addr len
  have off := pid1_resume_off_cpu found phase step
  have quiet := inv.endpoint.pid1Quiet.not_pending found
  have normal : a.head? ≠ some .interrupt := by
    intro head
    obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp head
    have reject := quiet_interruptible_resume_reject rest found phase off quiet (by rfl)
    rw [reject] at step; contradiction
  obtain ⟨opened,id,pipe,sp,atFile,target,live,blocking,current,space,home,pages,_,_⟩ :=
    pipe_read_inputs inv mi stop found phase kind KernelFrame.Grows.refl
  have row : k.task? pid1 = some caller := by simp [k,caller,pipeCaller,task?_setTask]
  have ready : BssSpaceReady k := BssSpaceReady.of_resumeKernel inv rfl rfl home
  have checked (c : Context) (same : c.kernel = k) :
      CopyRun c (Pipe.resumeRead file bs len) (fun _ last => ReadStorage c.kernel last.kernel) :=
    resuming_pipe_storage (same ▸ ready) (same ▸ row) (by rfl : caller.phase = .syscall en)
      file opened id (same ▸ atFile) target addr.toNat len span
  have files : PipeFiles file k := by
    refine ⟨⟨opened,id,atFile,target⟩,?_,⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩⟩
    intro key f atF ep shape
    have ok := stop.files key f atF
    rw [shape] at ok; exact ok
  obtain ⟨r,run,eq⟩ := Resume.resume_cases step
  subst u
  obtain ⟨last,v,took,sweep⟩ := resume_first_attempt (run := run) (by
    intro i st n rem failed
    cases actual : (Pipe.resumeRead file bs len).run active with
    | error why =>
      have rejected := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeReadGrowth ProvableZdr.Gate.Proof.Extra.KernelStop.forward_error)
        found phase off normal kind actual
      have eq := Except.error.inj (rejected.symm.trans failed)
      subst why; exact (checked active rfl).no_growth actual
    | ok pair =>
      obtain ⟨out,mid⟩ := pair
      have bound : len ≤ LinuxUser.Syscalls.Files.maxRwCount := by
        have args := (stop.blocked _ _ _ _ found phase (.inl rfl)).1
        exact (Nat.zero_add len) ▸ args.1
      have done_ := pipe_read_done (c := active) pages (by simp [active,ctx]) files atFile target live blocking
        rfl current space home rfl bound actual
      obtain ⟨final,native,clean⟩ := pipe_retry_finish (c := ctx) found phase off normal
        (fun _ => quiet) (body := Pipe.resumeRead file bs len) (signal := Pipe.interruptRead file)
        rfl (fun _ => rfl) actual done_
      have swept := resume_sweep_ok found native clean
      rw [swept] at failed; contradiction)
  obtain @⟨start,mid,out,committed,events,kernel,_,body,record,release,_⟩ :=
    regular_trace (ctx := ctx) found phase off quiet (op := Pipe.resumeRead file bs len) rfl trivial
      (fun ran => pipe_resume_shape _ _ _ ran) took
  have copied := (checked start kernel).ok body
  have heldStart : HeldPipe file (some pid1) start.kernel := by
    rw [kernel]
    exact ⟨rfl,⟨_,_,atFile,target⟩,files.clean⟩
  have held := HeldPipe.resumeBody bs len heldStart body
  let final := {committed with current := Resume.restoredSelection ctx.kernel committed out}
  have heldFinal : HeldPipe file final.current final := by
    cases record <;> exact ⟨rfl,held.entry,⟨held.clean.files,held.clean.vms⟩⟩
  obtain ⟨_,_,released⟩ := release_pipe_kept heldFinal _ rfl release
  have initial : CopyMemory s.external start.kernel := by rw [kernel]; exact .same rfl rfl rfl
  have kept : CopyMemory mid.kernel final := by cases record <;> exact .same rfl rfl rfl
  change CopyMemory s.external r.kernel
  rw [sweep released.noKvm]
  exact ((initial.trans copied.memory).trans kept).trans (.same released.spaces released.backing released.fileSystem)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
