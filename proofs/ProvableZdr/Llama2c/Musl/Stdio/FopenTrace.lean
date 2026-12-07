import ProvableZdr.Llama2c.Musl.Stdio.FopenCleanup

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

def Recorded (tid : Tid) (number : Nat) (r : KernelState × Decision) : Prop :=
  ∀ answers, r.2=.reply answers → ∀ c, Ladder.completedSyscall Spec.P r.1 answers=some c →
    Spec.Llama2c.TtyCallOk tid r.1 c ∧ c.number=number

theorem recorded {x : VM.State image} {tid f site cont s v} (p : PendingCall x tid f site cont s v)
    (ok : Spec.Llama2c.ttyArgsOk (callNumber v).toNat (callArguments v)=true)
    (path : (callNumber v).toNat=Spec.Llama2c.SYS_open → Spec.Llama2c.OpenPathOk x.machine (callArguments v).arg1)
    (answers : List Answer) : Recorded tid (callNumber v).toNat (x.machine,.reply answers) := by
  intro other eq c completed
  cases eq
  obtain ⟨task,e,found,phase,num,args,_⟩ := p.engine
  unfold Ladder.completedSyscall at completed
  simp only [p.current,bind,Option.bind,found,phase,num,args] at completed
  split at completed
  · contradiction
  · split at completed <;> try contradiction
    split at completed <;> try contradiction
    split at completed <;> try contradiction
    all_goals cases completed; exact ⟨⟨rfl,ok,path⟩,rfl⟩

theorem phaseDescriptor {a b tid fd target} (phase : PhaseChanged a b tid) (cur : a.current=some tid)
    (desc : DescriptorIs a fd target) : DescriptorIs b fd target := by
  obtain ⟨tab,entry,desc,table,slot,seen,type⟩ := desc
  refine ⟨tab,entry,desc,(Close.phase_table phase cur).trans table,slot,?_,type⟩
  have files := congrArg KernelData.openFiles phase.eq_tasks
  change b.openFiles=a.openFiles at files
  rw [files]; exact seen

theorem openRecord {x : VM.State image} {tid s v c token} (r : OpenEntry.Request c v)
    (p : PendingCall x tid "fopen" 4 5 s v) (room : OpenEntry.KernelRoom x.machine.external (word c.args 7) token)
    (answers : List Answer) : Recorded tid 2 (x.machine,.reply answers) := by
  have path : Spec.Llama2c.OpenPathOk x.machine (callArguments v).arg1 := r.path ▸ OpenEntry.pathOk room.selected room.path
  have trace := recorded p r.argsOk (fun _ => path) answers
  rw [r.number] at trace; exact trace

theorem closeRecord {x : VM.State image} {tid s c token v} (r : Cleanup c v token)
    (p : PendingCall x tid "fopen" 17 18 s v) (answers : List Answer) : Recorded tid 3 (x.machine,.reply answers) := by
  have ok : Spec.Llama2c.ttyArgsOk (callNumber v).toNat (callArguments v)=true := by
    rw [r.number]; change Spec.Llama2c.fdIn (callArguments v).arg1 [3,4]=true; rw [r.arg]; cases token <;> decide
  have trace := recorded p ok (fun h => by rw [r.number] at h; contradiction) answers
  rw [r.number] at trace; exact trace

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
