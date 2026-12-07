import ProvableZdr.Llama2c.Musl.Stdio.FopenFrame
import ProvableZdr.Llama2c.Musl.Stdio.FopenRoom
import ProvableZdr.Llama2c.Musl.Stdio.FopenPackets

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Context where
  caller : Call
  initial : KernelState
  entryTid : Tid
  session : List UInt8
  checkpoint : FileId
  tokenizer : FileId
  token : Bool
  E : Mallocng.HeapEnv
  H : Mallocng.HeapState
  tp : Ptr
  keep : List Range
  old : Ptr

abbrev Context.kind (a : Context) : FileKind := if a.token then .tokenizer else .checkpoint
abbrev Context.inode (a : Context) := if a.token then a.tokenizer else a.checkpoint
abbrev Context.wrap (a : Context) (c : Call) : Fdopen.Context := ⟨c,a.E,a.H,a.tp,a.keep,a.kind,a.inode,a.old⟩
theorem Context.fdEq (a : Context) : a.kind.fd=(fd a.token).toNat := by cases e : a.token <;> simp [Context.kind,e,FileKind.fd,fd]

abbrev Event := KernelState × Decision
abbrev Out := CFG.Output Value KernelData Reg.count

/-- The accepted open, with its syscall authorization, kernel result and the
two task phase changes. The userspace continuation starts in exactly m. -/
structure Reply (a : Context) (tid : Tid) (e : Event) (raw : Ptr) (m : KernelData) : Prop where
  completed : Completed tid 2 (word a.caller.args 7) raw e
  before : PhaseChanged (input a.caller) e.1.external tid
  current : e.1.external.current=some tid
  result : ∃ k, OpenEntry.Returned e.1.external a.token a.checkpoint a.tokenizer raw k ∧ PhaseChanged k m tid

/-- The entry layout and allocator geometry required at the actual __fdopen call. -/
structure Ready (a : Context) : Prop where
  layout : OpenEntry.Room a.caller
  ret : a.caller.Returnable
  errno : ErrorRoom a.caller
  clear : a.caller.args[22].get 1=0
  files : Spec.Llama2c.FilesAre a.initial a.entryTid a.session a.checkpoint a.tokenizer
  fs : a.caller.mem.fileSystem=a.initial.external.fileSystem
  resources : Nonempty (OpenEntry.KernelRoom (input a.caller) (word a.caller.args 7) a.token)
  quiet : Musl.CallsReady a.caller.mem
  unarmed : NoArmedTimer a.caller.mem
  allocate : ∀ tid e v m inner, Reply a tid e (fd a.token) m → Saved a.caller v → ReplyMemory a.caller m → NoArmedTimer m →
    DescriptorIs m a.kind.fd (.file a.inode) → Child a.caller inner (spilled v m) a.token →
    inner.args[22].get 1=0 → Fdopen.Ready (a.wrap inner) ∧ OuterWords a.caller (a.wrap inner)

/-- The failure cleanup removes the selected descriptor from its live table. -/
structure Closed (a : Context) (tid : Tid) (e : Event) (m final_ : KernelData) : Prop where
  completed : Completed tid 3 (fd a.token) 0 e
  before : PhaseChanged m e.1.external tid
  current : e.1.external.current=some tid
  effect : ∃ args k, args.arg1=fd a.token ∧ CloseOutcome e.1.external args 0 k ∧ PhaseChanged k final_ tid
  table : final_.currentFileTable?=e.1.external.currentFileTable?.map (·.erase (fd a.token).toNat)

inductive Result (a : Context) (tid : Tid) (o : Out) : List Event → Prop where
  | denied {e v m raw} : Reply a tid e raw m → Musl.ErrorResult raw → word v 0=raw → Saved a.caller v →
      word o.values 0=0 → KeptBytes m o.store (normRanges v m) →
      memLoad o.store (Musl.errnoSlot (spilled v m) (word v 53)) 32=(-raw).setWidth 32 → o.values[22].get 1=0 → Result a tid o [e]
  | opened {e m v inner mid rs} : Reply a tid e (fd a.token) m → Saved a.caller v →
      Child a.caller inner (spilled v m) a.token → Fdopen.Outcome (a.wrap inner) mid tid rs →
      word mid.values 0≠0 → word o.values 0=word mid.values 0 → o.store=mid.store → o.values[22].get 1=0 → Result a tid o (e::rs)
  | failed {e m v inner mid rs close} : Reply a tid e (fd a.token) m → Saved a.caller v →
      Child a.caller inner (spilled v m) a.token → Fdopen.Outcome (a.wrap inner) mid tid rs →
      word mid.values 0=0 → Closed a tid close mid.store o.store → word o.values 0=0 → o.values[22].get 1=0 → Result a tid o (e::rs++[close])

/-- Every public return can enter the next direction-sensitive libc call. -/
theorem Result.df {a tid o rs} (h : Result a tid o rs) : o.values[22].get 1=0 := by
  cases h <;> assumption

def spec (tid : Tid) : CallsSpec where
  Ctx := Context
  pre a v m := a.caller.Holds v m ∧ a.caller.mem.current=some tid ∧ Ready a
  post a o rs := a.caller.Returns o ∧ Result a tid o rs

theorem Result.allowed {a tid o rs} (h : Result a tid o rs) :
    ∀ e∈rs, ∀ answers, e.2=.reply answers → ∀ c, Ladder.completedSyscall Spec.P e.1 answers=some c → Spec.Llama2c.TtyCallOk tid e.1 c := by
  intro e he ans packet c done_
  cases h with
  | denied open_ _ _ _ _ _ _ =>
    obtain rfl := List.mem_singleton.mp he; exact (open_.completed.recorded _ packet _ done_).1
  | opened open_ _ _ child _ _ _ =>
    rcases List.mem_cons.mp he with rfl|inside
    · exact (open_.completed.recorded _ packet _ done_).1
    · exact (child.2.1.allowed _ inside _ packet _ done_).1
  | failed open_ _ _ child _ cleanup _ =>
    rcases List.mem_cons.mp he with rfl|inside
    · exact (open_.completed.recorded _ packet _ done_).1
    · rcases List.mem_append.mp inside with heap|last
      · exact (child.2.1.allowed _ heap _ packet _ done_).1
      · obtain rfl := List.mem_singleton.mp last; exact (cleanup.completed.recorded _ packet _ done_).1

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
