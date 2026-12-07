import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

structure TimerReply (a : Context) (tid : Tid) (e : Event) (raw : Ptr) (m : KernelData) : Prop where
  completed : Completed tid 2 (word a.caller.args 7) raw e
  before : ∃ start, TimersExpired (input a.caller) start ∧ PhaseChanged start e.1.external tid
  current : e.1.external.current = some tid
  result : ∃ k, OpenEntry.Returned e.1.external a.token a.checkpoint a.tokenizer raw k ∧ PhaseChanged k m tid

structure TimerClosed (tid : Tid) (token : Bool) (e : Event) (m final_ : KernelData) : Prop where
  completed : Completed tid 3 (fd token) 0 e
  before : ∃ start, TimersExpired m start ∧ PhaseChanged start e.1.external tid
  effect : ∃ args k, args.arg1 = fd token ∧ CloseOutcome e.1.external args 0 k ∧ PhaseChanged k final_ tid
  table : final_.currentFileTable? = e.1.external.currentFileTable?.map (·.erase (fd token).toNat)

inductive TimerResult (a : Context) (tid : Tid) (o : Out) : List Event → Prop where
  | denied {e v m raw nominal} : TimerReply a tid e raw m → Musl.ErrorResult raw → word v 0 = raw →
      Saved a.caller v → word o.values 0 = 0 → KeptBytes m nominal (normRanges v m) →
      memLoad nominal (Musl.errnoSlot (spilled v m) (word v 53)) 32 = (-raw).setWidth 32 →
      TimersExpired nominal o.store → TimerResult a tid o [e]
  | opened {e m v inner mid rs} : TimerReply a tid e (fd a.token) m → Saved a.caller v →
      Child a.caller inner (spilled v m) a.token → (Fdopen.timerSpec tid).post (a.wrap inner) mid rs →
      word mid.values 0 ≠ 0 → word o.values 0 = word mid.values 0 → TimersExpired mid.store o.store →
      TimerResult a tid o (e::rs)
  | failed {e m v inner mid rs close nominal} : TimerReply a tid e (fd a.token) m → Saved a.caller v →
      Child a.caller inner (spilled v m) a.token → (Fdopen.timerSpec tid).post (a.wrap inner) mid rs →
      word mid.values 0 = 0 → TimerClosed tid a.token close mid.store nominal → word o.values 0 = 0 →
      TimersExpired nominal o.store → TimerResult a tid o (e::rs++[close])

/-- Both release file paths use the same wrapper. Each supplies the read-only lookup
    for its own inode, including after an expiry and syscall entry. -/
structure TimerReady (a : Context) : Prop where
  layout : OpenEntry.Room a.caller
  ret : a.caller.Returnable
  errno : ErrorRoom a.caller
  clear : a.caller.args[22].get 1=0
  resources : Nonempty (OpenEntry.KernelRoom (input a.caller) (word a.caller.args 7) a.token)
  quiet : Musl.CallsReady a.caller.mem
  lookup : ∀ k v, k.fileSystem = a.caller.mem.fileSystem → OpenEntry.Request a.caller v →
    OpenEntry.KernelRoom k (word a.caller.args 7) a.token →
    OpenLookup.Ready k (callArguments v) ∧ OpenLookup.Release k (callArguments v) a.inode
  allocate : ∀ tid e v m inner, TimerReply a tid e (fd a.token) m → Saved a.caller v → ReplyMemory a.caller m →
    DescriptorIs m a.kind.fd (.file a.inode) → Child a.caller inner (spilled v m) a.token →
    inner.args[22].get 1 = 0 → Fdopen.TimerReady (a.wrap inner) ∧ OuterWords a.caller (a.wrap inner)

def timerSpec (tid : Tid) : CallsSpec where
  Ctx := Context
  pre a v m := a.caller.Holds v m ∧ a.caller.mem.current = some tid ∧ TimerReady a
  post a o rs := a.caller.Returns o ∧ o.values[22].get 1 = 0 ∧ TimerResult a tid o rs

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
