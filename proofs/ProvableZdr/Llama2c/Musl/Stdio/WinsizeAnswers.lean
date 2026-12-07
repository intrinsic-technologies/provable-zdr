import LinuxUserProofs.VM.SyscallCommon

namespace ProvableZdr.Llama2c.Musl.Stdio.Winsize
open X86 LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM Ioctl.Winsize

/-- These decoder actions can only consume answers. They report a malformed
packet before stack growth or any change to user memory. -/
def Decoder {α : Type} (m : SysM α) : Prop :=
  ∀ s : Context, (∃ e, NotGrowth e ∧ m.run s=.error (.input e)) ∨
    ∃ a rest, m.run s=.ok (a,{s with answers:=rest})

private theorem pureRead {α : Type} (a : α) : Decoder (pure a) :=
  fun s => .inr ⟨a,s.answers,rfl⟩

private theorem invalid {α : Type} : Decoder (throw (.input .invalid) : SysM α) :=
  fun _ => .inl ⟨.invalid,fun _ _ _ _ => nofun,rfl⟩

private theorem next : Decoder readAnswer := by
  rintro ⟨k,ans,events,failed,cpu⟩
  cases ans with
  | nil => exact .inl ⟨.missing,fun _ _ _ _ => nofun,rfl⟩
  | cons a rest => exact .inr ⟨a,rest,rfl⟩

private theorem chain {α β : Type} {m : SysM α} {f : α → SysM β}
    (first : Decoder m) (rest : ∀ a, Decoder (f a)) : Decoder (m >>= f) := by
  intro s
  rcases first s with ⟨e,ng,bad⟩|⟨a,tail,ok⟩
  · exact .inl ⟨_,ng,by rw [StateT.run_bind,bad]; rfl⟩
  · rcases rest a {s with answers:=tail} with ⟨e,ng,bad⟩|⟨b,left,last⟩
    · exact .inl ⟨_,ng,by rw [StateT.run_bind,ok]; exact bad⟩
    · exact .inr ⟨_,left,by rw [StateT.run_bind,ok]; exact last⟩

private def field (n : Nat) : SysM (BitVec fieldBits) :=
  if n<2^fieldBits then pure (BitVec.ofNat fieldBits n) else throw (.input .invalid)

private def readField : SysM (BitVec fieldBits) := do
  let .value n ← readAnswer | throw (.input .invalid)
  field n

private theorem fieldReads (n : Nat) : Decoder (field n) := by
  unfold field; split
  · apply pureRead
  · exact invalid

private theorem readFieldReads : Decoder readField := by
  apply chain next
  intro a; cases a <;> first | exact invalid | apply fieldReads

theorem choices : Decoder Choice.read := by
  unfold Choice.read
  apply chain next
  intro answer
  cases answer <;> dsimp only
  case error e => by_cases eq : e=Errno.EIO <;> simp only [eq,↓reduceIte] <;> first | apply pureRead | exact invalid
  case value n =>
    apply chain (fieldReads n)
    intro rows
    apply chain readFieldReads
    intro cols
    apply chain readFieldReads
    intro xp
    apply chain readFieldReads
    intro yp
    apply chain next
    intro count; cases count <;> first | exact invalid | apply pureRead
  all_goals exact invalid

theorem shortFault (count reachable : Nat) : Decoder (checkShortCopyFault count reachable) := by
  unfold checkShortCopyFault
  split
  · apply chain next
    intro answer
    cases answer <;> dsimp only
    case error e => by_cases eq : e=Errno.EFAULT <;> simp [eq] <;> first | exact invalid | apply pureRead
    all_goals exact invalid
  · apply pureRead

theorem hangup (s : Context) :
    Choice.read.run {s with answers:=[.error Errno.EIO]}=.ok (.hungUp,{s with answers:=[]}) := rfl

theorem encodedLength (size : Size) : size.encode.length=8 := by
  rfl

end ProvableZdr.Llama2c.Musl.Stdio.Winsize
