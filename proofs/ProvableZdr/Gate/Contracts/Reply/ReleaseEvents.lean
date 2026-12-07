import ProvableZdr.Gate.Contracts.Reply.HandlerEvents
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls

/-- No raw packet sends bytes through a stream socket. A close, shutdown or reset is allowed. -/
def NoStreams (es : List Event) : Prop := ∀ id bytes, Event.socketOutput id (.stream bytes) ∉ es

theorem NoStreams.nil : NoStreams [] := by intro id bytes; simp

theorem NoStreams.append {xs ys} (a : NoStreams xs) (b : NoStreams ys) : NoStreams (xs ++ ys) := by
  intro id bytes
  simpa only [List.mem_append,not_or] using And.intro (a id bytes) (b id bytes)

theorem NoStreams.observed {es} (raw : NoStreams es) (id bytes) :
    SocketOp.stream id bytes ∉ es.filterMap installed.vsock.output := by
  intro seen
  obtain ⟨ev,member,emitted⟩ := List.mem_filterMap.mp seen
  cases ev <;> try contradiction
  rename_i sock output
  cases output <;> first | exact raw _ _ member | simp [installed,vsockAPI] at emitted

/-- A release emits only `vsockClose` outputs (`LinuxLemmas.Close.releaseOutputs`). -/
theorem outputs_no_stream (before after : KernelData) :
    NoStreams (KernelData.releaseOutputs before after) := by
  intro id bytes mem
  obtain ⟨_, eq, -⟩ := KernelData.mem_releaseOutputs mem
  cases eq

theorem release_no_stream {k u : KernelData} {fd es}
    (ran : k.releaseOpenFileCheckedE fd = .ok (u,es)) : NoStreams es := by
  obtain ⟨-, -, rfl⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  exact outputs_no_stream _ _

/-- The operation preserves the absence of stream packets, starting in a kernel satisfying its site condition. -/
def PreservesNoStreams {α : Type} (site : KernelData → Prop) (op : SysM α) : Prop :=
  ∀ {ctx v last}, site ctx.kernel → op.run ctx = .ok (v,last) → NoStreams ctx.events → NoStreams last.events

namespace PreservesNoStreams
theorem quiet {α site} {op : SysM α} (keep : HandlerEvents.KeepsEvents op) : PreservesNoStreams site op := by
  intro ctx v last _ ran old
  exact keep ran ▸ old

theorem bind {α β : Type} {site} {op : SysM α} {f : α → SysM β}
    (first : PreservesNoStreams site op)
    (retain : ∀ {ctx v mid}, site ctx.kernel → op.run ctx = .ok (v,mid) → site mid.kernel)
    (next : ∀ x, PreservesNoStreams site (f x)) : PreservesNoStreams site (op >>= f) := by
  intro ctx v last siteAt ran old
  obtain ⟨x,mid,firstRun,rest⟩ := Attempt.run_bind_ok ran
  exact next x (retain siteAt firstRun) rest (first siteAt firstRun old)

theorem growing {α : Type} {site : KernelData → Prop} {op : SysM α}
    (stable : ∀ k id start count perms kind, site k → site (StackGrowth.grow k id start count perms kind))
    (keep : PreservesNoStreams site op) : PreservesNoStreams site (growingStacks op) := by
  intro ctx v last prior ran before
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize hf : ctx.answers.length + 1 = fuel at ran
  generalize hk : ctx.kernel = k at ran prior
  generalize ha : ctx.answers = ans at ran
  clear hf hk ha
  induction fuel generalizing k ans with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran <;> first | exact ih _ (stable _ _ _ _ _ _ prior) _ ran | contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keep (last := mid) (ctx := ⟨k,ans,ctx.events,some [],ctx.cpu⟩) prior ok before
    · contradiction
end PreservesNoStreams

end ProvableZdr.Gate.Contracts.Reply
