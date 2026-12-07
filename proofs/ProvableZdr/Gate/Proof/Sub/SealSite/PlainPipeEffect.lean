import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPremises
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeEmpty
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeRaw

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls Contracts

/-- The observed return of a scalar read. A blocked attempt has no return value. -/
def readResult : Syscalls.Outcome → Option Int
  | .returns value => some value.toInt
  | _ => none

/-- The two pipe-read facts between two kernel states. The engine may change scheduling state after the
handler, while preserving the observed bytes, the queue, and the read result. -/
def PipeReadEffect (k u : KernelData) (id : PipeId) (addr count : Nat) (result : Option Int) : Prop :=
  ∃ copied used, copied ≤ count ∧ copied ≤ (pipeContent k id).length ∧ used ≤ copied ∧
    (∀ j, j < copied → gateByteData u (addr+j) = (pipeContent k id)[j]?) ∧
    (∀ a, addr+copied ≤ a → a < addr+count → gateByteData u a = gateByteData k a) ∧
    pipeContent u id = (pipeContent k id).drop used ∧
    (∀ m, result = some m → (0 ≤ m → m.toNat = used) ∧ (m < 0 → used = 0)) ∧
    (result = none → used = 0) ∧ (result = some 0 → pipeContent k id = [])

/-- The finish step may restore the caller's context and release kernel bookkeeping. -/
theorem PipeReadEffect.finish {k mid u : KernelData} {id addr count result}
    (body : PipeReadEffect k mid id addr count result)
    (bytes : ∀ a, addr ≤ a → a < addr+count → gateByteData u a = gateByteData mid a)
    (pipe : pipeContent u id = pipeContent mid id) : PipeReadEffect k u id addr count result := by
  obtain ⟨copied,used,cap,avail,bound,copy,keep,drop,ret,wait,eof⟩ := body
  exact ⟨copied,used,cap,avail,bound,fun j hj => (bytes _ (by omega) (by omega)).trans (copy j hj),
    fun a lo hi => (bytes a (by omega) hi).trans (keep a lo hi),pipe.trans drop,ret,wait,eof⟩

theorem PipeReadEffect.of_error {k : KernelData} {id addr count} {v : BitVec 64}
    (neg : v.toInt < 0) : PipeReadEffect k k id addr count (some v.toInt) := by
  refine ⟨0,0,Nat.zero_le _,Nat.zero_le _,Nat.le_refl _,fun _ h => by omega,
    fun _ _ _ => rfl,rfl,?_,fun _ => rfl,?_⟩
  · rintro m h; cases h; exact ⟨fun h => by omega,fun _ => rfl⟩
  · intro h; have zero := Option.some.inj h; omega

/-- A nonempty pipe may suffer a short copy. EOF cannot occur on this branch. -/
theorem NonemptyCopy.effect {h s w} (inv : Invariant installed h s w)
    {k u : KernelData} (ready : Receive.BssSpaceReady k) (spaces : k.spaces = s.external.spaces)
    {id q addr len count out} (found : k.pipe? id = some q)
    (inside : ∀ j < len, Pid1BssAddress (addr+j)) (cap : len ≤ count) (small : len < 2^63)
    (body : NonemptyCopy k u id q addr len out) : PipeReadEffect k u id addr count (readResult out) := by
  obtain ⟨copied,used,fits,avail,le,copy,keep,pipe,drop,ret⟩ :=
    body.observed inv ready spaces inside
  have old : pipeContent k id = q.buffers.flatMap Pipe.Buffer.bytes := by simp [pipeContent,found]
  have newContent : pipeContent u id = (pipeContent k id).drop used := by simp only [pipeContent,found,pipe,drop]
  have values := nonemptyCopy_result small (Nat.le_trans le fits)
  rw [ret]
  refine ⟨copied,used,Nat.le_trans fits cap,old ▸ avail,le,old ▸ copy,
    fun a lo _ => keep a lo,newContent,?_,by simp [readResult],?_⟩
  · intro m eq; cases Option.some.inj eq; exact ⟨values.1,values.2.1⟩
  · intro eq; exact (values.2.2 (Option.some.inj eq)).elim

/-- An empty pipe may return EOF, return EAGAIN or block, with no copied or consumed bytes. -/
theorem EmptyRead.effect {k u : KernelData} {id q addr count out}
    (found : k.pipe? id = some q) (body : EmptyRead k u id q out) :
    PipeReadEffect k u id addr count (readResult out) := by
  obtain ⟨nil,pipe,keep,outcome⟩ := body
  have old : pipeContent k id = [] := by simp [pipeContent,found,nil]
  have same : pipeContent u id = pipeContent k id := by simp only [pipeContent,found,pipe]
  refine ⟨0,0,Nat.zero_le _,Nat.zero_le _,Nat.le_refl _,fun _ h => by omega,
    fun a _ _ => keep a,same,?_,fun _ => rfl,fun _ => old⟩
  intro m h
  rcases outcome with ⟨rfl,_⟩ | rfl | rfl
  · cases Option.some.inj h; exact ⟨fun _ => rfl,fun _ => rfl⟩
  · cases Option.some.inj h; exact ⟨fun h => (by decide : ¬ 0 ≤ Errno.EAGAIN.result.toInt) h |>.elim,fun _ => rfl⟩
  · contradiction

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
