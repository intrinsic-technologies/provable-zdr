import ProvableZdr.Llama2c.Musl.Stdio.FcloseList

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Context where
  caller : Call
  kind : FileKind
  inode : FileId
  E : Mallocng.HeapEnv
  H : Mallocng.HeapState
  tp : Ptr
  keep : List Range
  previous : Ptr
  next : Ptr
  head : Ptr

abbrev Context.cb (a : Context) (c : Call) : Close.Activation := ⟨c,BitVec.ofNat 32 a.kind.fd,a.inode⟩
abbrev Context.heap (a : Context) (inner : Call) : Mallocng.HeapCall := ⟨inner,a.E,a.H,a.tp,a.keep⟩
abbrev Out := CFG.Output Value KernelData Reg.count
abbrev Events := List (KernelState × Decision)

structure ClosedAt (a : Context) (tid : Tid) (mid : Out) (rs : Events) : Prop where
  calls : ∃ f cb, Child a.caller f (pushed a.caller) flushPC ∧ Child a.caller cb (Fflush.emptyStore f) closePC ∧
    word cb.args 5=0 ∧ Close.Post (a.cb cb) mid rs
  record : ∃ e, rs=[e] ∧ CallRecord.Completed tid 3 ((BitVec.ofNat 32 a.kind.fd).signExtend 64) 0 e

abbrev Context.beforeFree (a : Context) (mid : Out) := dropped a.caller mid.store a.previous a.next a.head

structure Ready (a : Context) : Prop where
  start : StartRoom a.caller
  regular : a.kind=.checkpoint ∨ a.kind=.tokenizer
  owned : FileHeap.owns a.H a.caller.mem (fp a.caller) allocationBytes
  close : ∀ f cb, Child a.caller f (pushed a.caller) flushPC → Child a.caller cb (Fflush.emptyStore f) closePC →
    Close.Ready (a.cb cb)
  release : ∀ tid mid rs, ClosedAt a tid mid rs → FileRep mid.store (fp a.caller) a.kind ∧
    ReleaseRoom a.caller mid.store a.previous a.next a.head
  heap : ∀ tid mid rs, ClosedAt a tid mid rs → ∀ inner w, HookArgs .file a.caller (a.beforeFree mid) w inner →
    Live a.caller w → word w 5=0 → inner.args[22]=a.caller.args[22] →
    Mallocng.HeapPre (a.heap inner) inner.args inner.mem Mallocng.freeScratch none ∧ FreeRoom a.caller (a.heap inner) ∧
      KeepList a.caller mid.store a.previous a.next a.head (a.heap inner)

/-- Machine state at the public return, after the final stack pops. -/
structure ReturnState (o : Out) : Prop where
  df : o.values[22].get 1=0
  rbxWidth : o.values[3].width=64
  quiet : NoArmedTimer o.store

def Outcome (a : Context) (tid : Tid) (o : Out) (rs : Events) : Prop :=
  a.caller.Returns o ∧ word o.values 0=0 ∧ ReturnState o ∧
  ∃ mid records heapCalls w inner result H',
    rs=records++heapCalls ∧ ClosedAt a tid mid records ∧ HookArgs .file a.caller (a.beforeFree mid) w inner ∧
    Mallocng.HeapPost (a.heap inner) result H' Mallocng.freeScratch none ∧ o.store=result.store ∧ Repaired a.caller o.store a.previous a.next a.head ∧ Mallocng.BytesKept inner.mem o.store H'.allocs ∧
    (∀ p n, FileHeap.owns H' o.store p n ↔ FileHeap.owns a.H inner.mem p n ∧ p≠fp a.caller) ∧
    ∀ event∈heapCalls, FileHeap.rule tid event

/-- The direction flag is clear in the registers returned to the caller of fclose. -/
theorem Outcome.df {a tid o rs} (out : Outcome a tid o rs) : o.values[22].get 1=0 :=
  out.2.2.1.df

def spec (tid : Tid) : CallsSpec where
  Ctx := Context
  pre a v m := a.caller.Holds v m ∧ a.caller.mem.current=some tid ∧ Ready a
  post := fun a o rs => Outcome a tid o rs

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
