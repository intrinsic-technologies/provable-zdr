import ProvableZdr.Llama2c.Musl.Stdio.FopenInvMemory
import ProvableZdr.Llama2c.Musl.Stdio.FdopenInvariantCall

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev Before (a : Context) (fs : List OpenFileSlot) := Fdopen.Before (a.wrap a.caller) fs

def Before.child {a fs} (l : Before a fs) (inner : Call) : Fdopen.Before (a.wrap inner) fs := by
  cases l with
  | empty eq => exact .empty eq
  | one f old kind => exact .one f old kind

def filesAfter (a : Context) (o : Out) (fs : List OpenFileSlot) : List OpenFileSlot := Fdopen.newFiles (a.wrap a.caller) o fs

structure Persistent {a fs} (prior : Before a fs) : Prop where
  codeEq : a.E.code=code
  heap : Mallocng.HeapInv a.E a.caller.mem a.H
  entry : StackApart a.caller.mem fs (ranges a.caller (OpenEntry.requestSpills a.caller))
  denied : ∀ tid e raw m v, Reply a tid e raw m → Musl.ErrorResult raw → Saved a.caller v → word v 0=raw →
    StackApart m fs (normRanges v m)
  stack : ∀ tid e m v inner, Reply a tid e (fd a.token) m → Saved a.caller v → Child a.caller inner (spilled v m) a.token →
    StackApart m fs (childWrites a.caller v)
  objects : ∀ tid e m v inner, Reply a tid e (fd a.token) m → Saved a.caller v → Child a.caller inner (spilled v m) a.token →
    Fdopen.Persistent (prior.child inner)

theorem regular (a : Context) : a.kind=.checkpoint ∨ a.kind=.tokenizer := by
  cases h : a.token <;> simp [Context.kind,h]

theorem Closed.preserve {a m final_ s H fs phase tid e} (close : Closed a tid e m final_) (l : Before a fs)
    (live : DescriptorIs m a.kind.fd (.file a.inode)) (nk : NoKvm m) (inv : StdioInv s (FileHeap.owns H) fs phase m) :
    StdioInv s (FileHeap.owns H) fs phase final_ := by
  obtain ⟨args,k,arg,eff,last⟩ := close.effect
  have cur := close.before.current.symm.trans close.current
  have pre := phaseInv close.before cur inv
  have low : (args.arg1.setWidth 32).toNat=a.kind.fd := by rw [arg,a.fdEq]; cases a.token <;> rfl
  have desc := phaseDescriptor close.before cur live
  have quiet := close.before.noKvm nk
  apply phaseInv last ((eff.kept quiet).1.trans close.current)
  apply closeInv eff quiet (low ▸ desc) _ _ pre
  · intro d member
    rw [low]
    rcases regular a with t|t <;> rw [t] <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at member <;> simp only [FileKind.fd] <;> omega
  · intro f hf
    have old := (inv.heapFiles f hf).1
    have different : f.kind≠a.kind := by
      cases l with
      | empty => contradiction
      | one f' head diff => obtain rfl := List.mem_singleton.mp hf; exact diff
    rw [low]
    have distinctFd (x y : FileKind) (xs : x=.checkpoint ∨ x=.tokenizer) (ys : y=.checkpoint ∨ y=.tokenizer) (ne : x≠y) : x.fd≠y.fd := by
      rcases xs with rfl|rfl <;> rcases ys with rfl|rfl <;> first | exact (ne rfl).elim | decide
    exact distinctFd _ _ old (regular a) different

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
