import ProvableZdr.Llama2c.Musl.Stdio.FdopenFrameInv
import ProvableZdr.Llama2c.Musl.Stdio.FcloseStatic
import ProvableZdr.Llama2c.Musl.Stdio.HeapDistinct

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- A release open inserts before an empty list or its single earlier FILE.
The other descriptor was the one opened by the release's preceding fopen. -/
inductive Before (a : Context) : List OpenFileSlot → Type where
  | empty : a.old=0 → Before a []
  | one (f : OpenFileSlot) : a.old=f.ptr → f.kind≠a.kind → Before a [f]

def newFiles (a : Context) (o : Out) (fs : List OpenFileSlot) :=
  if word o.values 0=0 then fs else ⟨word o.values 0,a.kind⟩::fs

structure Persistent {a fs} (list : Before a fs) : Prop where
  instructions : ∀ x∈a.E.code, FileHeap.Foreign a.E x.1 1
  fixed : ∀ r∈Fclose.staticObjects, FileHeap.Foreign a.E r.1 r.2
  buffer : ∀ p k, (p,k)∈Fclose.statics → FileHeap.Foreign a.E (k.buffer p) k.capacity
  staticKeep : ∀ p k, (p,k)∈Fclose.statics → (p,fileBytes)∈a.keep
  staticFields : ∀ p k, (p,k)∈Fclose.statics → ∀ off bits, (off,bits)∈repWords → Retained a (p+BitVec.ofNat 64 off) (bits/8)
  globals : ∀ p bits, (p,bits)∈Refill.globalWords → FileHeap.Foreign a.E p (bits/8) ∧ FileHeap.Covered a.keep p (bits/8)
  cells : ∀ p bits, (p,bits)∈Refill.globalWords → p≠ListAdd.head → Retained a p (bits/8)
  fields : ∀ f∈fs, ∀ off bits, (off,bits)∈repWords → Retained a (f.ptr+BitVec.ofNat 64 off) (bits/8)
  next : ∀ f∈fs, Retained a (f.ptr+112) 8
  failedHead : ∀ w∈prefixRanges a.caller, Apart a.caller.mem ListAdd.head 8 w.1 w.2
  failedPrev : ∀ f∈fs, ∀ w∈prefixRanges a.caller, Apart a.caller.mem (f.ptr+104) 8 w.1 w.2

theorem View.staticField {a o H fs} {l : Before a fs} (v : View a o H) (g : Persistent l)
    {p kind} (mem : (p,kind)∈Fclose.statics) (f : FileRep a.caller.mem p kind) (off bits : Nat) (inside : (off,bits)∈repWords) :
    field o.store p off bits=field a.caller.mem p off bits := by
  have fit := repWordsFit _ inside
  have low := f.readable.1
  have addr := toNat_add_ofNat low (show off<fileBytes by omega)
  exact v.fields _ _ _ _ (.inl (g.staticKeep _ _ mem)) fit.2 (by rw [addr]; omega) (g.staticFields _ _ mem _ _ inside)

theorem View.staticFile {a o H fs} {l : Before a fs} (v : View a o H) (g : Persistent l)
    {p kind} (mem : (p,kind)∈Fclose.statics) (f : FileRep a.caller.mem p kind) : FileRep o.store p kind := by
  have hd : (p,fileBytes)∈Fclose.staticObjects := by
    simp only [Fclose.statics,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have fixed := g.fixed _ hd
  have buf := g.buffer _ _ mem
  exact f.words (v.perms _ _ fixed f.readable) (v.writes _ _ fixed f.writable) (v.perms _ _ buf f.bufRead) (v.writes _ _ buf f.bufWrite)
    (v.staticField g mem f)

theorem View.cell {a o H fs} {l : Before a fs} (v : View a o H) (g : Persistent l)
    {p bits} (mem : (p,bits)∈Refill.globalWords) (ne : p≠ListAdd.head) :
    memLoad o.store p bits=memLoad a.caller.mem p bits := by
  have low : ∀ x∈Refill.globalWords, x.1.toNat+x.2/8≤Memory.userLimit := by decide +kernel
  obtain ⟨base,size,off,member,addr,fit⟩ := (g.globals p bits mem).2
  have eq := v.fields base size off bits (.inl member) fit (addr ▸ low _ mem) (addr ▸ g.cells p bits mem ne)
  simpa only [Stdio.field,←addr] using eq

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
