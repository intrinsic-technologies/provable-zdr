import ProvableZdr.Llama2c.Musl.Stdio.OpenList
import ProvableZdr.Llama2c.Musl.Stdio.Inv
import ProvableZdr.Llama2c.Img.Evals435

namespace ProvableZdr.Llama2c.Musl.Stdio.ListAdd
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

inductive Cell where | ret | bx | link | inner | head | next | prev
  deriving DecidableEq

abbrev file (c : Call) := word c.args 7
abbrev head : Ptr := 0x4177c0
abbrev need : Ptr := 0x417363
abbrev lock : Ptr := 0x4177b8
def Cell.addr (c : Call) (old : Ptr) : Cell → Ptr
  | .ret => c.rsp | .bx => c.rsp-8 | .link => c.rsp-16 | .inner => c.rsp-32
  | .head => ListAdd.head | .next => file c+112 | .prev => old+104
def Cell.Valid (old : Ptr) (i : Cell) := i=.prev → old≠0

structure Room (c : Call) (old : Ptr) : Prop where
  ret : c.Returnable
  read : ∀ i : Cell, i.Valid old → Readable c.mem (i.addr c old) 8
  write : ∀ i : Cell, i.Valid old → i≠.ret → Writable code c.mem (i.addr c old) 8
  apart : ∀ i j : Cell, i.Valid old → j.Valid old → i≠j → Apart c.mem (i.addr c old) 8 (j.addr c old) 8
  start : memLoad c.mem head 64=old
  needLocks : Readable c.mem need 1 ∧ memLoad c.mem need 8=0
  lockWord : Readable c.mem lock 4 ∧ memLoad c.mem lock 32=0
  needApart : ∀ i : Cell, i.Valid old → Apart c.mem need 1 (i.addr c old) 8
  lockApart : ∀ i : Cell, i.Valid old → Apart c.mem lock 4 (i.addr c old) 8

abbrev Updates := List (Cell × Ptr)
def store (c : Call) (old : Ptr) : Updates → KernelData → KernelData
  | [], m => m
  | (i,x)::xs, m => store c old xs (memStore m (i.addr c old) x)

abbrev ranges (c : Call) (old : Ptr) (xs : Updates) : List Range := xs.map (fun x => (x.1.addr c old,8))
def updated (i : Cell) : Updates → Ptr → Ptr
  | [], v => v
  | (j,w)::xs, v => updated i xs (if i=j then w else v)

theorem store_append (c : Call) (old : Ptr) (xs ys : Updates) (m : KernelData) :
    store c old (xs++ys) m=store c old ys (store c old xs m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem frame (c : Call) (old : Ptr) (xs : Updates) (m : KernelData) :
    KeptBytes m (store c old xs m) (ranges c old xs) := by
  induction xs generalizing m with
  | nil => exact KeptBytes.refl _ _
  | cons x xs ih => exact (KeptBytes.store m _ x.2).trans (ih _)

def Valid (old : Ptr) (xs : Updates) := ∀ x∈xs, x.1.Valid old ∧ x.1≠.ret

theorem load {c old} (g : Room c old) (i : Cell) (live : i.Valid old) (xs : Updates) (ok : Valid old xs)
    (m : KernelData) (sp : Memory.space m=Memory.space c.mem) :
    memLoad (store c old xs m) (i.addr c old) 64=updated i xs (memLoad m (i.addr c old) 64) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,w⟩ := x
    have present := ok (j,w) (List.mem_cons_self ..)
    rw [store,updated,ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) _ ((space_memStore ..).trans sp)]
    congr 1
    by_cases eq : i=j
    · subst j; rw [ite_eq_left rfl]
      have wr := g.write i live present.2
      exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ⟨wr.1,Accessible.of_space' sp wr.2.1,
        fun x hx => Apart.of_space' sp (wr.2.2 x hx)⟩
    · rw [ite_eq_right eq]
      exact memLoad_memStore_apart_kernel m _ (g.read i live).1 (Apart.of_space' sp (g.apart i j live present.1 eq))

abbrev enterSpills (c : Call) : Updates := [(.bx,word c.args 3),(.link,0x40f260)]
abbrev locked (c : Call) : Updates := enterSpills c ++ [(.inner,0x408d79)]
abbrev links (c : Call) (old : Ptr) : Updates := [(.next,old)] ++ (if old=0 then [] else [(.prev,file c)])
abbrev finishSpills (c : Call) (old : Ptr) : Updates := (locked c ++ links c old) ++ [(.head,file c),(.link,0x40f278)]
abbrev result (c : Call) (old : Ptr) := store c old (finishSpills c old) c.mem

theorem valid (c : Call) (old : Ptr) : Valid old (finishSpills c old) := by
  intro x hx
  by_cases empty : old=0
  · have l : links c old=[(.next,old)] := by unfold links; rw [ite_eq_left empty]; rfl
    simp only [finishSpills,locked,enterSpills,l,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Cell.Valid]
  · have l : links c old=[(.next,old),(.prev,file c)] := by unfold links; rw [ite_eq_right empty]; rfl
    simp only [finishSpills,locked,enterSpills,l,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Cell.Valid] <;> exact empty

set_option maxRecDepth 8192 in
theorem lookup : image.func "__ofl_add"=some (Fn.__ofl_add.ir place___ofl_add) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__ofl_add.fn,place___ofl_add⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__ofl_add")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"__ofl_add",i,0,⟨v,body place___ofl_add,m⟩,s⟩

end ProvableZdr.Llama2c.Musl.Stdio.ListAdd
