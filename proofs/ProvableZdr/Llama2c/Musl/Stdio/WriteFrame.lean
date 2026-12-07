import ProvableZdr.Llama2c.Img.Evals429
import ProvableZdr.Llama2c.Img.Evals430
import ProvableZdr.Llama2c.Img.Evals431
import ProvableZdr.Llama2c.Musl.Fn.StackWords
import ProvableZdr.Llama2c.Musl.Stdio.FileAccess
import ProvableZdr.Llama2c.Musl.Stdio.Input

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img StackWords

set_option maxRecDepth 8192 in
theorem lookup : image.func "__stdio_write"=some (Fn.__stdio_write.ir place___stdio_write) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__stdio_write.fn,place___stdio_write⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdio_write")) rfl

noncomputable abbrev block (i : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) : Thread KernelData := ⟨"__stdio_write",i,0,⟨v,b place___stdio_write,m⟩,s⟩

abbrev Slot := Fin 15
def file (c : Call) := word c.args 7
def bytes (c : Call) := word c.args 6
def count (c : Call) := word c.args 2
def pos (c : Call) := field c.mem (file c) 40 64
def base (c : Call) := field c.mem (file c) 56 64
def buffered (c : Call) := pos c-base c

def saved (c : Call) : List (Slot × Ptr) :=
  [(1,word c.args 15),(2,word c.args 14),(3,word c.args 13),(4,word c.args 12),(5,word c.args 5),(6,word c.args 3)]
def vectors (c : Call) : List (Slot × Ptr) := [(12,count c),(9,bytes c),(11,base c),(10,buffered c),(8,count c)]
def spills (c : Call) := saved c ++ vectors c
def prepared (c : Call) := save c (spills c) c.mem

structure Input (c : Call) (fd : BitVec 32) : Prop where
  room : Room 14 c
  access : FileAccess c.mem (file c)
  apart : ∀ i : Slot, Apart c.mem (slot c i) 8 (file c) 232
  descriptor : field c.mem (file c) 120 32=fd
  allowed : fd=1 ∨ fd=2

theorem Input.of_file {c : Call} {kind : FileKind} (rep : FileRep c.mem (file c) kind)
    (access : FileAccess c.mem (file c)) (room : Room 14 c)
    (apart : ∀ i : Slot, Apart c.mem (slot c i) 8 (file c) 232) (output : kind=.stdout ∨ kind=.stderr) :
    Input c (BitVec.ofNat 32 kind.fd) := by
  refine ⟨room,access,apart,rep.descriptor,?_⟩
  rcases output with rfl|rfl <;> decide

theorem Input.fieldKept {c fd} (h : Input c fd) (xs : List (Slot × Ptr)) (off n : Nat)
    (bound : off+n/8≤232) (nz : 0<n/8) :
    memLoad (save c xs c.mem) (file c+BitVec.ofNat 64 off) n=field c.mem (file c) off n := by
  apply (save_kept c xs c.mem).load (h.access.readAt off (n/8) bound nz).1
  intro r hr; obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hr
  exact (h.access.apartFrame (h.apart pair.1) off (n/8) bound nz).symm

theorem frame (c : Call) : KeptBytes c.mem (prepared c) (ranges c (spills c)) := save_kept c _ _

theorem Input.load {c fd} (h : Input c fd) (i : Slot) :
    memLoad (prepared c) (slot c i) 64=readSaved i (spills c) (memLoad c.mem (slot c i) 64) := by
  apply save_load _ h.room _ _ _ rfl
  intro x mem
  simp only [spills,saved,vectors,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl) <;> dsimp only <;> decide

/-- Both iovecs are actual words of the prepared machine stack, including
the empty pending-output case in which the syscall starts at the second vector. -/
theorem iovecs {c fd} (h : Input c fd) :
    memLoad (prepared c) (c.rsp-88) 64=base c ∧ memLoad (prepared c) (c.rsp-80) 64=buffered c ∧
    memLoad (prepared c) (c.rsp-72) 64=bytes c ∧ memLoad (prepared c) (c.rsp-64) 64=count c :=
  ⟨h.load 11,h.load 10,h.load 9,h.load 8⟩

structure Start (c : Call) (v : Regs) : Prop where
  wpos : word v 0=pos c
  count1 : word v 1=count c
  count2 : word v 2=count c
  source : word v 6=bytes c
  stream : word v 7=file c
  owner : word v 15=file c
  sp : word v 4=c.rsp-104
  controls : savedControls v=savedControls c.args

set_option maxRecDepth 8192 in
theorem enter (c : Call) {fd} (h : Input c fd) (s : List (Frame KernelData)) :
    ∃ t v, Thread.enterFn image "__stdio_write" c.args c.mem s=some t ∧
      StepsLe image 10 t (block 1 Fn.__stdio_write.b1 v (save c (saved c) c.mem) s) ∧ Start c v := by
  let t := block 0 Fn.__stdio_write.b0 c.args c.mem s
  have begin_ : Thread.enterFn image "__stdio_write" c.args c.mem s=some t := by rw [Thread.enterFn_of_func lookup]; rfl
  have rd := h.access.readAt 40 8 (by decide) (by decide)
  have val := h.fieldKept (saved c) 40 64 (by decide) (by decide)
  have wr (i : Slot) (nz : i≠0) := h.room.write i nz
  have step : ∃ v, t.blockStep image=.next (block 1 Fn.__stdio_write.b1 v (save c (saved c) c.mem) s) ∧ Start c v := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b0_eval]; dsimp only
    simp only [image_code,writable_memStore_iff,readable_memStore_iff]
    erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 3 (by decide)),
      ite_eq_left (wr 4 (by decide)),ite_eq_left (wr 5 (by decide)),ite_eq_left (wr 6 (by decide)),ite_eq_left rd]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_write.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,?_⟩
    exact ⟨val,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨v,step,st⟩ := step
  exact ⟨t,v,begin_,StepsLe.blockAt lookup step (by decide : max 1 (Fn.__stdio_write.counts 0).length≤10),st⟩

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
