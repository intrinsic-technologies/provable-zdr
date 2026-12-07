import ProvableZdr.Llama2c.Musl.Stdio.StackInv
import ProvableZdr.Llama2c.Musl.Stdio.UflowCall

namespace ProvableZdr.Llama2c.Musl.Stdio.Uflow
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

def stackWrites (c : Call) : List Range := [(slot c 8,8),(slot c 32,8),(slot c 40,8)]

structure Retained (c : Call) (files : List OpenFileSlot) : Prop where
  stack : StackApart c.mem files (stackWrites c)
  globals : ∀ r ∈ Refill.globalWords, Apart c.mem r.1 (r.2/8) stdin fileBytes
  streams : ∀ p, (p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) → Apart c.mem p fileBytes stdin fileBytes

theorem AfterToread.invariant {c v m s H files phase} (after : AfterToread c v m)
    (ptr : word c.args 7 = stdin) (inv : StdioInv s (FileHeap.owns H) files phase c.mem) (away : Retained c files) :
    StdioInv s (FileHeap.owns H) files phase m ∧ field m stdin 8 64 = field m stdin 16 64 := by
  obtain ⟨inner,o,mem,sp,file,room,post,rfl⟩ := after.nested
  rw [ptr] at file room
  have k : KeptBytes c.mem inner.mem [(slot c 8,8),(slot c 32,8)] := by
    rw [mem,pushed]; exact (KeptBytes.store ..).trans (KeptBytes.store ..)
  have before := inv.afterStack k (away.stack.restrict rfl (by
    intro w hw; rcases List.mem_cons.mp hw with rfl|hw
    · exact .head _
    · obtain rfl := List.mem_singleton.mp hw; exact .tail _ (.head _)))
  have loc : inner.rsp-8 = slot c 40 := by rw [sp]; unfold slot; bv_omega
  have member40 : (slot c 40,8) ∈ stackWrites c := .tail _ (.tail _ (.head _))
  have layout : Toread.Retained inner files := by
    constructor
    · intro r hr w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · change Apart inner.mem r.1 (r.2/8) (inner.rsp-8) 8
        rw [loc]; exact Apart.of_space' k.space (away.stack.cells r hr _ member40)
      · obtain rfl := List.mem_singleton.mp hw; exact Apart.of_space' k.space (away.globals _ hr)
    · intro p member w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · change Apart inner.mem p fileBytes (inner.rsp-8) 8
        rw [loc]; exact Apart.of_space' k.space (away.stack.streams p (.inr member) _ member40)
      · obtain rfl := List.mem_singleton.mp hw; exact Apart.of_space' k.space (away.streams p member)
  obtain ⟨state,pos,last⟩ := Toread.preserve post file room before layout
  exact ⟨state,pos.trans last.symm⟩

theorem Reader.invariant {c v m inner s H files phase} (child : Reader c m inner) (after : AfterToread c v m)
    (ptr : word c.args 7 = stdin) (inv : StdioInv s (FileHeap.owns H) files phase c.mem)
    (away : Retained c files) (room : Room c stdin) :
    StdioInv s (FileHeap.owns H) files phase inner.mem ∧ field inner.mem stdin 8 64 = field inner.mem stdin 16 64 := by
  obtain ⟨state,drained⟩ := after.invariant ptr inv away
  have link : KeptBytes m inner.mem [(slot c 32,8)] := child.memory ▸ KeptBytes.store ..
  have keep (off : Nat) (bounds : off+8 ≤ 232) : field inner.mem stdin off 64 = field m stdin off 64 := by
    apply link.load (room.file.readAt off 8 bounds (by decide)).1
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact Apart.of_space' after.frame.space (room.file.apartFrame (room.fileApart 32 (by decide)) off 8 bounds (by decide)).symm
  exact ⟨state.afterStack link (away.stack.restrict after.frame.space (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .tail _ (.head _))),
    (keep 8 (by decide)).trans (drained.trans (keep 16 (by decide)).symm)⟩

def Input.Retained (op : Input) (c : Call) (files : List OpenFileSlot) : Prop :=
  match op with
  | .line id tty sp body tail => ReadLine.Retained ⟨c,sp,id,tty,body,tail⟩ files
  | .marker id tty tail => ReadMarker.Layout ⟨c,id,tty,tail⟩ files

inductive Transition (s : Session) : Input → InputPhase → InputPhase → Prop where
  | line {old new body} (tty sp tail) (step : ReadLine.PromptStep s old new body) :
      Transition s (.line s.pty tty sp body tail) old new
  | marker (tty tail) : Transition s (.marker s.pty tty tail) .marker .eof

/-- At a prompt, __uflow returns the first byte and advances the tty to the
next phase. At the marker it establishes sticky EOF with a drained FILE. -/
theorem Post.preserve {a o rs s H files old new} (post : Post a o rs) (ready : Ready a)
    (inv : StdioInv s (FileHeap.owns H) files old a.caller.mem) (step : Transition s a.input old new)
    (away : Retained a.caller files) (callback : ∀ v m, AfterToread a.caller v m → ∀ c,
      Reader a.caller m c → a.input.Retained c files) : StdioInv s (FileHeap.owns H) files new o.store := by
  obtain ⟨_,_,_,v,m,c,out,after,child,returned,mem⟩ := post
  rw [mem]
  obtain ⟨before,drained⟩ := child.invariant after ready.ptr inv away ready.room
  obtain ⟨pre,_⟩ := ready.child _ _ after _ child
  have layout := callback _ _ after _ child
  generalize hop : a.input = op at step pre returned layout
  cases step with
  | line tty sp tail h => exact ReadLine.preserve returned pre.2 before rfl h layout
  | marker tty tail => exact ReadMarker.preserve returned pre.2 before rfl drained layout

/-- Byte-for-byte readback for the buffered part of a prompt at __uflow's
return, including the LF at the end of every nonempty remaining window. -/
theorem Post.buffered {a o rs id tty sp body tail} (post : Post a o rs) (ready : Ready a)
    (line : a.input = .line id tty sp body tail)
    (apart : Apart a.caller.mem ReadLine.buffer 1024 (slot a.caller 9) 1) :
    let bytes := body ++ [10]
    field o.store stdin 8 64 = ReadLine.buffer+1 ∧ field o.store stdin 16 64 = ReadLine.buffer+BitVec.ofNat 64 bytes.length ∧
    ∀ i (hi : i < bytes.length), memLoad o.store (ReadLine.buffer+BitVec.ofNat 64 i) 8 = bytes[i].toBitVec := by
  obtain ⟨_,_,_,v,m,c,out,after,child,returned,mem⟩ := post
  obtain ⟨pre,_⟩ := ready.child _ _ after _ child
  rw [line] at pre returned
  let a' : ReadLine.Activation := ⟨c,sp,id,tty,body,tail⟩
  change ReadLine.Post a' out rs at returned
  have dest : ReadReply.lastByte c = slot a.caller 9 := by
    unfold ReadReply.lastByte slot; rw [child.count,child.dest]; bv_omega
  have view : Memory.space c.mem = Memory.space a.caller.mem := by
    rw [child.memory,space_memStore]; exact after.frame.space
  rw [mem]
  exact ⟨returned.2.2.2.1,returned.2.2.2.2.1,returned.buffered pre.2 (dest ▸ Apart.of_space' view apart)⟩

/-- Once the marker has set F_EOF, subsequent reads return EOF without
touching the tty queue. Both FILE pointers remain at the static buffer end. -/
def stickySpec (s : Session) (H : Mallocng.HeapState) (files : List OpenFileSlot) : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Room c stdin ∧ word c.args 7 = stdin ∧
    StdioInv s (FileHeap.owns H) files .eof m ∧ Retained c files
  post c o := c.Returns o ∧ word o.values 0 = 0xffffffff ∧ StdioInv s (FileHeap.owns H) files .eof o.store

theorem sticky_invariant (s H files) : SatisfiesWithin Img.image "__uflow" (stickySpec s H files) (fun _ => 38) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,ret,room,ptr,inv,layout⟩
  have pre := stdin_pre c ret room ptr inv
  obtain ⟨_,_,room',empty,allowed,eof⟩ := pre
  obtain ⟨t,v,m,entry,steps,after⟩ := toTest c ret room' empty allowed []
  have rc := after.result
  rw [Toread.eofBit,ite_eq_right eof] at rc
  obtain ⟨o,rest,abi,val,mem⟩ := stickyReturn v m after.saved rc (after.frame.readable (room'.read 8 (by decide)))
    (after.frame.readable ret.1) after.savedRbx after.returnWord ret.2
  exact ⟨_,o,entry,steps.exec rest,abi,val,mem ▸ (after.invariant ptr inv layout).1⟩

end ProvableZdr.Llama2c.Musl.Stdio.Uflow
