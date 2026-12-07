import ProvableZdr.Llama2c.Musl.Stdio.ReadLineInv
import ProvableZdr.Llama2c.Musl.Stdio.MarkerInv
import ProvableZdr.Llama2c.Musl.Stdio.UflowReturn
import ProvableZdr.Llama2c.Musl.Stdio.ToreadState

namespace ProvableZdr.Llama2c.Musl.Stdio.Uflow
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- A refill either reads the remainder of one canonical prompt or consumes
the VEOF that follows both prompts. The unexamined tty tail is arbitrary. -/
inductive Input where
  | line (id : TtyId) (tty : Tty) (space : AddressSpace) (body : List UInt8) (tail : List Tty.Input)
  | marker (id : TtyId) (tty : Tty) (tail : List Tty.Input)

def Input.callback : Input → CallsSpec true
  | .line .. => ReadLine.spec
  | .marker .. => ReadMarker.spec

def Input.context (op : Input) (c : Call) : op.callback.Ctx :=
  match op with
  | .line id tty sp body tail => (⟨c,sp,id,tty,body,tail⟩ : ReadLine.Activation)
  | .marker id tty tail => (⟨c,id,tty,tail⟩ : ReadMarker.Activation)

def Input.writes (op : Input) (c : Call) : List Range :=
  match op with
  | .line id tty sp body tail => ReadLine.writes ⟨c,sp,id,tty,body,tail⟩
  | .marker id tty tail => ReadMarker.writes ⟨c,id,tty,tail⟩

def Input.value : Input → Ptr
  | .line _ _ _ body _ => ((body ++ [10]).headD 0).toBitVec.setWidth 64
  | .marker .. => 0xffffffff

theorem Input.budget (op : Input) : CallsBudgetAt image "__stdio_read" op.callback 0 70 := by
  cases op with
  | line => exact ReadLine.budget 0
  | marker =>
    intro c v m h pre s
    obtain ⟨t,enter,run⟩ := ReadMarker.budget 0 c v m h pre s
    exact ⟨t,enter,fun K L tid current alone α obs acc => (run K L tid current alone α obs acc).mono (by decide)⟩

abbrev Input.Pre (op : Input) (c : Call) := op.callback.pre (op.context c) c.args c.mem
abbrev Input.Post (op : Input) (c : Call) := op.callback.post (op.context c)

structure CallbackResult (op : Input) (c : Call) (o : Out) : Prop where
  abi : c.Returns o
  space : Memory.space o.store = Memory.space c.mem
  unarmed : NoArmedTimer o.store
  load : ∀ p bits, p.toNat + bits/8 ≤ Memory.userLimit →
    (∀ r ∈ op.writes c, Apart c.mem p (bits/8) r.1 r.2) → memLoad o.store p bits = memLoad c.mem p bits
  direction : o.values[22] = c.args[22]
  value : (if word o.values 0 = 1 then (memLoad o.store (ReadReply.lastByte c) 8).setWidth 64 else 0xffffffff) = op.value

theorem Input.result {op : Input} {c o rs} (pre : op.Pre c) (post : op.Post c o rs) : CallbackResult op c o := by
  cases op with
  | line id tty sp body tail =>
    let a : ReadLine.Activation := ⟨c,sp,id,tty,body,tail⟩
    change ReadLine.Post a o rs at post
    have ready : ReadLine.Ready a := pre.2
    have frame := post.frame ready
    refine ⟨post.1,frame.space,?_,frame.load,post.2.2.2.2.2.2.2.1,?_⟩
    · unfold NoArmedTimer; rw [frame.opened]; exact ready.unarmed
    · rw [post.2.1,ite_eq_left rfl,post.2.2.1]; rfl
  | marker id tty tail =>
    let a : ReadMarker.Activation := ⟨c,id,tty,tail⟩
    change ReadMarker.Post a o rs at post
    have ready : ReadMarker.Ready a := pre.2
    have frame := post.frame
    refine ⟨post.1,frame.space,?_,frame.load,post.2.2.2.2.2.1,?_⟩
    · unfold NoArmedTimer; rw [frame.opened]; exact ready.noTimer
    · rw [post.2.1,ite_eq_right (by decide)]; rfl

/-- After the two outer pushes and __toread's stores, stdin still has its
measured read function pointer. This discharges the indirect-edge premise. -/
theorem AfterToread.target {c v m} (h : AfterToread c v m) (room : Room c stdin)
    (ptr : word c.args 7 = stdin) (rep : FileRep c.mem stdin .stdin) : field m (word c.args 7) 64 64 = link "__stdio_read" := by
  obtain ⟨inner,o,mem,_,fp,room',post,rfl⟩ := h.nested
  rw [ptr] at fp room' ⊢
  have k : KeptBytes c.mem inner.mem [(slot c 8,8),(slot c 32,8)] := by
    rw [mem,pushed]
    exact (KeptBytes.store ..).trans (KeptBytes.store ..)
  have keep {off bits} (hi : off+bits/8 ≤ 232) (nz : 0 < bits/8) :
      field inner.mem stdin off bits = field c.mem stdin off bits := by
    apply k.load (room.file.readAt off _ hi nz).1
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact (room.file.apartFrame (room.fileApart 8 (by decide)) off _ hi nz).symm
    · exact (room.file.apartFrame (room.fileApart 32 (by decide)) off _ hi nz).symm
  have file := rep.ofFieldsWithFlags k.space ((congrArg (fun f : BitVec 32 => f &&& ~~~48)
    (keep (off:=0) (bits:=32) (by decide) (by decide))).trans rep.flags)
    (fun _ _ b => keep b.2.2 b.2.1)
  have store := post.2.1
  rw [fp] at store
  rw [store]
  exact (Toread.state room' file).1.callbacks.2.2.1

end ProvableZdr.Llama2c.Musl.Stdio.Uflow
