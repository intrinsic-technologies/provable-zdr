import ProvableZdr.Llama2c.Musl.Stdio.ExitFileKeep
import ProvableZdr.Llama2c.Musl.Stdio.ExitTail

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev Job := Site × Ptr
abbrev Out := CFG.Output Value KernelData Reg.count
abbrev History := List (KernelState × Decision)
def nodes (files : List OpenFileSlot) : List Job := files.map (fun f => (.node,f.ptr))
def agenda (files : List OpenFileSlot) : List Job := nodes files++[(.input,Stdio.stdin),(.output,Stdio.stdout)]

/-- The ordered prefix of calls actually executed by the loop and the first
two static visits. Each step retains its FILE identity and real reply log. -/
inductive Visits (c : Call) : List Job → KernelData → History → Prop where
  | start : Visits c [] (locked c) []
  | call {done m rs v i p a mode o more} : Visits c done m rs → Live c v → Site.argument v m p i →
      Child c i v m p a → ExitFile.Ready a mode → a.Returns o → ExitFile.Result a o more mode →
      Visits c (done++[(i,p)]) o.store (rs++more)

structure Context where
  caller : Call
  files : List OpenFileSlot

structure Ready (a : Context) : Prop where
  entry : Entry a.caller
  initial : Initial a.caller a.files
  two : a.files.length≤2
  callback : ∀ done m rs, Visits a.caller done m rs → ∀ i p rest, agenda a.files=done++(i,p)::rest →
    ∀ v inner, Live a.caller v → Site.argument v m p i → Child a.caller i v m p inner →
    ∃ mode, ExitFile.Ready inner mode ∧ ∀ ptr∈cells a.caller a.files, ExitFile.Protects inner mode ptr
  stderr : ∀ m rs, Visits a.caller (agenda a.files) m rs → ∀ inner, Tail a.caller inner → inner.mem=m →
    ∃ mode, ExitFile.Ready inner mode

def spec : CallsSpec true where
  Ctx := Context
  pre a v m := a.caller.Holds v m ∧ Ready a
  post a o rs := a.caller.Returns o ∧ ∃ m seen inner mode final_,
    Visits a.caller (agenda a.files) m seen ∧ Tail a.caller inner ∧ inner.mem=m ∧
    ExitFile.Ready inner mode ∧ ExitFile.Result inner o final_ mode ∧ rs=seen++final_

theorem View.protectSlot {c files m} (view : View c files m) (entry : Entry c) (init : Initial c files)
    {ptr} (member : ptr∈cells c files) : Apart m ptr 8 (childSlot c) 8 := by
  apply Apart.of_space' view.space
  rcases List.mem_append.mp member with stack|outside
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at stack
    rcases stack with rfl|rfl
    · simpa [childSlot,slot] using entry.room.apart 0 2 (by decide)
    · exact entry.room.apart 1 2 (by decide)
  · exact init.apart _ outside 2

theorem View.after {c files m v i p inner mode o rs} (view : View c files m) (entry : Entry c) (init : Initial c files)
    (child : Child c i v m p inner) (keep : ∀ ptr∈cells c files, ExitFile.Protects inner mode ptr)
    (result : ExitFile.Result inner o rs mode) : View c files o.store := by
  have push : KeptBytes m inner.mem [(childSlot c,8)] := by rw [child.store]; exact KeptBytes.store _ _ _
  have effect := result.memory
  refine ⟨effect.1.trans (push.space.trans view.space),?_⟩
  intro ptr mem low
  apply (effect.2 ptr low (keep ptr mem)).trans
  apply Eq.trans (push.load low ?_) (view.load ptr mem low)
  intro w hw; obtain rfl := List.mem_singleton.mp hw; exact view.protectSlot entry init mem

end ProvableZdr.Llama2c.Musl.Stdio.Exit
