import ProvableZdr.Llama2c.BuildTokenizer.EncodeInstall
import ProvableZdr.Llama2c.BuildTokenizer.EncodeFault

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Calls.Tokenizer Mallocng Img.Fn.encode

def installed (c : Call) := memStore c.mem (word c.args 13+16) (word c.args 0)

structure IndexReturnRoom (c : Call) (t : Tables) : Prop where
  spill : Readable c.mem (c.rsp+4) 4
  size : memLoad c.mem (c.rsp+4) 32=32000
  slot : Writable Img.image.code c.mem (word c.args 13+16) 8
  table : Readable c.mem (word c.args 13) 8
  vocab : memLoad c.mem (word c.args 13) 64=t.vocab
  apart : Apart c.mem (word c.args 13) 8 (word c.args 13+16) 8
  count : word c.args 12=32000

/-- Install malloc's result even on failure, reload the vocabulary pointer
    and expose the registers at the first index initialization store. -/
theorem indexReturn {c t} (s : Frames) (r : IndexReturnRoom c t) :
    ∃ x, StepsLe Img.image 16 (block 46 b46 c.args c.mem s) (block 48 b48 x (installed c) s) ∧
      IndexRegs x t (word c.args 0) 0 ∧ x[2]=⟨64,word c.args 0⟩ ∧
      RegistersKeptBut [0,2,6,7,19,20,21] c.args x := by
  obtain ⟨y,set,arg,_,held⟩ := indexResult c s r.spill r.size r.slot
  have base : word y 13=word c.args 13 := congrArg (Value.get 64) (held.get 13 (by decide) (by decide))
  have ax : word y 0=word c.args 0 := congrArg (Value.get 64) (held.get 0 (by decide) (by decide))
  have frame := KeptBytes.store c.mem (word c.args 13+16) (word c.args 0)
  have rd := frame.readable r.table
  have val := (frame.load (n:=64) r.table.1 (fun z hz => List.mem_singleton.mp hz ▸ r.apart)).trans r.vocab
  obtain ⟨x,start,reg,dx,kept⟩ := beginIndex (v:=y) (m:=installed c) (dst:=word c.args 0) (t:=t) s (base ▸ rd) (base ▸ val) ax
    (by change Value.get 64 y[7]=_; rw [arg]; rfl) ((congrArg (Value.get 64) (held.get 12 (by decide) (by decide))).trans r.count)
  rw [ax] at dx
  exact ⟨x,(StepsLe.blockAt (F:=ir Img.place_encode) encodeFn set (by decide : max 1 (counts 46).length≤8)).trans
    (StepsLe.blockAt (F:=ir Img.place_encode) encodeFn start (by decide : max 1 (counts 47).length≤8)),reg,dx,
    fun j hj => (kept j (by intro e; apply hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at e ⊢; omega)).trans (held j (by intro e; apply hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at e ⊢; omega))⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
