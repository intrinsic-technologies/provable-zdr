import ProvableZdr.Llama2c.Compute.Forward.StackSlots

namespace ProvableZdr.Llama2c.ChatLoop.Alloc
open X86 X86Proofs LinuxUser LinuxUserProofs
open Compute.Forward (Slot Fits)
set_option maxRecDepth 10000

abbrev bottom (c : Call) := c.rsp-3408
abbrev sp (c : Call) := bottom c+1032
abbrev Room (c : Call) := Musl.Fmt.Region c.mem (bottom c) 3416
abbrev pc : BitVec 64 := 0x40553e

def saves (c : Call) : List Slot :=
  [⟨3400,64,word c.args 15⟩,⟨3392,64,word c.args 14⟩,⟨3384,64,word c.args 13⟩,
   ⟨3376,64,word c.args 12⟩,⟨3368,64,word c.args 5⟩,⟨3360,64,word c.args 3⟩]
def fields (c : Call) : List Slot :=
  [⟨1056,64,word c.args 7⟩,⟨1064,64,word c.args 6⟩,⟨1076,32,(word c.args 9).setWidth 32⟩,⟨1124,32,0⟩,⟨1024,64,pc⟩]
def stored (c : Call) := Slot.record (bottom c) c.mem (saves c++fields c)
def writes (c : Call) := (saves c++fields c).map (Slot.range (bottom c))

theorem frame (c : Call) : KeptBytes c.mem (stored c) (writes c) := Slot.frame ..

def savedValue (c : Call) (i : Fin 6) :=
  #[word c.args 3,word c.args 5,word c.args 12,word c.args 13,word c.args 14,word c.args 15][i.val]

structure Locals (c : Call) (m : KernelData) : Prop where
  transformer : memLoad m (sp c+24) 64=word c.args 7
  tokenizer : memLoad m (sp c+32) 64=word c.args 6
  steps : memLoad m (sp c+44) 32=(word c.args 9).setWidth 32
  count : memLoad m (sp c+92) 32=0
  saved : ∀ i : Fin 6, memLoad m (sp c+BitVec.ofNat 64 (2328+8*i.val)) 64=
    savedValue c i
  returnWord : memLoad m c.rsp 64=c.ret

/-- The full chat stack frame, including its caller's return word, survives
    the six pushes, four local initializations and the malloc return-address push. -/
theorem locals {c} (room : Room c) : Locals c (stored c) ∧ memLoad (stored c) (sp c-8) 64=pc := by
  have read (off bits : Nat) (fit : Fits off (bits/8) 3416)
      (ok : (saves c++fields c).all (fun s => decide (Slot.Valid 3416 off bits s))=true) :=
    Slot.load room (bits:=bits) fit (saves c++fields c) (fun _ h => of_decide_eq_true ((List.all_eq_true.mp ok) _ h))
  have at_ (i : Nat) : sp c+BitVec.ofNat 64 i=bottom c+BitVec.ofNat 64 (1032+i) := by
    rw [BitVec.ofNat_add]; exact BitVec.add_assoc ..
  have caller : bottom c+3408=c.rsp := BitVec.sub_add_cancel ..
  have push : sp c-8=bottom c+1024 := by unfold sp; bv_omega
  constructor
  · constructor
    · rw [show sp c+24=bottom c+1056 from at_ 24]; exact read 1056 64 ⟨by decide,by decide⟩ (by simp [saves,fields,Slot.Valid])
    · rw [show sp c+32=bottom c+1064 from at_ 32]; exact read 1064 64 ⟨by decide,by decide⟩ (by simp [saves,fields,Slot.Valid])
    · rw [show sp c+44=bottom c+1076 from at_ 44]; exact read 1076 32 ⟨by decide,by decide⟩ (by simp [saves,fields,Slot.Valid])
    · rw [show sp c+92=bottom c+1124 from at_ 92]; exact read 1124 32 ⟨by decide,by decide⟩ (by simp [saves,fields,Slot.Valid])
    · intro ⟨i,hi⟩
      rw [at_]
      rcases i with _|i
      · exact read 3360 64 ⟨by decide,by decide⟩ (by simp [saves,fields,Slot.Valid])
      rcases i with _|i
      · exact read 3368 64 ⟨by decide,by decide⟩ (by simp [saves,fields,Slot.Valid])
      rcases i with _|i
      · exact read 3376 64 ⟨by decide,by decide⟩ (by simp [saves,fields,Slot.Valid])
      rcases i with _|i
      · exact read 3384 64 ⟨by decide,by decide⟩ (by simp [saves,fields,Slot.Valid])
      rcases i with _|i
      · exact read 3392 64 ⟨by decide,by decide⟩ (by simp [saves,fields,Slot.Valid])
      rcases i with _|i
      · exact read 3400 64 ⟨by decide,by decide⟩ (by simp [saves,fields,Slot.Valid])
      omega
    · rw [← caller]
      exact (read 3408 64 ⟨by decide,by decide⟩ (by simp [saves,fields,Slot.Valid])).trans (congrArg (fun p => memLoad c.mem p 64) caller)
  · rw [push]; exact read 1024 64 ⟨by decide,by decide⟩ (by simp [saves,fields,Slot.Valid])

end ProvableZdr.Llama2c.ChatLoop.Alloc
