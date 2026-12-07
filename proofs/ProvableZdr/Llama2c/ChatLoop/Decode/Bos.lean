import ProvableZdr.Llama2c.ChatLoop.Decode.Lookup
import ProvableZdr.Llama2c.ChatLoop.Decode.Classes
import ProvableZdr.Llama2c.Musl.Fn.TrinkleSift
import ProvableZdr.Llama2c.Img.Evals139

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Bos
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open Compute.Greedy (Site)
open ForwardSite (lookup)
set_option maxRecDepth 14000

def label : Site → Bool → Nat
  | .initial,true => 104 | .initial,false => 84 | .subsequent,true => 95 | .subsequent,false => 96

noncomputable def body : Site → Bool → Body KernelData
  | .initial,true => b104 Img.place_chat | .initial,false => b84 Img.place_chat
  | .subsequent,true => b95 Img.place_chat | .subsequent,false => b96 Img.place_chat

noncomputable def block (s : Site) (advance : Bool) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"chat",label s advance,0,⟨v,body s advance,m⟩,[]⟩

def writes (s : Site) (v : Regs) : List Range := match s with
  | .initial => [] | .subsequent => [(word v 4+72,4)]

noncomputable def save (s : Site) (v : Regs) (m : KernelData) := match s with
  | .initial => m | .subsequent => memStore m (word v 4+72) ((word v 1).setWidth 32)

theorem saved (s : Site) (v : Regs) (m : KernelData) : KeptBytes m (save s v m) (writes s v) := by
  cases s
  · exact KeptBytes.refl ..
  · exact KeptBytes.store ..

private theorem test {v m byte} (s : Site) (rd : Readable m (Filter.pointer s v) 1)
    (first : memLoad m (Filter.pointer s v) 8=byte) (wr : s=.subsequent → Writable Img.code m (word v 4+72) 4) :
    ∃ w, StepsLe Img.image 3 (Lookup.block s .bos v m) (block s (byte==32) w (save s v m)) ∧
      ByteFrame s v w ∧ Filter.pointer s w=Filter.pointer s v := by
  have step : ∃ w, (Lookup.block s .bos v m).blockStep Img.image=.next (block s (byte==32) w (save s v m)) ∧
      ByteFrame s v w ∧ Filter.pointer s w=Filter.pointer s v := by
    cases s <;> simp only [Filter.pointer,word] at rd first <;>
      simp only [Lookup.block,Lookup.label,Lookup.body,block,Thread.blockStep_enter lookup]
    · rw [b83_eval,ite_eq_left rd,first,cmpSpec_ZF]
      cases h : byte==32 <;>
        simp only [Bool.false_eq_true,↓reduceIte,label,body,Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,
          Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some] <;>
        exact ⟨_,rfl,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,fun _ => rfl⟩,rfl⟩
    · have write := wr rfl
      simp only [word] at write
      rw [b94_eval]; dsimp only; rw [image_code,ite_eq_left rd,ite_eq_left write,first,cmpSpec_ZF]
      cases h : byte==32 <;>
        simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,label,body,Thread.transfer_jump_local,
          Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some] <;>
        exact ⟨_,rfl,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,fun _ => rfl⟩,rfl⟩
  obtain ⟨w,go,rest⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> decide),rest⟩

private theorem advance (s : Site) (v : Regs) (m : KernelData) :
    ∃ w, StepsLe Img.image 2 (block s true v m) (block s false w m) ∧
      ByteFrame s v w ∧ Filter.pointer s w=Filter.pointer s v+1 := by
  have step : ∃ w, (block s true v m).blockStep Img.image=.next (block s false w m) ∧
      ByteFrame s v w ∧ Filter.pointer s w=Filter.pointer s v+1 := by
    cases s <;> simp only [block,label,body,Thread.blockStep_enter lookup]
    all_goals first | rw [b104_eval] | rw [b95_eval]
    all_goals
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      refine ⟨_,rfl,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩,rfl⟩
      intro eq; cases eq <;> rfl
  obtain ⟨w,go,rest⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> decide),rest⟩

private theorem afterStrip {m p bs} (a : CString m p bs) :
    CString m (if (bs.headD 0).toBitVec==32 then p+1 else p) (strip bs) := by
  cases bs with
  | nil => exact a
  | cons x xs =>
    by_cases head : x=32
    · subst x; exact a.tail
    · have neq : x.toBitVec≠32 := fun h => head (UInt8.toBitVec_inj.mp h)
      have skip : (x.toBitVec==32)=false := beq_eq_false_iff_ne.mpr neq
      change CString m (if (x.toBitVec==32) then p+1 else p) (strip (x::xs))
      rw [skip]; simpa [strip,head] using a

/-- After BOS, the scanner sees exactly the source string with one leading
    ASCII space removed. The subsequent copy also saves ECX at RSP+72. -/
theorem trim {v m bs} (s : Site) (str : CString m (Filter.pointer s v) bs)
    (wr : s=.subsequent → Writable Img.code m (word v 4+72) 4)
    (away : ∀ r∈writes s v, Apart m (Filter.pointer s v) (bs.length+1) r.1 r.2) :
    ∃ w, StepsLe Img.image 5 (Lookup.block s .bos v m) (block s false w (save s v m)) ∧
      CString (save s v m) (Filter.pointer s w) (strip bs) ∧ ByteFrame s v w ∧
      Filter.pointer s w=(if (bs.headD 0).toBitVec==32 then Filter.pointer s v+1 else Filter.pointer s v) := by
  have text := afterStrip (Trinkle.unchangedString str (saved s v m) away)
  obtain ⟨u,go,first,ptr⟩ := test s str.head.1 str.head.2 wr
  cases h : (bs.headD 0).toBitVec==32 with
  | false =>
    simp only [h,Bool.false_eq_true,↓reduceIte] at go text
    exact ⟨u,go.mono (by decide),ptr ▸ text,first,ptr⟩
  | true =>
    simp only [h,↓reduceIte] at go text
    obtain ⟨w,next,last,inc⟩ := advance s u (save s v m)
    rw [ptr] at inc
    exact ⟨w,go.trans next,inc ▸ text,⟨first.kept.trans last.kept,last.df.trans first.df,
      fun eq => (last.token eq).trans (first.token eq)⟩,inc⟩

end ProvableZdr.Llama2c.ChatLoop.Decode.Bos
