import ProvableZdr.Llama2c.ChatLoop.ForwardSite
import ProvableZdr.Llama2c.Img.Evals135
import ProvableZdr.Llama2c.Img.Evals136
import ProvableZdr.Llama2c.Musl.Fn.CString

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Filter
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open Compute.Greedy (Site)
open ForwardSite (lookup)
set_option maxRecDepth 10000

inductive Phase | first | second | ascii | white | print | flush
def label : Site → Phase → Nat
  | .initial,.first => 74 | .initial,.second => 75 | .initial,.ascii => 76
  | .initial,.white => 77 | .initial,.print => 78 | .initial,.flush => 79
  | .subsequent,.first => 61 | .subsequent,.second => 62 | .subsequent,.ascii => 63
  | .subsequent,.white => 64 | .subsequent,.print => 65 | .subsequent,.flush => 67
noncomputable def body : Site → Phase → Body KernelData
  | .initial,.first => b74 Img.place_chat | .initial,.second => b75 Img.place_chat | .initial,.ascii => b76 Img.place_chat
  | .initial,.white => b77 Img.place_chat | .initial,.print => b78 Img.place_chat | .initial,.flush => b79 Img.place_chat
  | .subsequent,.first => b61 Img.place_chat | .subsequent,.second => b62 Img.place_chat | .subsequent,.ascii => b63 Img.place_chat
  | .subsequent,.white => b64 Img.place_chat | .subsequent,.print => b65 Img.place_chat | .subsequent,.flush => b67 Img.place_chat
noncomputable def block (s : Site) (p : Phase) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"chat",label s p,0,⟨v,body s p,m⟩,[]⟩

def pointer (s : Site) (v : Regs) := match s with | .initial => word v 1 | .subsequent => word v 7
structure Live (v w : Regs) : Prop where
  saved : Keep v w
  rcx : w[1]=v[1]
  rdi : w[7]=v[7]
  df : w[22]=v[22]

theorem Live.trans {a b c} (x : Live a b) (y : Live b c) : Live a c :=
  ⟨x.saved.trans y.saved,y.rcx.trans x.rcx,y.rdi.trans x.rdi,y.df.trans x.df⟩
theorem Live.ptr {v w} (h : Live v w) (s : Site) : pointer s w=pointer s v := by
  cases s
  · exact congrArg (Value.get 64) h.rcx
  · exact congrArg (Value.get 64) h.rdi

def ascii (b : BitVec 8) := decide (32≤b.toNat ∧ b.toNat≤126)
def white (b : BitVec 8) := decide (9≤b.toNat ∧ b.toNat≤13)

private theorem firstZF : ∀ b : BitVec 8, (testFlags (b &&& b)).ZF.getD false=(b==0) := by decide +kernel
private theorem secondZF : ∀ b : BitVec 8, (!(cmpSpec b 0).ZF)=(b != 0) := by decide +kernel
private theorem asciiFlags : ∀ b : BitVec 8, let d := ((b.setWidth 64)-32).setWidth 32
    ((cmpSpec d 94).CF || (cmpSpec d 94).ZF)=ascii b := by decide +kernel
private theorem whiteFlags : ∀ b : BitVec 8, let d := (b.setWidth 64).setWidth 32-9
    (!((cmpSpec d 4).CF || (cmpSpec d 4).ZF))= !white b := by decide +kernel

local macro "close_filter_step" : tactic => `(tactic|
  (simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
    ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
   refine ⟨?_,?move,?_⟩
   case move => rfl
   first | exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl⟩ | exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩))

theorem first {v m b} (s : Site) (r : Readable m (pointer s v) 1) (byte : memLoad m (pointer s v) 8=b) :
    ∃ w, StepsLe Img.image 3 (block s .first v m) (block s (if b==0 then .flush else .second) w m) ∧
      Live v w ∧ word w 0=b.setWidth 64 := by
  have step : ∃ w, (block s .first v m).blockStep Img.image=.next (block s (if b==0 then .flush else .second) w m) ∧
      Live v w ∧ word w 0=b.setWidth 64 := by
    cases s <;> simp only [pointer,word] at r byte <;> simp only [block,label,body,Thread.blockStep_enter lookup]
    all_goals first | rw [b61_eval] | rw [b74_eval]
    all_goals rw [ite_eq_left r,byte,firstZF]
    all_goals cases h : b==0 <;> close_filter_step
  obtain ⟨w,go,post⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> decide),post⟩

theorem second {v m b} (s : Site) (r : Readable m (pointer s v+1) 1) (byte : memLoad m (pointer s v+1) 8=b) :
    ∃ w, StepsLe Img.image 2 (block s .second v m) (block s (if b != 0 then .print else .ascii) w m) ∧
      Live v w ∧ word w 0=word v 0 := by
  have step : ∃ w, (block s .second v m).blockStep Img.image=.next (block s (if b != 0 then .print else .ascii) w m) ∧
      Live v w ∧ word w 0=word v 0 := by
    cases s <;> simp only [pointer,word] at r byte <;> simp only [block,label,body,Thread.blockStep_enter lookup]
    all_goals first | rw [b62_eval] | rw [b75_eval]
    all_goals rw [ite_eq_left r,byte,secondZF]
    all_goals cases h : b != 0 <;> close_filter_step
  obtain ⟨w,go,post⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> decide),post⟩

theorem printable {v m} (s : Site) (b : BitVec 8) (a : word v 0=b.setWidth 64) :
    ∃ w, StepsLe Img.image 3 (block s .ascii v m) (block s (if ascii b then .print else .white) w m) ∧
      Live v w ∧ word w 0=word v 0 := by
  have step : ∃ w, (block s .ascii v m).blockStep Img.image=.next (block s (if ascii b then .print else .white) w m) ∧
      Live v w ∧ word w 0=word v 0 := by
    unfold word at a
    cases s <;> simp only [block,label,body,Thread.blockStep_enter lookup]
    all_goals first | rw [b63_eval] | rw [b76_eval]
    all_goals rw [a,asciiFlags]
    all_goals cases h : ascii b <;> close_filter_step
  obtain ⟨w,go,post⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> decide),post⟩

theorem whitespace {v m} (s : Site) (b : BitVec 8) (a : word v 0=b.setWidth 64) :
    ∃ w, StepsLe Img.image 3 (block s .white v m) (block s (if white b then .print else .flush) w m) ∧ Live v w := by
  have step : ∃ w, (block s .white v m).blockStep Img.image=.next (block s (if white b then .print else .flush) w m) ∧ Live v w := by
    unfold word at a
    cases s <;> simp only [block,label,body,Thread.blockStep_enter lookup]
    all_goals first | rw [b64_eval] | rw [b77_eval]
    all_goals rw [a,whiteFlags]
    all_goals cases h : white b <;> close_filter_step
  obtain ⟨w,go,post⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> decide),post⟩

end ProvableZdr.Llama2c.ChatLoop.Decode.Filter
