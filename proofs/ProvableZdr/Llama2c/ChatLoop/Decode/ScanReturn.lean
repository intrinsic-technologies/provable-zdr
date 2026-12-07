import ProvableZdr.Llama2c.ChatLoop.Decode.ScanCall
import ProvableZdr.Llama2c.Img.Evals134
import ProvableZdr.Llama2c.Img.Evals136

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Scan
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open Compute.Greedy (Site)
open ForwardSite (lookup)
set_option maxRecDepth 14000

noncomputable def reload (s : Site) (v : Regs) (m : KernelData) : Thread KernelData := match s with
  | .initial => ⟨"chat",73,0,⟨v,b73 Img.place_chat,m⟩,[]⟩
  | .subsequent => ⟨"chat",60,0,⟨v,b60 Img.place_chat,m⟩,[]⟩

noncomputable def nextBlock (s : Site) (bos hit : Bool) (v : Regs) (m : KernelData) :=
  if hit then encodedBlock s v m else if bos then Filter.block s .first v m else reload s v m

def pieceOff : Site → Bool → Nat
  | .subsequent,false => 72 | _,_ => 64

def tokenOff (bos : Bool) : Nat := if bos then 72 else 64

structure Saved (s : Site) (bos : Bool) (v : Regs) (m : KernelData) (ptr : BitVec 64) (token : BitVec 32) : Prop where
  ptrRead : Readable m (word v 4+BitVec.ofNat 64 (pieceOff s bos)) 8
  ptrEq : memLoad m (word v 4+BitVec.ofNat 64 (pieceOff s bos)) 64=ptr
  tokRead : s=.subsequent → Readable m (word v 4+BitVec.ofNat 64 (tokenOff bos)) 4
  tokEq : s=.subsequent → memLoad m (word v 4+BitVec.ofNat 64 (tokenOff bos)) 32=token

private theorem compared {v m ptr token} (s : Site) (bos : Bool) (save : Saved s bos v m ptr token) :
    let hit := (word v 0).setWidth 32==1
    ∃ w, StepsLe Img.image 4 (after s bos v m) (nextBlock s bos hit w m) ∧ Keep v w ∧ w[22]=v[22] ∧
      (bos=true → Filter.pointer s w=ptr) ∧ (s=.subsequent → (word w 1).setWidth 32=token) := by
  dsimp only
  have narrow (x : BitVec 32) : (x.setWidth 64).setWidth 32=x := by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64),BitVec.setWidth_eq]
  have one : ∃ w, (after s bos v m).blockStep Img.image=.next (nextBlock s bos ((word v 0).setWidth 32==1) w m) ∧
      Keep v w ∧ w[22]=v[22] ∧ (bos=true → Filter.pointer s w=ptr) ∧ (s=.subsequent → (word w 1).setWidth 32=token) := by
    obtain ⟨pr,pv,tr,tv⟩ := save
    cases s <;> cases bos
    all_goals
      simp only [after,label,body,Thread.blockStep_enter lookup]
      first | rw [b72_eval] | rw [b85_eval] | rw [b59_eval] | rw [b97_eval]
    case' initial.true => rw [ite_eq_left (show Readable m (v[4].get 64+64) 8 from pr)]
    case' subsequent.false => rw [ite_eq_left (show Readable m (v[4].get 64+64) 4 from tr rfl)]
    case' subsequent.true =>
      rw [ite_eq_left (show Readable m (v[4].get 64+64) 8 from pr),
        ite_eq_left (show Readable m (v[4].get 64+72) 4 from tr rfl)]
    all_goals
      simp only [cmpSpec_ZF,word]
      rcases Bool.eq_false_or_eq_true ((v[0].get 64).setWidth 32==1) with h|h <;>
        simp only [h,Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte,nextBlock,encodedBlock,Filter.block,
          Filter.label,Filter.body,reload,Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,
          Option.map_some,Thread.Outcome.ofOption_some]
    all_goals
      refine ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?ptr,?idx⟩
      case ptr => intro eq; cases eq <;> exact pv
      case idx =>
        intro eq; cases eq
        all_goals refine Eq.trans ?_ (tv rfl)
        all_goals exact narrow (memLoad m _ 32)
  obtain ⟨w,go,rest⟩ := one
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> cases bos <;> decide),rest⟩

private theorem restore {v m ptr} (s : Site) (nonnull : 0<ptr.toNat)
    (read : Readable m (word v 4+BitVec.ofNat 64 (pieceOff s false)) 8)
    (val : memLoad m (word v 4+BitVec.ofNat 64 (pieceOff s false)) 64=ptr) :
    ∃ w, StepsLe Img.image 3 (reload s v m) (Filter.block s .first w m) ∧
      ByteFrame s v w ∧ Filter.pointer s w=ptr := by
  have test : (testFlags (ptr &&& ptr)).ZF.getD false=false := by
    change ((ptr &&& ptr)==0)=false
    rw [BitVec.and_self,beq_eq_false_iff_ne]
    intro zero; rw [zero] at nonnull; exact (Nat.lt_irrefl 0) nonnull
  have one : ∃ w, (reload s v m).blockStep Img.image=.next (Filter.block s .first w m) ∧
      ByteFrame s v w ∧ Filter.pointer s w=ptr := by
    cases s <;> simp only [reload,Thread.blockStep_enter lookup]
    all_goals first | rw [b73_eval] | rw [b60_eval]
    case' initial =>
      change Readable m (v[4].get 64+64) 8 at read
      change memLoad m (v[4].get 64+64) 64=ptr at val
    case' subsequent =>
      change Readable m (v[4].get 64+72) 8 at read
      change memLoad m (v[4].get 64+72) 64=ptr at val
    all_goals
      rw [ite_eq_left read,val,test]
      simp only [Bool.false_eq_true,↓reduceIte,Filter.block,Filter.label,Filter.body,Thread.transfer_jump_local,
        Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      refine ⟨_,rfl,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩,rfl⟩
      intro eq; cases eq <;> rfl
  obtain ⟨w,go,post⟩ := one
  cases s <;> exact ⟨w,StepsLe.blockAt lookup go (by decide),post⟩

/-- The actual scanner status selects the byte-pair lookup on a conversion
    or the original, nonnull piece on EOF/mismatch. Both later-turn paths
    restore ECX from their different four-byte spill slots. -/
theorem routed {v m ptr token} (s : Site) (bos : Bool) (nonnull : 0<ptr.toNat)
    (save : Saved s bos v m ptr token) :
    let hit := (word v 0).setWidth 32==1
    ∃ w, StepsLe Img.image 7 (after s bos v m) (if hit then encodedBlock s w m else Filter.block s .first w m) ∧
      Keep v w ∧ w[22]=v[22] ∧ (hit=false → Filter.pointer s w=ptr) ∧
      (s=.subsequent → (word w 1).setWidth 32=token) := by
  dsimp only
  obtain ⟨u,go,kept,df,pointer,tok⟩ := compared s bos save
  cases hit : (word v 0).setWidth 32==1 with
  | true =>
    rw [hit] at go
    exact ⟨u,go.mono (by decide),kept,df,(fun h => nomatch h),tok⟩
  | false =>
    rw [hit] at go
    cases bos with
    | true => exact ⟨u,go.mono (by decide),kept,df,fun _ => pointer rfl,tok⟩
    | false =>
      have sp : word u 4=word v 4 := congrArg (Value.get 64) kept.2.1
      obtain ⟨w,next,live,ptrEq⟩ := restore (v:=u) s nonnull (sp ▸ save.ptrRead) (sp ▸ save.ptrEq)
      exact ⟨w,go.trans next,kept.trans live.kept,live.df.trans df,fun _ => ptrEq,fun sub =>
        (congrArg (fun x : Value => (x.get 64).setWidth 32) (live.token sub)).trans (tok sub)⟩

end ProvableZdr.Llama2c.ChatLoop.Decode.Scan
