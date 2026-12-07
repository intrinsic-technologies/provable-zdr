import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Block
import ProvableZdr.Llama2c.ChatLoop.Output.Route
namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open Llama2c.ChatLoop Llama2c.ChatLoop.Output Parts.Chat
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
open Compute.Greedy (Site)
open Assistant (index length)
set_option maxRecDepth 16000

open Llama2c.Main.BuildTokenizerSampler
private theorem keeps19 : BodyKeeps (b19 Img.place_chat) := by check_file_body b19
private theorem keeps42 : BodyKeeps (b42 Img.place_chat) := by check_file_body b42
private theorem keeps20 : BodyKeeps (b20 Img.place_chat) := by check_file_body b20
private theorem keeps54 : BodyKeeps (b54 Img.place_chat) := by check_file_body b54
private theorem keeps43 : BodyKeeps (b43 Img.place_chat) := by check_file_body b43
private theorem keeps50 : BodyKeeps (b50 Img.place_chat) := by check_file_body b50
private theorem keeps55 : BodyKeeps (b55 Img.place_chat) := by check_file_body b55
private theorem keeps51 : BodyKeeps (b51 Img.place_chat) := by check_file_body b51
private theorem countTest (v : Regs) (i : (index v).toNat<2^31) (n : (length v).toNat<2^31) :
    let a := cmpSpec (index v) (length v)
    let b := cmpSpec (length v) (index v)
    (a.SF != a.OF)=pending v ∧ (!(b.ZF || (b.SF != b.OF)))=pending v := by
  have sign (x : BitVec 32) (fits : x.toNat<2^31) : x.toInt=x.toNat :=
    BitVec.toInt_eq_toNat_of_msb (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega))
  dsimp only
  rw [X86Proofs.Refine.cmpSpec_lt,cmpSpec_ZF,X86Proofs.Refine.cmpSpec_lt,X86Proofs.Refine.beq_or_toInt_lt,
    sign _ i,sign _ n]
  simp only [pending,Int.ofNat_lt,Int.ofNat_le]
  refine ⟨trivial,?_⟩
  by_cases h : (index v).toNat<(length v).toNat
  · simp [h,Nat.not_le.mpr h]
  · simp [h,Nat.le_of_not_gt h]

/-- Both greedy scans first compare the post-increment user index and the
    encoded count. The first site uses JL, the subsequent site uses JG with
    the operands reversed. A pending token suppresses decode. -/
private theorem tested (s : Site) (v : Regs) (m : KernelData)
    (i : (index v).toNat<2^31) (n : (length v).toNat<2^31) :
    ∃ w, WalkLe 2 ((s.atPhase .finish Img.place_chat v m).withStack []) (test s (pending v) w m []) ∧
      Keep v w ∧ w[1]=v[1] ∧ w[22]=v[22] := by
  obtain ⟨first,second⟩ := countTest v i n
  unfold index length word at first second
  have run : ∃ w, ((s.atPhase .finish Img.place_chat v m).withStack []).blockStep Img.image=.next (test s (pending v) w m []) ∧
      Keep v w ∧ w[1]=v[1] ∧ w[22]=v[22] := by
    cases s <;> simp only [Site.atPhase,Site.label,Site.body,Thread.withStack,Thread.blockStep_enter lookup]
    all_goals first | rw [b19_eval,first] | rw [b42_eval,second]
    all_goals cases more : pending v <;> simp only [Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨w,step,rest⟩ := run
  exact ⟨w,chatBlockRun rfl rfl rfl step (by cases s <;> first | exact keeps19 | exact keeps42) (by cases s <;> exact of_decide_eq_true rfl) (by change max 1 (counts (s.label .finish)).length≤2; cases s <;> exact of_decide_eq_true rfl),rest⟩

private theorem eosTest (s : Site) (more : Bool) (v : Regs) (m : KernelData) :
    ∃ w, WalkLe 3 (test s more v m [])
      (if more && !(eos s v) then suppressed s w m [] else atAction s (action more (eos s v)) w m []) ∧
      Passed s more v w := by
  have step : ∃ w, (test s more v m []).blockStep Img.image=.next
      (if more && !(eos s v) then suppressed s w m [] else atAction s (action more (eos s v)) w m []) ∧
      Passed s more v w := by
    generalize eq : eos s v=flag
    cases s <;> cases more <;> simp only [test,testLabel,testBody,Thread.blockStep_enter lookup]
    all_goals first | rw [b20_eval] | rw [b54_eval] | rw [b43_eval] | rw [b50_eval]
    all_goals simp only [cmpSpec_ZF]
    all_goals unfold eos Site.index word at eq
    all_goals cases flag <;> simp only [eq,Bool.false_eq_true,Bool.not_false,Bool.not_true,Bool.and_false,
      Bool.false_and,Bool.true_and,action,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,one,rest⟩ := step
  exact ⟨w,chatBlockRun rfl rfl rfl one (by cases s <;> cases more <;> first | exact keeps20 | exact keeps54 | exact keeps43 | exact keeps50) (by cases s <;> cases more <;> exact of_decide_eq_true rfl) (by cases s <;> cases more <;> exact of_decide_eq_true rfl),rest⟩

private theorem jumpBank (s : Site) (v : Regs) : v.select (RegMap.args (entryMap (live (jumpLabel s))) 55)=v := by
  have id : ∀ j : Fin Reg.count, (RegMap.args (entryMap (live (jumpLabel s))) 55)[j]=j := by cases s <;> decide +kernel
  apply Vector.ext; intro i hi
  simp only [Values.getElem_select]
  exact congrArg (fun j : Fin Reg.count => v[j]) (id ⟨i,hi⟩)

private theorem skip (s : Site) (v : Regs) (m : KernelData) :
    WalkLe 1 (suppressed s v m []) (atAction s .next v m []) := by
  have step : (suppressed s v m []).blockStep Img.image=.next (atAction s .next v m []) := by
    cases s <;> simp only [suppressed,jumpLabel,jumpBody,Thread.blockStep_enter lookup]
    all_goals first | rw [b55_eval] | rw [b51_eval]
    all_goals simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    case initial => exact congrArg (fun w => Thread.Outcome.next (atAction .initial .next w m [])) (jumpBank .initial v)
    case subsequent => exact congrArg (fun w => Thread.Outcome.next (atAction .subsequent .next w m [])) (jumpBank .subsequent v)
  exact chatBlockRun rfl rfl rfl step (by cases s <;> first | exact keeps55 | exact keeps51) (by cases s <;> exact of_decide_eq_true rfl) (by cases s <;> exact of_decide_eq_true rfl)

/-- From the linked greedy scan, branch to decode exactly for an exhausted
    prompt and non-EOS ForwardSite.sample, to putchar for EOS, or directly to the loop
    limit test. Retain the values used by decode and the next token choice. -/
theorem route (s : Site) (v : Regs) (m : KernelData)
    (i : (Assistant.index v).toNat<2^31) (n : (Assistant.length v).toNat<2^31) :
    ∃ w, WalkLe 6 ((s.atPhase .finish Img.place_chat v m).withStack [])
      (atAction s (action (pending v) (eos s v)) w m []) ∧ Passed s (pending v) v w := by
  obtain ⟨u,lead,kept,cx,df⟩ := tested s v m i n
  have stop : eos s u=eos s v := by cases s <;> simp only [eos,Site.index,word,kept.2.2.2.2.2.2.1,cx]
  obtain ⟨w,check,pass⟩ := eosTest s (pending v) u m
  rw [stop] at check
  have old : r15 s (pending v) u=r15 s (pending v) v := by cases s <;> cases pending v <;> simp only [r15,word,cx,kept.2.2.2.2.2.2.1]
  have bank : Assistant.LoopKept v u := ⟨kept.2.1,kept.2.2.2.2.1,kept.2.2.2.2.2.1,kept.2.2.2.2.2.2.2,df⟩
  refine ⟨w,?_,bank.trans pass.kept,pass.bx.trans kept.1,pass.bp.trans kept.2.2.1,
    pass.count.trans kept.2.2.2.1,pass.next.trans cx,pass.previous.trans old⟩
  by_cases h : (pending v && !(eos s v))=true
  · rw [ite_eq_left h] at check
    obtain ⟨more,notEOS⟩ := Bool.and_eq_true_iff.mp h
    have no : eos s v=false := by cases q : eos s v <;> simp_all
    rw [more,no]
    exact (lead.trans check).trans (skip s w m)
  · rw [ite_eq_right h] at check
    exact (lead.trans check).mono (by decide)

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
