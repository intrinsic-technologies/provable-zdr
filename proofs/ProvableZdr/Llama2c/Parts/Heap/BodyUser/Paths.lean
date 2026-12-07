import ProvableZdr.Llama2c.Parts.Heap.BodyUser.Walk
import ProvableZdr.Llama2c.ChatLoop.Loop.PipeSelect
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Chat.Part1

namespace ProvableZdr.Llama2c.Parts.Heap.BodyUser

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat Llama2c.Main.BuildTokenizerSampler
open Img.Fn.chat
open ForwardSite (lookup)
open Compute.Greedy (Site)
open Output Output.Limit Assistant

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
private theorem keeps22 : BodyKeeps (b22 Img.place_chat) := by check_file_body b22
private theorem keeps23 : BodyKeeps (b23 Img.place_chat) := by check_file_body b23
private theorem keeps24 : BodyKeeps (b24 Img.place_chat) := by check_file_body b24
private theorem keeps34 : BodyKeeps (b34 Img.place_chat) := by check_file_body b34
private theorem keeps35 : BodyKeeps (b35 Img.place_chat) := by check_file_body b35
private theorem keeps45 : BodyKeeps (b45 Img.place_chat) := by check_file_body b45

private theorem blockWalk {t u : Thread KernelData} (go : t.blockStep Img.image = .next u)
    (fn : t.fn = "chat") (st : t.stack = mainCaller) (idx : t.index = 0)
    (label : t.label ∈ [22,23,24,34,35,45]) (nonempty : 0 < (counts t.label).length)
    (keep : BodyKeeps t.cursor.body) (loc : ExpiryLocal Img.code t.cursor.body)
    (apart : Basic.Space.FilesApart t.cursor.store) : Walk t u := by
  have found : Img.image.func t.fn = some (ir Img.place_chat) := fn ▸ lookup
  apply withinBlock (StepsN.of_blockStep found go) fn st _ label keep loc apart
  change t.index + max 1 ((counts t.label).length-t.index) ≤ (counts t.label).length
  omega
private theorem check {s v m bound} (apart : Basic.Space.FilesApart m) (rd : Readable m (word v 4+44) 4) (limit : memLoad m (word v 4+44) 32=bound) :
    ∃ w, Walk (atAction s .next v m mainCaller)
      (if Limit.position s v==bound then finalLine w m mainCaller else more s w m mainCaller) ∧ Keep v w ∧ w[22]=v[22] := by
  have go : ∃ w, (atAction s .next v m mainCaller).blockStep Img.image=.next
      (if Limit.position s v==bound then finalLine w m mainCaller else more s w m mainCaller) ∧ Keep v w ∧ w[22]=v[22] := by
    unfold word at rd limit
    cases s <;> simp only [atAction,nextLabel,nextBody,Thread.blockStep_enter lookup]
    all_goals first | rw [b22_eval] | rw [b45_eval]
    all_goals rw [ite_eq_left rd,limit]
    all_goals simp only [cmpSpec_ZF,Limit.position,word]
    case initial =>
      by_cases hit : bound=1
      · have forward := beq_iff_eq.mpr hit
        have backward := beq_iff_eq.mpr hit.symm
        simp only [forward,backward,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
        exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
      · have forward : (bound==1)=false := by simpa using hit
        have backward : (1==bound)=false := by simpa using Ne.symm hit
        simp only [forward,backward,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
        exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    case subsequent =>
      by_cases hit : bound=(v[5].get 64).setWidth 32
      · have forward := beq_iff_eq.mpr hit
        have backward := beq_iff_eq.mpr hit.symm
        simp only [forward,backward,Bool.not_true,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
        exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
      · have forward : (bound==(v[5].get 64).setWidth 32)=false := by simpa using hit
        have backward : ((v[5].get 64).setWidth 32==bound)=false := by simpa using Ne.symm hit
        simp only [forward,backward,Bool.not_false,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
        exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨w,step,rest⟩ := go
  refine ⟨w,?_,rest⟩
  cases s with
  | initial =>
    exact blockWalk step rfl rfl rfl (by decide : 22 ∈ [22,23,24,34,35,45])
      (by decide : 0 < (counts 22).length) keeps22 (Certificates.ChatCode.Locality.Chat.Part1.b22 _ _) apart
  | subsequent =>
    exact blockWalk step rfl rfl rfl (by decide : 45 ∈ [22,23,24,34,35,45])
      (by decide : 0 < (counts 45).length) keeps45 (Certificates.ChatCode.Locality.Chat.Part1.b45 _ _) apart

private theorem advance (s : Compute.Greedy.Site) (v : Regs) (m : KernelData) (apart : Basic.Space.FilesApart m) :
    ∃ w, Walk (more s v m mainCaller) (promptTest w m mainCaller) ∧ Advanced s v w := by
  cases s with
  | subsequent => exact ⟨v,.done _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | initial =>
    have go : ∃ w, (firstMore v m mainCaller).blockStep Img.image=.next (promptTest w m mainCaller) ∧ Advanced .initial v w := by
      simp only [firstMore,Thread.blockStep_enter lookup,b23_eval,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨w,move,state⟩ := go
    exact ⟨w,blockWalk move rfl rfl rfl (by decide : 23 ∈ [22,23,24,34,35,45])
      (by decide : 0 < (counts 23).length) keeps23 (Certificates.ChatCode.Locality.Chat.Part1.b23 _ _) apart,state⟩

private theorem limitBranch (v : Regs) (m : KernelData) (apart : Basic.Space.FilesApart m) :
    ∃ w, Walk (promptTest v m mainCaller)
      (if wantsUser v then Guide.start .again w m mainCaller else Assistant.choose w m mainCaller) ∧ Keep v w ∧ w[22]=v[22] := by
  have go : ∃ w, (promptTest v m mainCaller).blockStep Img.image=.next
      (if wantsUser v then Guide.start .again w m mainCaller else Assistant.choose w m mainCaller) ∧ Keep v w ∧ w[22]=v[22] := by
    simp only [promptTest,Thread.blockStep_enter lookup,b24_eval,BitVec.and_self,Refine.testFlags_ZF,wantsUser,word]
    by_cases q : (v[14].get 64).setWidth 8=(0 : BitVec 8)
    · have yes := beq_iff_eq.mpr q
      simp only [bne,yes,Bool.not_true,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    · have no : ((v[14].get 64).setWidth 8 == (0 : BitVec 8))=false := by simpa using q
      simp only [bne,no,Bool.not_false,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨w,step,state⟩ := go
  exact ⟨w,blockWalk step rfl rfl rfl (by decide : 24 ∈ [22,23,24,34,35,45])
      (by decide : 0 < (counts 24).length) keeps24 (Certificates.ChatCode.Locality.Chat.Part1.b24 _ _) apart,state⟩

/-- At both loop copies, a release Limit.position of 512 reaches the trailing
    putchar. Earlier positions test the low byte of R14 and enter the
    repeated user guide or select the next model token. -/
theorem limitWalk (s : Compute.Greedy.Site) (v : Regs) (m : KernelData) (apart : Basic.Space.FilesApart m)
    (rd : Readable m (word v 4+44) 4) (limit : memLoad m (word v 4+44) 32=512) :
    ∃ w, Walk (atAction s .next v m mainCaller)
      (if Limit.position s v==512 then finalLine w m mainCaller else if wantsUser v then Guide.start .again w m mainCaller else Assistant.choose w m mainCaller) ∧
      (Limit.position s v=512 → Keep v w ∧ w[22]=v[22]) ∧ (Limit.position s v≠512 → Advanced s v w) := by
  obtain ⟨u,path,k,df⟩ := check (s:=s) apart rd limit
  by_cases done_ : Limit.position s v=512
  · simp only [done_,beq_self_eq_true,↓reduceIte] at path ⊢
    exact ⟨u,path,fun _ => ⟨k,df⟩,fun h => (h rfl).elim⟩
  · simp only [beq_iff_eq,done_,↓reduceIte] at path ⊢
    obtain ⟨x,step,a⟩ := advance s u m apart
    obtain ⟨w,hop,end_,bits⟩ := limitBranch x m apart
    have turn : wantsUser x=wantsUser v := by unfold wantsUser word; rw [a.turn,k.2.2.2.2.2.1]
    rw [turn] at hop
    have posEq : Limit.position s u=Limit.position s v := by cases s <;> simp only [Limit.position,word,k.2.2.1]
    refine ⟨w,(path.trans step).trans hop,fun h => h.elim,fun _ => ?_⟩
    rcases end_ with ⟨bx,sp,bp,len,sam,eot,token,ctrl⟩
    exact ⟨sp.trans (a.stack.trans k.2.1),(congrArg (fun r : Value => (r.get 64).setWidth 32) bp).trans (a.position.trans posEq),
      bx.trans (a.bx.trans k.1),len.trans (a.length.trans k.2.2.2.1),sam.trans (a.sampler.trans k.2.2.2.2.1),
      eot.trans (a.turn.trans k.2.2.2.2.2.1),token.trans (a.token.trans k.2.2.2.2.2.2.1),
      ctrl.trans (a.controls.trans k.2.2.2.2.2.2.2),bits.trans (a.df.trans df)⟩


private theorem chooseBranch (v : Regs) (m : KernelData) (apart : Basic.Space.FilesApart m) {i n : Nat}
    (idx : index v=BitVec.ofNat 32 i) (num : length v=BitVec.ofNat 32 n) (iFit : i<2^31) (nFit : n<2^31) :
    ∃ w, Walk (choose v m mainCaller)
      (if i<n then takePrompt w m mainCaller else (ForwardSite.block .subsequent w m).withStack mainCaller) ∧
      LoopKept v w ∧ w[5]=v[5] ∧ w[12]=v[12] ∧ w[3]=v[3] ∧ w[15]=v[15] := by
  have cmp := compareCounters i n iFit nFit
  unfold index word at idx; unfold length word at num
  have test : ∃ w, (choose v m mainCaller).blockStep Img.image=.next
      (if i<n then takePrompt w m mainCaller else (ForwardSite.block .subsequent w m).withStack mainCaller) ∧
      LoopKept v w ∧ w[5]=v[5] ∧ w[12]=v[12] ∧ w[3]=v[3] ∧ w[15]=v[15] := by
    simp only [choose,Thread.blockStep_enter lookup,b34_eval,idx,num,cmp]
    by_cases h : i<n
    · simp only [h,show ¬n≤i by omega,decide_false,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    · simp only [h,show n≤i by omega,decide_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,step,keep⟩ := test
  exact ⟨w,blockWalk step rfl rfl rfl (by decide : 34 ∈ [22,23,24,34,35,45])
      (by decide : 0 < (counts 34).length) keeps34 (Certificates.ChatCode.Locality.Chat.Part1.b34 _ _) apart,keep⟩

private theorem forced (v : Regs) (m : KernelData) (apart : Basic.Space.FilesApart m) {i : Nat}
    (idx : index v=BitVec.ofNat 32 i) (small : i<2^31) (slot : Readable m (word v 4+8) 8)
    (src : Readable m (cell (array v m) i) 4) :
    ∃ w, Walk (takePrompt v m mainCaller) ((ForwardSite.block .subsequent w m).withStack mainCaller) ∧
      LoopKept v w ∧ w[5]=v[5] ∧ w[12]=v[12] ∧ index w=BitVec.ofNat 32 (i+1) ∧
      ForwardSite.token .subsequent w=memLoad m (cell (array v m) i) 32 := by
  have scaled : (index v).signExtend 64 <<< 2=BitVec.ofNat 64 (4*i) := by
    rw [idx,Compute.Matmul.signExtendIndex small,Compute.Matmul.scalarOffset]
  unfold index word at scaled idx
  change Readable m (v[4].get 64+8) 8 at slot
  unfold cell array word at src
  have exec : ∃ w, (takePrompt v m mainCaller).blockStep Img.image=.next ((ForwardSite.block .subsequent w m).withStack mainCaller) ∧
      LoopKept v w ∧ w[5]=v[5] ∧ w[12]=v[12] ∧ index w=BitVec.ofNat 32 (i+1) ∧
      ForwardSite.token .subsequent w=memLoad m (cell (array v m) i) 32 := by
    simp only [takePrompt,Thread.blockStep_enter lookup,b35_eval,ite_eq_left slot,scaled,ite_eq_left src,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,?_,?_⟩
    · change (((v[3].get 64).setWidth 32+1).setWidth 64).setWidth 32=_
      rw [idx,BitVec.ofNat_add]; simp
    · simp [ForwardSite.token,cell,array,word,Value.get]
  obtain ⟨w,step,rest⟩ := exec
  exact ⟨w,blockWalk step rfl rfl rfl (by decide : 35 ∈ [22,23,24,34,35,45])
      (by decide : 0 < (counts 35).length) keeps35 (Certificates.ChatCode.Locality.Chat.Part1.b35 _ _) apart,rest⟩

/-- Every subsequent ChatLoop.position selects the next forced prompt token if one
    remains, or retains the previous greedy ForwardSite.sample. Both reach the same forward
    CALL with an in-vocabulary token and the original ChatLoop.position register. -/
private theorem chooseWalk (v : Regs) (m : KernelData) (apart : Basic.Space.FilesApart m) {i n : Nat}
    (idx : index v=BitVec.ofNat 32 i) (num : length v=BitVec.ofNat 32 n) (iFit : i<2^31)
    (slot : Readable m (word v 4+8) 8) (tokens : Tokens m (array v m) n)
    (sample : n≤i → (ForwardSite.token .subsequent v).toNat<32000) :
    ∃ w, Walk (choose v m mainCaller) ((ForwardSite.block .subsequent w m).withStack mainCaller) ∧
      LoopKept v w ∧ w[5]=v[5] ∧ w[12]=v[12] ∧ index w=BitVec.ofNat 32 (if i<n then i+1 else i) ∧
      ForwardSite.token .subsequent w=(if i<n then memLoad m (cell (array v m) i) 32 else ForwardSite.token .subsequent v) ∧
      (ForwardSite.token .subsequent w).toNat<32000 := by
  obtain ⟨u,leading,kept,pos,len,bx,last⟩ := chooseBranch v m apart idx num iFit tokens.length
  have ui : index u=BitVec.ofNat 32 i := by unfold index word at idx ⊢; rw [bx]; exact idx
  have us : word u 4=word v 4 := congrArg (Value.get 64) kept.stack
  have arr : array u m=array v m := by unfold array; rw [us]
  by_cases h : i<n
  · rw [ite_eq_left h] at leading
    obtain ⟨w,tail,bank,pos',len',idx',token⟩ := forced u m apart ui iFit (us ▸ slot) (arr ▸ tokens.read i h)
    rw [arr] at token
    exact ⟨w,leading.trans tail,kept.trans bank,pos'.trans pos,len'.trans len,by simpa [h] using idx',
      by simpa [h] using token,token ▸ tokens.vocab i h⟩
  · rw [ite_eq_right h] at leading
    have eq : ForwardSite.token .subsequent u=ForwardSite.token .subsequent v := by simp only [ForwardSite.token,word,last]
    exact ⟨u,leading,kept,pos,len,by simpa [h] using ui,by simpa [h] using eq,eq ▸ sample (by omega)⟩


open Loop
private theorem slot {c m H timer user} (h : Storage c m H timer user) (i n : Nat) (fit : i+n≤2384) (nz : 0<n) :
    Readable m (Alloc.sp c.caller+BitVec.ofNat 64 i) n := by
  have addr : Alloc.sp c.caller-8+BitVec.ofNat 64 (8+i)=Alloc.sp c.caller+BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add]; bv_omega
  exact addr ▸ h.room.readAt (8+i) n (by omega) nz

theorem positionWalk {c pos v m memoryAt outputAt H timer user}
    (state : State c pos v m memoryAt outputAt) (mem : Storage c m H timer user) (position : (word v 5).setWidth 32 = BitVec.ofNat 32 pos)
    (bound : pos < 512) (apart : Basic.Space.FilesApart m) :
    ∃ w, Walk (Assistant.choose v m mainCaller) ((ForwardSite.block .subsequent w m).withStack mainCaller) ∧
      Selected c .subsequent pos false w m := by
  let n := (Assistant.length v).toNat
  let i := (Assistant.index v).toNat
  have array : Assistant.array v m=c.tokens := by unfold Assistant.array; rw [state.stack]; exact mem.array
  have tokens : Assistant.Tokens m (Assistant.array v m) n := by
    dsimp only [n]; rw [array,state.count]; exact mem.tokensValid
  have small : i < 2^31 := Nat.lt_of_le_of_lt state.indexBound tokens.length
  have inVocab : (ForwardSite.token .subsequent v).toNat < 32000 := by
    change ((word v 15).setWidth 32).toNat < 32000
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := state.nextToken; omega)]
    exact state.nextToken
  obtain ⟨w, path, keep, bp, count, index, _, chosen⟩ := chooseWalk v m apart
    (i:=i) (n:=n) (by simp [i]) (by simp [n]) small (state.stack ▸ slot mem 8 8 (by decide) (by decide))
    tokens (fun _ => inVocab)
  have len : Assistant.length w = Assistant.length v := congrArg (fun r : Value => (r.get 64).setWidth 32) count
  have inc : (if i<n then i+1 else i) ≤ n := by have : i≤n := state.indexBound; split <;> omega
  refine ⟨w,path,?_,chosen,(congrArg (Value.get 64) keep.stack).trans state.stack,
    (congrArg (Value.get 64) keep.sampler).trans state.sampler,keep.controls.trans state.controls,
    keep.df ▸ state.df,len.trans state.count,?_,fun h => nomatch h⟩
  · change ((w[5].get 64).setWidth 32).toNat = pos
    rw [bp, show (v[5].get 64).setWidth 32=BitVec.ofNat 32 pos from position, BitVec.toNat_ofNat]
    omega
  · rw [index,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (if i<n then i+1 else i)<2^32)]
    exact inc


end ProvableZdr.Llama2c.Parts.Heap.BodyUser
