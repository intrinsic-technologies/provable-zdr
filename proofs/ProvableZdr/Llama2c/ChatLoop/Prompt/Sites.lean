import ProvableZdr.Llama2c.ChatLoop.Prompt.Template
import ProvableZdr.Llama2c.ChatLoop.Lookup
import ProvableZdr.Llama2c.Img.Evals128
import ProvableZdr.Llama2c.Img.Evals131
import ProvableZdr.Llama2c.Img.Evals139

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def Site.entry : Site → Nat | .first => 8 | .repeatUser => 30 | .system => 101
def Site.back : Site → Nat | .first => 9 | .repeatUser => 31 | .system => 102
noncomputable def Site.pc (s : Site) := Img.place_chat.pc code (match s with | .first => 47 | .repeatUser => 127 | .system => 366)
noncomputable def Site.body : Site → Body KernelData
  | .first => b8 Img.place_chat | .repeatUser => b30 Img.place_chat | .system => b101 Img.place_chat
noncomputable def entry (s : Site) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"chat",s.entry,0,⟨v,s.body,m⟩,[]⟩

structure Entry (s : Site) (v : Regs) (m : KernelData) : Prop where
  room : Room m (word v 4)
  aligned : (word v 4).toNat.mod 16=0
  literals : Literals m
  separate : Apart m (literal 1) 16 (base (word v 4)) 3648
  user : memLoad m (word v 4+16) 64=word v 4+656
  repeatDst : s=.repeatUser → memLoad m (word v 4+48) 64=word v 4+1168
  repeatFmt : s=.repeatUser → memLoad m (word v 4+56) 64=word v 4+96
  system : s=.system → word v 3=word v 4+144

/-- The repeated user path loads the rendered buffer pointer into RBX before
    calling sprintf. All other callee-saved words come from the chat state. -/
def callerSaved (s : Site) (v : Regs) : Regs :=
  if s=.repeatUser then v.set 3 ⟨64,word v 4+1168⟩ else v

structure Passed (s : Site) (v a : Regs) : Prop where
  rsp : word a 4=word v 4-8
  dst : word a 7=word v 4+1168
  fmt : word a 6=word v 4+96
  first : word a 2=atOff (word v 4) (firstOff s)
  second : s=.system → word a 1=word v 4+656
  zeros : (word a 0).setWidth 8=0
  df : a[22]=v[22]
  saved : CalleeSavedKept (callerSaved s v) a

private theorem computed (sp : BitVec 64) {m} (r : Room m sp) {i n} (bounds : i+n≤2320) (nz : 0<n) :
    Readable m (atOff sp i) n ∧ Writable Img.code m (atOff sp i) n := by
  unfold atOff; rw [← offset sp i]
  exact ⟨r.readAt (1328+i) n (by omega) nz,r.writeAt (1328+i) n (by omega) nz⟩

private theorem vectorAligned {sp m} (r : Room m sp) (aligned : sp.toNat.mod 16=0) (i : Nat)
    (off : i<2320) (multiple : i.mod 16=0) : (atOff sp i).toNat.mod 16=0 := by
  have a := toNat_add_ofNat r.read.1 (by omega : 1328+i<3648)
  have b := toNat_add_ofNat r.read.1 (by decide : 1328<3648)
  rw [offset sp i] at a
  change (base sp+BitVec.ofNat 64 (1328+0)).toNat=_ at b
  rw [offset sp 0,BitVec.add_zero] at b
  change (sp+BitVec.ofNat 64 i).toNat.mod 16=0
  rw [show (sp+BitVec.ofNat 64 i).toNat=sp.toNat+i by omega]
  exact (Nat.add_mod ..).trans (by change (sp.toNat.mod 16+i.mod 16).mod 16=0; rw [aligned,multiple])

private theorem rip :
    Img.place_chat.pc code 38+8+(Img.place_chat.rel32 code 3).signExtend 64=literal 2 ∧
    Img.place_chat.pc code 120+8+(Img.place_chat.rel32 code 13).signExtend 64=literal 2 ∧
    Img.place_chat.pc code 351+8+(Img.place_chat.rel32 code 37).signExtend 64=literal 0 ∧
    Img.place_chat.pc code 358+8+(Img.place_chat.rel32 code 38).signExtend 64=literal 1 := by decide +kernel

local macro "prompt_guard " pr:term : tactic => `(tactic|
  rw [ite_eq_left $pr])

private noncomputable def registers (s : Site) (v : Regs) (m : KernelData) : Regs :=
  let sp := word v 4
  let dst := memLoad m (sp+48) 64
  let user := memLoad m (sp+16) 64
  let piece := match s with
    | .first => memLoad (memStore m (sp+112) (93 : BitVec 16)) (sp+16) 64
    | .repeatUser => user | .system => word v 3
  #v[⟨64,0⟩,(if s=.system then ⟨64,user⟩ else v[1]),⟨64,piece⟩,(if s=.repeatUser then ⟨64,dst⟩ else v[3]),
    ⟨64,sp-8⟩,v[5],⟨64,if s=.repeatUser then memLoad m (sp+56) 64 else sp+96⟩,
    ⟨64,if s=.repeatUser then dst else sp+1168⟩,v[8],v[9],v[10],v[11],v[12],v[13],v[14],v[15],v[16],v[17],v[18],
    v[19],v[20],v[21],v[22],⟨128,if s=.system then chunk 1 else chunk 2⟩,v[24],v[25],v[26],v[27],v[28],v[29],
    v[30],v[31],v[32],v[33],v[34],v[35],v[36],v[37],v[38],v[39],v[40],v[41],v[42],v[43],v[44],v[45],v[46],
    v[47],v[48],v[49],v[50],v[51],v[52],v[53],v[54]]

private theorem sameCall {a b : Regs} {m n : KernelData} {f g : List (Frame KernelData)}
    (args : a=b) (memory : m=n) (stack : f=g) :
    Thread.Outcome.ofOption (Thread.enterFn Img.image "sprintf" a m f)=
      .ofOption (Thread.enterFn Img.image "sprintf" b n g) := by subst b; subst n; subst g; rfl

private theorem repeatSaved {v m} (h : Entry .repeatUser v m) :
    CalleeSavedKept (callerSaved .repeatUser v) (registers .repeatUser v m) := by
  have dst := h.repeatDst rfl
  simp [CalleeSavedKept,callerSaved,word,savedControls,registers] at dst ⊢
  exact dst

/-- Hardware setup of the three calls, through every load, aligned store and
    push. The returned registers are the actual sprintf activation registers. -/
theorem setup {s v m} (h : Entry s v m) :
    ∃ a, (entry s v m).blockStep Img.image=.ofOption (Thread.enterFn Img.image "sprintf" a
      (memStore (filled s (word v 4) m) (word v 4-8) s.pc) [.call "chat" s.back (some ⟨64,s.pc⟩)]) ∧ Passed s v a := by
  let sp := word v 4
  have read {n i len} (space : Memory.space n=Memory.space m) (fits : i+len≤2320) (nz : 0<len) :
      Readable n (atOff sp i) len := (computed sp (h.room.ofSpace space) fits nz).1
  have write {n i len} (space : Memory.space n=Memory.space m) (fits : i+len≤2320) (nz : 0<len) :
      Writable Img.code n (atOff sp i) len := (computed sp (h.room.ofSpace space) fits nz).2
  have push {n} (space : Memory.space n=Memory.space m) : Writable Img.code n (sp-8) 8 := by
    have w := (h.room.ofSpace space).writeAt 1320 8 (by decide) (by decide)
    have eq : base sp+BitVec.ofNat 64 1320=sp-8 := by unfold base; bv_omega
    exact eq ▸ w
  have ptr := (computed sp h.room (i:=16) (n:=8) (by decide) (by decide)).1
  have a96 := vectorAligned h.room h.aligned 96 (by decide) (by decide)
  have a112 := vectorAligned h.room h.aligned 112 (by decide) (by decide)
  have litAligned : ∀ i, (literal i).toNat.mod 16=0 := by decide +kernel
  have ro (i : Fin 3) {n} (space : Memory.space n=Memory.space m) :
      Readable n (literal i) 16 ∧ HMod.hMod (literal i).toNat 16=0 :=
    ⟨⟨(h.literals.read i).1,Accessible.of_space' space (h.literals.read i).2⟩,litAligned i⟩
  have userAfter : memLoad (memStore m (atOff sp 112) (93 : BitVec 16)) (atOff sp 16) 64=sp+656 := by
    apply Eq.trans _ h.user
    apply memLoad_memStore_apart_kernel m _ ptr.1
    have dj := h.room.apartAt (1328+16) 8 (1328+112) 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [offset,offset] at dj; exact dj
  have core := (KeptBytes.store m (atOff sp 56) (sp+96)).trans (KeptBytes.store _ (atOff sp 96) (chunk 0))
  have later : memLoad (memStore (memStore m (atOff sp 56) (sp+96)) (atOff sp 96) (chunk 0)) (literal 1) 128=chunk 1 := by
    apply Eq.trans (core.load (h.literals.read 1).1 _) (h.literals.value 1)
    intro r member
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · have dj := h.room.apartOut h.separate (1328+56) 8 (by decide) (by decide)
      rw [offset] at dj; exact dj
    · have dj := h.room.apartOut h.separate (1328+96) 16 (by decide) (by decide)
      rw [offset] at dj; exact dj
  have read16 {n} (space : Memory.space n=Memory.space m) : Readable n (sp+16) 8 := read (i:=16) space (by decide) (by decide)
  have read48 : Readable m (sp+48) 8 := read (i:=48) rfl (by decide) (by decide)
  have read56 : Readable m (sp+56) 8 := read (i:=56) rfl (by decide) (by decide)
  have w48 {n} (space : Memory.space n=Memory.space m) : Writable Img.code n (sp+48) 8 := write (i:=48) space (by decide) (by decide)
  have w56 {n} (space : Memory.space n=Memory.space m) : Writable Img.code n (sp+56) 8 := write (i:=56) space (by decide) (by decide)
  have w127 {n} (space : Memory.space n=Memory.space m) : Writable Img.code n (sp+127) 8 := write (i:=127) space (by decide) (by decide)
  have w112 : Writable Img.code m (sp+112) 2 := write (i:=112) rfl (by decide) (by decide)
  have vector96 {n} (space : Memory.space n=Memory.space m) :
      Writable Img.code n (sp+96) 16 ∧ HMod.hMod (sp+96).toNat 16=0 := ⟨write (i:=96) space (by decide) (by decide),a96⟩
  have vector112 {n} (space : Memory.space n=Memory.space m) :
      Writable Img.code n (sp+112) 16 ∧ HMod.hMod (sp+112).toNat 16=0 := ⟨write (i:=112) space (by decide) (by decide),a112⟩
  dsimp only [sp,word] at w112 w48 w56 w127 read16 read48 read56 push vector96 vector112
  rw [← image_code] at w112 w48 w56 w127 push vector96 vector112
  refine ⟨registers s v m,?move,?passed⟩
  case passed =>
    cases s with
    | first => exact ⟨rfl,rfl,rfl,userAfter,(fun impossible => nomatch impossible),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | repeatUser => exact ⟨rfl,h.repeatDst rfl,h.repeatFmt rfl,h.user,(fun impossible => nomatch impossible),rfl,rfl,repeatSaved h⟩
    | system => exact ⟨rfl,rfl,rfl,h.system rfl,fun _ => h.user,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  cases s <;> simp only [entry,Site.entry,Site.body,Thread.blockStep_enter lookup]
  all_goals first | rw [b8_eval] | rw [b30_eval] | rw [b101_eval]
  all_goals dsimp only
  case' first =>
    rw [rip.1,h.literals.value]
    prompt_guard (ro 2 rfl)
    prompt_guard w112
    prompt_guard (read16 (by simp only [space_memStore]))
    prompt_guard (w48 (by simp only [space_memStore]))
    prompt_guard (w56 (by simp only [space_memStore]))
    prompt_guard (vector96 (by simp only [space_memStore]))
    prompt_guard (push (by simp only [space_memStore]))
  case' repeatUser =>
    rw [rip.2.1,h.literals.value]
    prompt_guard read48
    prompt_guard (read16 rfl)
    prompt_guard (ro 2 rfl)
    prompt_guard read56
    prompt_guard w112
    prompt_guard (vector96 (by simp only [space_memStore]))
    prompt_guard (push (by simp only [space_memStore]))
  case' system =>
    rw [rip.2.2.1,rip.2.2.2,h.literals.value]
    prompt_guard (ro 0 rfl)
    prompt_guard (read16 rfl)
    prompt_guard (w56 rfl)
    prompt_guard (vector96 (by simp only [space_memStore]))
    prompt_guard (ro 1 (by simp only [space_memStore]))
    prompt_guard (vector112 (by simp only [space_memStore]))
    prompt_guard (w127 (by simp only [space_memStore]))
    prompt_guard (w48 (by simp only [space_memStore]))
    prompt_guard (push (by simp only [space_memStore]))
    change memLoad (memStore (memStore m (v[4].get 64+56) (v[4].get 64+96))
      (v[4].get 64+96) (chunk 0)) (literal 1) 128=chunk 1 at later
    rw [later]
  all_goals simp only [Thread.transfer_call_fn]; apply sameCall <;> rfl

end ProvableZdr.Llama2c.ChatLoop.Prompt
