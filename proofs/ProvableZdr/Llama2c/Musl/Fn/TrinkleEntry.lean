import ProvableZdr.Llama2c.Musl.Fn.TrinkleWalk
import ProvableZdr.Llama2c.Musl.Fn.StackWords
import ProvableZdr.Llama2c.Img.Evals471
import ProvableZdr.Llama2c.Img.Evals472

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

structure TrinkleCall extends Call where
  base : BitVec 64
  root : Tree
  words : Nat → List UInt8
  maxLength : Nat
  lp : BitVec 64
  earlier : List Tree
  mask : Nat
  trust : Bool

def TrinkleCall.table (c : TrinkleCall) : Table :=
  ⟨c.base,c.rsp-1048,c.lp,c.root,c.words,c.maxLength⟩

abbrev Slot := Fin 171
def TrinkleCall.spills (c : TrinkleCall) : List (Slot × BitVec 64) :=
  [(1,word c.args 15),(2,word c.args 14),(3,word c.args 13),(4,word c.args 12),
   (5,word c.args 5),(6,word c.args 3)]

def TrinkleCall.locals (c : TrinkleCall) : List (Slot × BitVec 64) :=
  [(122,16),(125,cell c.base c.root.root),(127,c.lp),(129,0x40c08c),
   (128,0x401560),(130,0),(121,cell c.base c.root.root),(123,-16)]

def TrinkleCall.pushed (c : TrinkleCall) := save c.toCall c.spills c.mem
def TrinkleCall.entryMem (c : TrinkleCall) := save c.toCall (c.spills++c.locals) c.mem

/-- Caller inputs read after spills or local initialization must survive those writes. -/
structure Input (c : TrinkleCall) (p : BitVec 64) (n : Nat) (x : BitVec n) : Prop where
  read : Readable c.mem p (n/8)
  value : memLoad c.mem p n=x
  away : ∀ i : Slot, i≠0 → Apart c.mem p (n/8) (slot c.toCall i) 8

theorem Input.saved {c p n x} (h : Input c p n x) (xs : List (Slot × BitVec 64))
    (ok : ∀ pair ∈ xs, pair.1≠0) : memLoad (save c.toCall xs c.mem) p n=x := by
  apply Eq.trans _ h.value
  apply (save_kept c.toCall xs c.mem).load h.read.1
  intro r hr
  obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp hr
  exact h.away pair.1 (ok pair mem)

structure Args (c : TrinkleCall) : Prop where
  root : word c.args 7 = cell c.base c.root.root
  width : word c.args 6 = 16
  cmp : word c.args 2 = 0x40c08c
  ctx : word c.args 1 = 0x401560
  rank : (word c.args 9).setWidth 32 = BitVec.ofNat 32 c.root.rank
  forest : Forest 21 c.root c.earlier c.mask
  low : Input c (word c.args 8) 64 (BitVec.ofNat 64 c.mask)
  high : Input c (word c.args 8+8) 64 0
  trusty : Input c (c.rsp+8) 32 (if c.trust then 1 else 0)
  sizes : Input c (c.rsp+16) 64 c.lp

theorem TrinkleCall.positive (c : TrinkleCall) : ∀ pair ∈ c.spills++c.locals, pair.1≠0 := by
  intro p hp
  simp only [TrinkleCall.spills,TrinkleCall.locals,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with (rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> dsimp only <;> decide

theorem localSlot (c : TrinkleCall) (o : Nat) (i : Slot) (eq : o+8*i.val=1048) :
    c.table.sp + BitVec.ofNat 64 o = slot c.toCall i := by
  have e := congrArg (BitVec.ofNat 64) eq
  rw [BitVec.ofNat_add] at e
  change c.rsp-1048+_=c.rsp-_
  bv_omega

private structure Pushed (c : TrinkleCall) (v : Regs) : Prop where
  reg : AtTree c.table c.root c.mask 1 v
  lp : word v 0=c.lp
  ctx : word v 1=0x401560
  cmp : word v 2=0x40c08c
  width : word v 6=16
  argRoot : word v 7=cell c.base c.root.root
  p : word v 8=word c.args 8
  df : v[22]=c.args[22]
  ctrl : savedControls v=savedControls c.args

set_option maxRecDepth 8000 in
private theorem push (c : TrinkleCall) (room : Room 170 c.toCall) (args : Args c) :
    ∃ u, (block 0 Fn.trinkle.b0 c.args c.mem []).blockStep image = .next
      (block 1 Fn.trinkle.b1 u c.pushed []) ∧ Pushed c u := by
  have w (i : Slot) (nz : i≠0) := room.write i nz
  have ok := fun p h => c.positive p (List.mem_append_left c.locals h)
  have lo := args.low.saved c.spills ok
  have lp := args.sizes.saved c.spills ok
  rw [Thread.blockStep_enter lookup,Fn.trinkle.b0_eval]
  dsimp only
  simp only [image_code,writable_memStore_iff,readable_memStore_iff]
  erw [ite_eq_left (w 1 (by decide)),ite_eq_left (w 2 (by decide)),ite_eq_left (w 3 (by decide)),
    ite_eq_left (w 4 (by decide)),ite_eq_left (w 5 (by decide)),ite_eq_left (w 6 (by decide)),
    ite_eq_left args.low.read]
  erw [ite_eq_left args.sizes.read]
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.trinkle.ir,Table.reduceGet?,
    Option.map_some,Thread.Outcome.ofOption_some]
  refine ⟨_,rfl,⟨⟨rfl,args.root,?_,rfl,lo⟩,?_,args.ctx,args.cmp,args.width,args.root,rfl,rfl,rfl⟩⟩
  · change ((BitVec.setWidth 64 ((word c.args 9).setWidth 32)).setWidth 32)=_
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]; exact args.rank
  · exact lp

private theorem prefixLoad (c : TrinkleCall) {p n x} (h : Input c p n x) (k : Nat) :
    memLoad (save c.toCall (c.locals.take k) c.pushed) p n=x := by
  rw [TrinkleCall.pushed,←save_append]
  apply h.saved
  intro pair mem
  rcases List.mem_append.mp mem with a | b
  · exact c.positive _ (List.mem_append_left _ a)
  · exact c.positive _ (List.mem_append_right _ (List.mem_of_mem_take b))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
private theorem setup (c : TrinkleCall) (room : Room 170 c.toCall) (args : Args c) {v : Regs} (p : Pushed c v) :
    ∃ w, (block 1 Fn.trinkle.b1 v c.pushed []).blockStep image = .next
      (block 4 Fn.trinkle.b4 w c.entryMem []) ∧ AtHead c.table c.root c.mask 1 c.trust w ∧
      w[22]=c.args[22] ∧ savedControls w=savedControls c.args := by
  have frame := save_kept c.toCall c.spills c.mem
  have addr (o : Nat) (i : Slot) (eq : o+8*i.val=1048) :
      word v 4+BitVec.ofNat 64 o=slot c.toCall i := p.reg.sp ▸ localSlot c o i eq
  have wr (o : Nat) (i : Slot) (eq : o+8*i.val=1048) (nz : i≠0) :
      Writable code c.pushed (word v 4+BitVec.ofNat 64 o) 8 := addr o i eq ▸ frame.writable (room.write i nz)
  have trustAddr : word v 4+1056=c.rsp+8 := by rw [p.reg.sp]; change c.rsp-1048+1056=c.rsp+8; bv_omega
  have trustRd : Readable c.pushed (word v 4+1056) 4 := trustAddr ▸ frame.readable args.trusty.read
  have hiRd : Readable c.pushed (word v 8+8) 8 := p.p ▸ frame.readable args.high.read
  have trust := prefixLoad c args.trusty 2
  have hi := prefixLoad c args.high 3
  rw [Thread.blockStep_enter lookup,Fn.trinkle.b1_eval]
  dsimp only
  simp only [image_code,writable_memStore_iff,readable_memStore_iff]
  erw [ite_eq_left (wr 72 122 (by decide) (by decide)),ite_eq_left (wr 48 125 (by decide) (by decide)),
    ite_eq_left trustRd,ite_eq_left (wr 32 127 (by decide) (by decide)),ite_eq_left hiRd,
    ite_eq_left (wr 16 129 (by decide) (by decide)),ite_eq_left (wr 24 128 (by decide) (by decide)),
    ite_eq_left (wr 8 130 (by decide) (by decide)),ite_eq_left (wr 80 121 (by decide) (by decide)),
    ite_eq_left (wr 64 123 (by decide) (by decide))]
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.trinkle.ir,Table.reduceGet?,
    Option.map_some,Thread.Outcome.ofOption_some]
  have av (o i : Nat) (hs : i<171) (eq : o+8*i=1048) := addr o ⟨i,hs⟩ eq
  have width : v[6].get 64=16 := p.width
  have head : v[7].get 64=cell c.base c.root.root := p.argRoot
  have lp : v[0].get 64=c.lp := p.lp
  have cmp : v[2].get 64=0x40c08c := p.cmp
  have ctx : v[1].get 64=0x401560 := p.ctx
  have mp : v[8].get 64=word c.args 8 := p.p
  unfold word at av trustAddr
  erw [av 72 122 (by decide) (by decide),av 48 125 (by decide) (by decide),
    av 32 127 (by decide) (by decide),av 16 129 (by decide) (by decide),
    av 24 128 (by decide) (by decide),av 8 130 (by decide) (by decide),
    av 80 121 (by decide) (by decide),av 64 123 (by decide) (by decide),width,head,lp,cmp,ctx,mp,trustAddr]
  have midHigh : memLoad (memStore (memStore (memStore c.pushed (slot c.toCall (122 : Slot)) (16 : BitVec 64))
      (slot c.toCall (125 : Slot)) (cell c.base c.root.root)) (slot c.toCall (127 : Slot)) c.lp) (word c.args 8+8) 64=0 := hi
  have beforeHigh : memLoad (memStore (memStore (memStore c.pushed (slot c.toCall (⟨122,by decide⟩ : Slot)) (16 : BitVec 64))
      (slot c.toCall (⟨125,by decide⟩ : Slot)) (cell c.base c.root.root)) (slot c.toCall (⟨127,by decide⟩ : Slot)) c.lp)
      (word c.args 8+8) 64=0 := midHigh
  simp only [beforeHigh]
  refine ⟨?_,?next,?post⟩
  case next => unfold TrinkleCall.entryMem; rw [save_append]; rfl
  case post =>
    refine ⟨⟨⟨p.reg.sp,p.reg.head,p.reg.rank,p.reg.count,p.reg.low⟩,?_⟩,p.df,p.ctrl⟩
    change (BitVec.setWidth 32 (BitVec.setWidth 64 (memLoad _ _ 32)))=_
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]; exact trust

/-- The complete 24-instruction prologue reads the two-word mask and stacked
trust and Leonardo arguments, saves the ABI registers, and starts a one-record path. -/
theorem enter (c : TrinkleCall) (room : Room 170 c.toCall) (args : Args c) :
    ∃ start w, Thread.enterFn image "trinkle" c.args c.mem []=some start ∧
      StepsLe image 24 start (block 4 Fn.trinkle.b4 w c.entryMem []) ∧
      AtHead c.table c.root c.mask 1 c.trust w ∧ w[22]=c.args[22] ∧ savedControls w=savedControls c.args := by
  obtain ⟨v,first,p⟩ := push c room args
  obtain ⟨w,second,live,df,ctrl⟩ := setup c room args p
  refine ⟨block 0 Fn.trinkle.b0 c.args c.mem [],w,?_,?_,live,df,ctrl⟩
  · rw [Thread.enterFn_of_func lookup]; rfl
  · exact (StepsLe.blockAt lookup first (by decide : max 1 (Fn.trinkle.counts 0).length ≤ 12)).trans
      (StepsLe.blockAt lookup second (by decide : max 1 (Fn.trinkle.counts 1).length ≤ 12))

end ProvableZdr.Llama2c.Trinkle
