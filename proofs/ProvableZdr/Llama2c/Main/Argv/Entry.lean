import ProvableZdr.Llama2c.Main.Argv.State
import ProvableZdr.Llama2c.Main.ScopedSteps

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 18000

abbrev base (c : Call) := word c.args 6
abbrev sp (c : Call) := c.rsp-968

def saves (c : Call) :=
  memStore (memStore (memStore (memStore (memStore (memStore c.mem (c.rsp-8) (word c.args 15))
    (c.rsp-16) (word c.args 14)) (c.rsp-24) (word c.args 13)) (c.rsp-32) (word c.args 12))
    (c.rsp-40) (word c.args 5)) (c.rsp-48) (word c.args 3)

def withCheckpoint (c : Call) :=
  memStore (saves c) (sp c+40) (memLoad (saves c) (base c+8) 64)

def firstDefaults (c : Call) :=
  memStore (memStore (memStore (withCheckpoint c) (sp c) (0x3f666666 : BitVec 32)) (sp c+32) (0 : BitVec 64))
    (sp c+8) (0x4130ed : BitVec 64)

def initialStore (c : Call) :=
  memStore (memStore (memStore (firstDefaults c) (sp c+24) (0 : BitVec 64)) (sp c+4) (0x3f800000 : BitVec 32))
    (sp c+16) (0x4130f6 : BitVec 64)

/-- A single mapped stack region covers every prologue push, local store and
    the caller's return word. The argv pointer read is at the incoming memory. -/
structure Entry (c : Call) : Prop where
  argc : (word c.args 7).setWidth 32=12
  argv1 : Readable c.mem (base c+8) 8
  frame : Musl.Fmt.Region c.mem (sp c-8) 984

private theorem Entry.save {c : Call} (e : Entry c) (i : Nat) (hi : i≤48) :
    Writable Img.image.code c.mem (c.rsp-BitVec.ofNat 64 i) 8 := by
  have eq : c.rsp-BitVec.ofNat 64 i=(sp c-8)+BitVec.ofNat 64 (976-i) := by
    have hx : i+(976-i)=976 := by omega
    have bits := congrArg (BitVec.ofNat 64) hx
    rw [BitVec.ofNat_add] at bits
    unfold sp; bv_omega
  rw [eq]; exact e.frame.writeAt _ _ (by omega) (by decide)

private theorem Entry.localSlot {c : Call} (e : Entry c) (i n : Nat) (fit : i+n≤976) (pos : 0<n) :
    Writable Img.image.code c.mem (sp c + BitVec.ofNat 64 i) n := by
  have eq : sp c+BitVec.ofNat 64 i=(sp c-8)+BitVec.ofNat 64 (8+i) := by rw [BitVec.ofNat_add]; bv_omega
  rw [eq]; exact e.frame.writeAt _ _ (by omega) pos

private theorem prologue (c : Call) (e : Entry c) :
    ∃ u, ScopedLe Img.image ["main"] 9 (block 0 (b0 Img.place_main) c.args c.mem) (block 1 (b1 Img.place_main) u (saves c)) ∧
      word u 4=sp c ∧ word u 6=base c ∧ word u 7=word c.args 7 ∧ u[39]=c.args[39] ∧
      u[48]=c.args[48] ∧ u[50]=c.args[50] ∧ u[51]=c.args[51] ∧ word u 53=word c.args 53 := by
  obtain ⟨u,step,keep⟩ : ∃ u : Regs, (block 0 (b0 Img.place_main) c.args c.mem).blockStep Img.image=
      .next (block 1 (b1 Img.place_main) u (saves c)) ∧ word u 4=sp c ∧ word u 6=base c ∧ word u 7=word c.args 7 ∧
      u[39]=c.args[39] ∧ u[48]=c.args[48] ∧ u[50]=c.args[50] ∧ u[51]=c.args[51] ∧ word u 53=word c.args 53 := by
    have argc := e.argc; unfold word at argc
    unfold block
    rw [Thread.blockStep_enter lookup,b0_eval]; dsimp only
    simp only [writable_memStore_iff]
    erw [ite_eq_left (e.save 8 (by decide)),ite_eq_left (e.save 16 (by decide)),ite_eq_left (e.save 24 (by decide)),
      ite_eq_left (e.save 32 (by decide)),ite_eq_left (e.save 40 (by decide)),ite_eq_left (e.save 48 (by decide)),
      argc,ite_eq_right (by decide),Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨u,ScopedLe.block (names:=["main"]) lookup step (by decide : max 1 (counts 0).length≤9) (by change "main"∈["main"]; decide),keep⟩

private theorem checkpoint {c : Call} (e : Entry c) (v : Regs) (stack : word v 4=sp c)
    (argv : word v 6=base c) (argc : (word v 7).setWidth 32=12) :
    ∃ u, ScopedLe Img.image ["main"] 4 (block 1 (b1 Img.place_main) v (saves c)) (block 2 (b2 Img.place_main) u (withCheckpoint c)) ∧
      word u 4=sp c ∧ word u 6=base c ∧ word u 7=word v 7 ∧ u[39]=v[39] ∧
      u[48]=v[48] ∧ u[50]=v[50] ∧ u[51]=v[51] ∧ word u 53=word v 53 := by
  have rd : Readable (saves c) (base c+8) 8 := by simpa only [saves,readable_memStore_iff] using e.argv1
  have wr : Writable Img.image.code (saves c) (sp c+40) 8 := by
    simp only [saves,writable_memStore_iff]; exact e.localSlot 40 8 (by decide) (by decide)
  obtain ⟨u,step,keep⟩ : ∃ u : Regs, (block 1 (b1 Img.place_main) v (saves c)).blockStep Img.image=
      .next (block 2 (b2 Img.place_main) u (withCheckpoint c)) ∧ word u 4=sp c ∧ word u 6=base c ∧ word u 7=word v 7 ∧
      u[39]=v[39] ∧ u[48]=v[48] ∧ u[50]=v[50] ∧ u[51]=v[51] ∧ word u 53=word v 53 := by
    change v[4].get 64=sp c at stack; change v[6].get 64=base c at argv; unfold word at argc
    unfold block
    rw [Thread.blockStep_enter lookup,b1_eval]; dsimp only
    rw [argv,stack,ite_eq_left rd,ite_eq_left wr,argc,ite_eq_right (by decide),Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,stack,argv,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨u,ScopedLe.block (names:=["main"]) lookup step (by decide : max 1 (counts 1).length≤4) (by change "main"∈["main"]; decide),keep⟩

/-- Execute the entry frame, argv[1] load and default option stores. The
    first parser iteration starts sixteen bytes before argv[2]. -/
theorem fromEntryScoped (c : Call) (e : Entry c) :
    ∃ w, ScopedLe Img.image ["main"] 40 (block 0 (b0 Img.place_main) c.args c.mem) (block 4 (b4 Img.place_main) w (initialStore c)) ∧
      Cursor (base c) (sp c) 0 w ∧ w[39]=c.args[39] ∧ w[48]=c.args[48] ∧ w[50]=c.args[50] ∧ w[51]=c.args[51] ∧ word w 53=word c.args 53 := by
  obtain ⟨u,front,stack,argv,ac,mx,sw,tw,cw,fs⟩ := prologue c e
  obtain ⟨v,second,s,base',ac',mx',sw',tw',cw',fs'⟩ := checkpoint e u stack argv (ac ▸ e.argc)
  have argc : (v[7].get 64).setWidth 32=12 := (congrArg (BitVec.setWidth 32) (ac'.trans ac)).trans e.argc
  have sub : ((v[7].get 64-3).setWidth 32).setWidth 64=9 := by
    generalize v[7].get 64=x at argc ⊢; bv_omega
  have wr (i n : Nat) (fit : i+n≤976) (pos : 0<n) : Writable Img.image.code (withCheckpoint c) (sp c+BitVec.ofNat 64 i) n := by
    simpa only [withCheckpoint,saves,writable_memStore_iff] using e.localSlot i n fit pos
  obtain ⟨a,three,stack3,base3,ax,bx,r12,r13,r15,m3,s3,t3,c3,f3⟩ : ∃ a : Regs,
      (block 2 (b2 Img.place_main) v (withCheckpoint c)).blockStep Img.image=.next (block 3 (b3 Img.place_main) a (firstDefaults c)) ∧
      word a 4=sp c ∧ word a 6=base c ∧ word a 0=9 ∧ word a 3=5 ∧ word a 12=256 ∧ word a 13=0 ∧ word a 15=base c ∧
      a[39]=v[39] ∧ a[48]=v[48] ∧ a[50]=v[50] ∧ a[51]=v[51] ∧ word a 53=word v 53 := by
    change v[4].get 64=sp c at s
    change v[6].get 64=base c at base'
    unfold block
    rw [Thread.blockStep_enter lookup,b2_eval]; dsimp only
    simp only [writable_memStore_iff]
    rw [s,base',sub,argc]
    erw [ite_eq_left (show Writable Img.image.code (withCheckpoint c) (sp c) 4 by simpa using wr 0 4 (by decide) (by decide)),
      ite_eq_left (wr 32 8 (by decide) (by decide)),ite_eq_left (wr 8 8 (by decide) (by decide)),Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,s,base',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ww (i n : Nat) (fit : i+n≤976) (pos : 0<n) : Writable Img.image.code (firstDefaults c) (sp c+BitVec.ofNat 64 i) n := by
    simpa only [firstDefaults,writable_memStore_iff] using wr i n fit pos
  obtain ⟨w,four,cursor,stored⟩ : ∃ w : Regs, (block 3 (b3 Img.place_main) a (firstDefaults c)).blockStep Img.image=
      .next (block 4 (b4 Img.place_main) w (initialStore c)) ∧ Cursor (base c) (sp c) 0 w ∧
      w[39]=a[39] ∧ w[48]=a[48] ∧ w[50]=a[50] ∧ w[51]=a[51] ∧ word w 53=word a 53 := by
    unfold word at stack3 base3 ax bx
    unfold block
    rw [Thread.blockStep_enter lookup,b3_eval]; dsimp only
    simp only [writable_memStore_iff]
    rw [stack3,base3,ax,bx]
    erw [ite_eq_left (ww 24 8 (by decide) (by decide)),ite_eq_left (ww 4 4 (by decide) (by decide)),
      ite_eq_left (ww 16 8 (by decide) (by decide)),Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨_,rfl,⟨stack3,?_,?_,?_,r13,r12⟩,rfl,rfl,rfl,rfl,rfl⟩
    · change 80+base c=base c+80; exact BitVec.add_comm ..
    · change base c+64+16=base c+80; bv_omega
    · change word a 15=base c+0; rw [r15]; bv_omega
  obtain ⟨mx4,sw4,tw4,cw4,f4⟩ := stored
  have run := ((front.trans second).trans (ScopedLe.block (names:=["main"]) lookup three (by decide : max 1 (counts 2).length≤14) (by change "main"∈["main"]; decide))).trans
    (ScopedLe.block (names:=["main"]) lookup four (by decide : max 1 (counts 3).length≤13) (by change "main"∈["main"]; decide))
  exact ⟨w,run,cursor,mx4.trans (m3.trans (mx'.trans mx)),sw4.trans (s3.trans (sw'.trans sw)),
    tw4.trans (t3.trans (tw'.trans tw)),cw4.trans (c3.trans (cw'.trans cw)),f4.trans (f3.trans (fs'.trans fs))⟩

theorem fromEntry (c : Call) (e : Entry c) :
    ∃ w, StepsLe Img.image 40 (block 0 (b0 Img.place_main) c.args c.mem) (block 4 (b4 Img.place_main) w (initialStore c)) ∧
      Cursor (base c) (sp c) 0 w ∧ w[39]=c.args[39] ∧ w[48]=c.args[48] ∧ w[50]=c.args[50] ∧ w[51]=c.args[51] ∧ word w 53=word c.args 53 := by
  obtain ⟨w,run,facts⟩ := fromEntryScoped c e
  exact ⟨w,run.steps,facts⟩

end ProvableZdr.Llama2c.Main.Argv
