import ProvableZdr.Llama2c.Main.Boot
import ProvableZdr.Llama2c.Img.Evals147

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
set_option maxRecDepth 12000

abbrev initPC : BitVec 64 := 0x405f17
abbrev initFrames (outer : List (Frame KernelData)) := Frame.call "__libc_start_main" 1 (some ⟨64,initPC⟩)::outer

abbrev slot (c : Call) (n : Nat) := c.rsp-BitVec.ofNat 64 (8*n)
noncomputable abbrev save12 (c : Call) := memStore c.mem (slot c 1) (word c.args 12)
noncomputable abbrev save5 (c : Call) := memStore (save12 c) (slot c 2) (word c.args 5)
noncomputable abbrev save3 (c : Call) := memStore (save5 c) (slot c 3) (word c.args 3)
noncomputable abbrev called (c : Call) := memStore (save3 c) (slot c 4) initPC
abbrev pushes (c : Call) : List Range := [(slot c 1,8),(slot c 2,8),(slot c 3,8)]
abbrev writes (c : Call) : List Range := pushes c++[(slot c 4,8)]

theorem savedFrame (c : Call) : KeptBytes c.mem (save3 c) (pushes c) :=
  ((KeptBytes.store c.mem _ _).trans (KeptBytes.store _ _ _)).trans (KeptBytes.store _ _ _)

theorem callFrame (c : Call) : KeptBytes c.mem (called c) (writes c) :=
  (savedFrame c).trans (KeptBytes.store _ _ _)

structure Room (c : Call) (raw : BitVec 64) : Prop where
  slotWrite : ∀ i, 1≤i → i≤4 → Writable Img.code c.mem (slot c i) 8
  below : ∀ r∈writes c, r.1.toNat+r.2≤raw.toNat
  above : ∀ r∈writes c, 0x415de8≤r.1.toNat
  aligned : (slot c 4).toNat%16=8

theorem room {raw} {c : Call} (sp : c.rsp=raw-8) (high : 0x415de8+65536≤raw.toNat)
    (aligned : raw.toNat%16=0) (whole : Musl.Fmt.Region c.mem (raw-65536) 65536) : Room c raw := by
  have index (i : Nat) (hi : i≤4) : (slot c i).toNat=raw.toNat-(8+8*i) := by
    unfold slot; rw [sp]
    have eq : raw-8-BitVec.ofNat 64 (8*i)=raw-BitVec.ofNat 64 (8+8*i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [eq,BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8+8*i)).toNat≤raw.toNat; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have inside (r : Range) (hr : r ∈ writes c) : ∃ i, 1≤i ∧ i≤4 ∧ r=(slot c i,8) := by
    simp only [writes,pushes,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    all_goals first | exact ⟨1,by decide,by decide,rfl⟩ | exact ⟨2,by decide,by decide,rfl⟩ |
      exact ⟨3,by decide,by decide,rfl⟩ | exact ⟨4,by decide,by decide,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i _ hi
    have eq : slot c i=raw-65536+BitVec.ofNat 64 (65536-(8+8*i)) := by
      have back := Musl.Fmt.Region.sub_as_offset (r:=raw) (j:=65536) (k:=8+8*i) (by omega) (by decide) (by omega)
      refine Eq.trans ?_ back
      unfold slot; rw [sp,BitVec.ofNat_add]; bv_omega
    rw [eq]
    exact whole.writeAt _ _ (by omega) (by decide)
  · intro r hr
    obtain ⟨i,_,hi,rfl⟩ := inside r hr; change (slot c i).toNat+8≤_; rw [index i hi]; omega
  · intro r hr
    obtain ⟨i,_,hi,rfl⟩ := inside r hr; change _≤(slot c i).toNat; rw [index i hi]; omega
  · rw [index 4 (by decide)]; omega

theorem libcFn : Img.image.func "__libc_start_main"=some (Img.Fn.__libc_start_main.ir Img.place___libc_start_main) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.__libc_start_main.fn,Img.place___libc_start_main⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="__libc_start_main")) rfl

theorem initFn : Img.image.func "__init_libc"=some (Img.Fn.__init_libc.ir Img.place___init_libc) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.__init_libc.fn,Img.place___init_libc⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="__init_libc")) rfl

noncomputable abbrev libcBlock (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__libc_start_main",0,0,⟨v,Img.Fn.__libc_start_main.b0 Img.place___libc_start_main,m⟩,st⟩

structure InitArgs (c : Call) (raw name : BitVec 64) (v : Regs) : Prop where
  envp : word v 7=raw+112
  nameArg : word v 6=name
  rsp : word v 4=slot c 4
  argv : word v 3=raw+8
  argc : word v 5=12
  main : word v 12=Img.link "main"
  wide : ∀ i : Fin Reg.count, i∈[3,5,12] → v[i]=⟨64,v[i].get 64⟩
  highRegs : RegistersPreserved [13,14,15] c.args v
  fp : FPKept c.args v
  df : v[22]=c.args[22]

/-- The first block pushes the wrapper's three saved registers and calls
    __init_libc with envp and argv[0], keeping the return to stage two live. -/
theorem enterInit (c : Call) (raw : BitVec 64) (ptr : Fin 12 → BitVec 64)
    (h : Boot.Arguments raw c.args) (win : Room c raw) (argv : Argv.LaunchArgs c.mem raw ptr)
    (inj : AllInjective c.mem) (outer : List (Frame KernelData)) :
    ∃ w, (libcBlock c.args c.mem outer).blockStep Img.image=
      .ofOption (Thread.enterFn Img.image "__init_libc" w (called c) (initFrames outer)) ∧ InitArgs c raw (ptr 0) w := by
  have w1 := win.slotWrite 1 (by decide) (by decide)
  have w2 := (KeptBytes.store c.mem (slot c 1) (word c.args 12)).writable (win.slotWrite 2 (by decide) (by decide))
  have w3 := ((KeptBytes.store c.mem (slot c 1) (word c.args 12)).trans
    (KeptBytes.store _ (slot c 2) (word c.args 5))).writable (win.slotWrite 3 (by decide) (by decide))
  have w4 := (savedFrame c).writable (win.slotWrite 4 (by decide) (by decide))
  have survived := argv.afterWrites inj (savedFrame c) (fun r hr => win.below r (List.mem_append_left _ hr))
  obtain ⟨rd,old⟩ := survived.slot 0
  change Readable (save3 c) (raw+8+BitVec.ofNat 64 0) 8 at rd
  change memLoad (save3 c) (raw+8+BitVec.ofNat 64 0) 64=ptr 0 at old
  rw [BitVec.add_zero] at rd old
  have pc : Img.place___libc_start_main.pc Img.Fn.__libc_start_main.code 10=initPC := by decide +kernel
  have a2 := h.argv; have a6 := h.argc; have a7 := h.main
  unfold word at a2 a6 a7
  let sp := c.args[4].get 64
  let a := memStore c.mem (sp-8) (c.args[12].get 64)
  let b := memStore a (sp-16) (c.args[5].get 64)
  let d := memStore b (sp-24) (c.args[3].get 64)
  change Writable Img.image.code c.mem (sp-8) 8 at w1
  change Writable Img.image.code a (sp-16) 8 at w2
  change Writable Img.image.code b (sp-24) 8 at w3
  change Writable Img.image.code d (sp-32) 8 at w4
  change Readable d (raw+8) 8 at rd
  unfold libcBlock
  rw [Thread.blockStep_enter libcFn,Img.Fn.__libc_start_main.b0_eval]
  dsimp only
  rw [ite_eq_left w1,ite_eq_left w2,ite_eq_left w3,a2,ite_eq_left rd,ite_eq_left w4,pc,Thread.transfer_call_fn]
  refine ⟨_,rfl,?_,?_,rfl,?_,?_,?_,?_,?_,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  · change raw+8+(_ : BitVec 64) <<< 3+8=_
    rw [a6]
    change raw+8+96+8=raw+112
    bv_omega
  · exact old
  · rfl
  · change ((c.args[6].get 64).setWidth 32).signExtend 64=12
    rw [a6]; decide
  · exact a7
  · intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with (e|e|e) <;> subst i <;> rfl
  · intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with (e|e|e) <;> subst i <;> rfl

end ProvableZdr.Llama2c.Main.Startup
