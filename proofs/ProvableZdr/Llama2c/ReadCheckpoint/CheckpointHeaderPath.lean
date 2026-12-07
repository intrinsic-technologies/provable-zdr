import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderTrace
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderFrame

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- At a header call the destination lies in the reader's low locals, or
    it is the 28-byte config at fread RSP+200. -/
def HeaderDestination (c : Call) : Prop :=
  (∃ k : Nat, k ≤ 36 ∧ Fread.dst c = c.rsp+BitVec.ofNat 64 k ∧ (Fread.size c).toNat ≤ 4) ∨
  (Fread.dst c = c.rsp+200 ∧ Fread.size c = 28)

theorem HeaderPush.dest {c above initial id pages body pos o rs d pc} (entry : TimerItem c above initial id pages body pos)
    (post : Fread.Timer.regularSpec.post c o rs) (push : HeaderPush o d pc) (config : word c.args 12 = c.rsp+200) :
    word d.args 12 = d.rsp+200 ∧ HeaderDestination d := by
  have rsp := (push.space entry post).2.1
  obtain ⟨w,i,bi,bj,dst,n,site,regs,keep,m,_⟩ := push
  have reg : word w 12 = word c.args 12 := (congrArg (Value.get 64) (keep.get 12 (by decide) (by decide))).trans
    (TimerItem.returnedABI post).1.2.2.2.2.1
  have cfg := reg.trans (config.trans (congrArg (fun x : Ptr => x+200) rsp.symm))
  refine ⟨(congrArg (Value.get 64) (m.2.2.2.2.2.get 12 (by decide) (by decide))).trans cfg,?_⟩
  have sp : d.rsp = word w 4-8 := m.2.2.2.2.1
  have actual : Fread.dst d = dst := m.1
  have size : Fread.size d = BitVec.ofNat 64 n := m.2.1
  cases site with
  | version => exact .inl ⟨32,by decide,by rw [actual,sp]; bv_omega,size ▸ (by decide)⟩
  | config => exact .inr ⟨actual.trans cfg,size⟩
  | classifier => exact .inl ⟨27,by decide,by rw [actual,sp]; bv_omega,size ▸ (by decide)⟩
  | group => exact .inl ⟨36,by decide,by rw [actual,sp]; bv_omega,size ▸ (by decide)⟩

theorem HeaderReads.dest {α : Type} {obs : KernelState → Decision → List α} {first acc above initial id pages body pos c log}
    (walk : HeaderReads obs first acc above initial id pages body pos c log)
    (magic : LocalWord 20 first) (cfg : word first.args 12 = first.rsp+200) :
    word c.args 12 = c.rsp+200 ∧ HeaderDestination c := by
  induction walk with
  | start => exact ⟨cfg,.inl ⟨28,by decide,magic.2,magic.1 ▸ (by decide)⟩⟩
  | read _ entry post _ _ push ih => exact push.dest entry post ih.1

/-- The pointer saved by main at mainBase+16 is the word at fread RSP+136.
    Check all four native write ranges against that word on this invocation. -/
theorem TimerItem.pathWord {c above initial id pages body pos o rs}
    (entry : TimerItem c above initial id pages body pos) (post : Fread.Timer.regularSpec.post c o rs)
    (destination : HeaderDestination c) (top : 228 ≤ above) :
    memLoad o.store (c.rsp+136) 64 = memLoad c.mem (c.rsp+136) 64 := by
  let w := entry.room.window
  have addr (i : Nat) (hi : i < above) : (c.rsp+BitVec.ofNat 64 i).toNat = c.rsp.toNat+i :=
    toNat_add_ofNat w.high hi
  have a136 : (c.rsp+136).toNat = c.rsp.toNat+136 := addr 136 (by omega)
  have rd : Readable c.mem (c.rsp+136) 8 := w.read.sub (by rw [w.base,a136]; omega) (by rw [w.base,a136]; have := w.low; omega)
  have inStack : Within (c.rsp+136,8) (windowRange c.rsp 2208 above) := by
    change (c.rsp-2208).toNat ≤ (c.rsp+136).toNat ∧ (c.rsp+136).toNat+8 ≤ (c.rsp-2208).toNat + (2208+above)
    have base : (c.rsp-2208).toNat = c.rsp.toNat-2208 := w.base
    rw [base,a136]; have := w.low; omega
  apply (entry.frameAtReturn post).load (Basic.Frame.Mapped.of_readable rd)
  intro range written
  simp only [Basic.Frame.freadWrites,List.mem_cons,List.not_mem_nil,or_false] at written
  rcases written with rfl|rfl|rfl|rfl
  · apply w.injective.apart rd.1 (w.readAt (k:=256) (n:=256) (by decide) (Nat.le_add_right ..)).1
    right; change (c.rsp-256).toNat+256 ≤ (c.rsp+136).toNat
    have low : (c.rsp-256).toNat = c.rsp.toNat-256 := w.at_ (k:=256) (by decide)
    rw [low,a136]; have := w.low; omega
  · exact w.injective.apart rd.1 entry.room.allocated.1 (NumDisjoint.within inStack
      ⟨Nat.le_refl _,Nat.le_refl _⟩ entry.room.offStack.symm)
  · apply w.injective.apart rd.1 entry.room.destWrite.1
    rcases destination with ⟨k,low,actual,width⟩ | ⟨actual,width⟩
    · right; change (Fread.dst c).toNat+(Fread.size c).toNat ≤ (c.rsp+136).toNat
      rw [actual,addr k (by omega),a136]; omega
    · left; change (c.rsp+136).toNat+8 ≤ (Fread.dst c).toNat
      have upper : (c.rsp+200).toNat = c.rsp.toNat+200 := addr 200 (by omega)
      rw [actual,a136,upper]; omega
  · apply w.injective.apart rd.1 entry.state.tls.errnoWrite.1
    rcases entry.state.tls.errnoOut.2 with lo|hi
    · right; change (Musl.errnoSlotOf c.args c.mem).toNat+4 ≤ (c.rsp+136).toNat
      rw [a136]; change (Musl.errnoSlotOf c.args c.mem).toNat+4 ≤ c.rsp.toNat-2208 at lo; omega
    · left; change (c.rsp+136).toNat+8 ≤ (Musl.errnoSlotOf c.args c.mem).toNat
      rw [a136]; change c.rsp.toNat+above ≤ (Musl.errnoSlotOf c.args c.mem).toNat at hi; omega

theorem HeaderReads.pathWord {α : Type} {obs : KernelState → Decision → List α} {first acc above initial id pages body pos c log}
    (walk : HeaderReads obs first acc above initial id pages body pos c log) (magic : LocalWord 20 first)
    (cfg : word first.args 12 = first.rsp+200) (top : 228 ≤ above) :
    memLoad c.mem (c.rsp+136) 64 = memLoad first.mem (first.rsp+136) 64 := by
  induction walk with
  | start => rfl
  | @read c prior pos o rs d nextPos pc past entry post one order push ih =>
    have rsp := (push.space entry post).2.1
    obtain ⟨w,_,_,_,_,_,_,regs,_,_,mem⟩ := push
    have slotEq := (entry.returnSlot post regs).1
    have view := (entry.returnedState post).view
    have slope : (c.rsp+136).toNat = c.rsp.toNat+136 := toNat_add_ofNat entry.room.window.high (i:=136) (by omega)
    have frame : KeptBytes o.store d.mem [(slot w,8)] := mem ▸ KeptBytes.store ..
    rw [rsp]
    apply Eq.trans _ ((entry.pathWord post (past.dest magic cfg).2 top).trans ih)
    apply frame.load_disj (entry.room.window.injective.of_space view) (by rw [slope]; have := entry.room.window.high; omega)
    intro r member; obtain rfl := List.mem_singleton.mp member
    refine ⟨(entry.returnSlot post regs).2.1,?_⟩
    right; change (slot w).toNat+8 ≤ (c.rsp+136).toNat
    rw [slotEq,slope]; omega

end ProvableZdr.Llama2c.ReadCheckpoint
