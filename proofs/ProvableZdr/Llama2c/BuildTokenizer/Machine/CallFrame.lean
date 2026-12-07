import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeadLanding
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Saved
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Carry
import ProvableZdr.Llama2c.Calls.HeapWrites
import ProvableZdr.Llama2c.Calls.ErrorRoom

/-! The builder's frame at a call entry. The CALL stores its return word at
RSP−8, 80 bytes below the row's entry RSP, inside the stack window and below
every frame word, the transformer bank and the static data. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img Llama2c.Calls

/-- The return word's slot as a window piece. -/
private theorem slotIn (S : BitVec 64) : InWindow (S+8+968) 32712 56 (S-80,8) :=
  ⟨1056,by decide,by change 8 ≤ 1056+56; decide,by bv_omega⟩

/-- A load below the stack window is unchanged by the return-word store. -/
private theorem staticKept {m m' : KernelData} {S a : BitVec 64} {b : BitVec 64} {n : Nat}
    (w : Window m (S+8+968) 32712 56) (floor : 0x419000 ≤ (S+8+968).toNat-32712)
    (slot : a = S-80) (fr : KeptBytes m m' [(a,8)]) (hb : b.toNat+n/8 ≤ 0x419000) :
    memLoad m' b n = memLoad m b n := by
  have limit : (0x419000 : Nat) ≤ Memory.userLimit := by decide
  have hb' : b.toNat+n/8 ≤ Memory.userLimit := by omega
  apply fr.load hb'
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  rw [slot,show S-80 = (S+8+968)-BitVec.ofNat 64 1056 by bv_omega]
  have low := w.low
  exact (w.apartOut (k:=1056) (n:=8) (by decide) (by decide) hb' (.inr (by omega))).symm

/-- A frame word at most 48 bytes below the entry RSP, or the return word at
    the entry RSP, is unchanged by the return-word store. -/
private theorem frameWordKept {s s' : KernelState} {S a : BitVec 64} {d v : Nat}
    (w : Window s.external (S+8+968) 32712 56) (slot : a = S-80)
    (fr : KeptBytes s.external s'.external [(a,8)])
    (small : d ≤ 48) (fits : v < 2^64) (sp : (S+8+968).toNat+56 ≤ AddressSpace.userAddressLimit)
    (word : Composition.Word s (S-BitVec.ofNat 64 d) 8 v) : Composition.Word s' (S-BitVec.ofNat 64 d) 8 v := by
  have addr : S-BitVec.ofNat 64 d = (S+8+968)-BitVec.ofNat 64 (976+d) := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [addr] at word ⊢
  have read := w.readAt (k:=976+d) (n:=8) (by omega) (by omega)
  have pos := w.at_ (k:=976+d) (by omega)
  apply keepPhysicalWord fits read (fr.readable read) (by rw [pos]; omega) _ word
  apply fr.load read.1
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  rw [slot,show S-80 = (S+8+968)-BitVec.ofNat 64 1056 by bv_omega]
  exact w.apartAt (by omega) (by decide) (by omega) (by change 8 ≤ 1056+56; decide) (.inr (by omega))

/-- A main-bank load at `base + off`. -/
private theorem bankLoad {m m' : KernelData} {s₀ : KernelState} (bank : BytesKept m m' (frameKeep s₀))
    {off bits : Nat} (fits : off+bits/8 ≤ 368) :
    memLoad m' (reg s₀ .rsp+8+BitVec.ofNat 64 off) bits = memLoad m (reg s₀ .rsp+8+BitVec.ofNat 64 off) bits :=
  Musl.Stdio.FileHeap.fieldKept (p:=reg s₀ .rsp+8) (n:=368) bank (by simp [frameKeep]) fits

/-- The transformer's objects lie in main's bank; a store keeps their mapping and descriptor. -/
theorem TransformerMem.stored {l H m m' W} {s₀ : KernelState} (old : TransformerMem l H m (reg s₀ .rsp+8))
    (bank : BytesKept m m' (frameKeep s₀)) (fr : KeptBytes m m' W) : TransformerMem l H m' (reg s₀ .rsp+8) := by
  have field (j : Nat) (hj : j < 26) := transformerFieldKept bank hj
  have fd : memLoad m' (reg s₀ .rsp+8+80+264) 32 = memLoad m (reg s₀ .rsp+8+80+264) 32 := by
    rw [show reg s₀ .rsp+8+80+264 = reg s₀ .rsp+8+BitVec.ofNat 64 344 by bv_omega]; exact bankLoad bank (by decide)
  have len : memLoad m' (reg s₀ .rsp+8+80+280) 64 = memLoad m (reg s₀ .rsp+8+80+280) 64 := by
    rw [show reg s₀ .rsp+8+80+280 = reg s₀ .rsp+8+BitVec.ofNat 64 360 by bv_omega]; exact bankLoad bank (by decide)
  have model : ProvableZdr.Llama2c.Main.Cleanup.modelBase m' (reg s₀ .rsp+8) = ProvableZdr.Llama2c.Main.Cleanup.modelBase m (reg s₀ .rsp+8) := by
    unfold ProvableZdr.Llama2c.Main.Cleanup.modelBase
    rw [show reg s₀ .rsp+8+80+272 = reg s₀ .rsp+8+BitVec.ofNat 64 352 by bv_omega]; exact bankLoad bank (by decide)
  obtain ⟨b,eq⟩ := fr.eq
  refine ⟨fun i hi => by simp only; rw [field i hi]; exact old.owns i hi,
    fun i hi j hj => by simp only; rw [field i hi,field j (by omega)]; exact old.distinct i hi j hj,
    by rw [field 9 (by decide)]; exact old.classifier,by rw [fd]; exact old.fd,?_,by rw [len]; exact old.length,?_⟩
  · rw [eq]; exact old.descriptor
  · rw [model]
    obtain ⟨al,top,foreign,regions,read⟩ := old.mapping
    exact ⟨al,top,foreign,regions,fr.readable read⟩

/-- **The builder's frame at a call entry.** The CALL's return word at
    entry RSP−80 keeps every frame fact; the processor facts at the callee's
    entry are the caller's, with RSP 8 lower. The main bank is supplied by the
    caller, which knows its argv and literal ranges are off the stack. -/
theorem TokFrame.push {l entry H₀ ds J} {s s' : KernelState} {a : BitVec 64} {val : BitVec 64}
    (old : TokFrame l entry H₀ ds J s (depth := 72)) (stored : s'.external = memStore s.external a val)
    (slot : a = reg (atPrefix l entry) .rsp-80)
    (rsp : reg s' .rsp = reg s .rsp-8) (rbp : reg s' .rbp = reg s .rbp)
    (fs : Llama2c.word (argsOf (Machine.ThreadContext.capture s')) 53 = Llama2c.word (argsOf (Machine.ThreadContext.capture s)) 53)
    (df : (argsOf (Machine.ThreadContext.capture s'))[22].get 1 = (argsOf (Machine.ThreadContext.capture s))[22].get 1)
    (reentry : Reentry s') (init : J.ctx.initDone ≠ 0)
    (bank : BytesKept s.external s'.external (frameKeep (atPrefix l entry)))
    (top : (reg (atPrefix l entry) .rsp+8+968).toNat+56 ≤ AddressSpace.userAddressLimit) :
    TokFrame l entry H₀ ds J s' 80 := by
  let S := reg (atPrefix l entry) .rsp
  have fr : KeptBytes s.external s'.external [(a,8)] := stored ▸ KeptBytes.store s.external a val
  have w := old.heap.window
  have floor := old.layout.stackBase
  have static {b : BitVec 64} {n : Nat} (hb : b.toNat+n/8 ≤ 0x419000) : memLoad s'.external b n = memLoad s.external b n :=
    staticKept w floor slot fr hb
  have readS {b : BitVec 64} {n : Nat} (r : Readable s.external b n) : Readable s'.external b n := fr.readable r
  obtain ⟨backing,eq⟩ := fr.eq
  refine {
    rsp := by rw [rsp,old.rsp]; bv_omega
    rbp := rbp.trans old.rbp
    saved := fun save member => frameWordKept w slot fr (by revert member save; decide) (BitVec.isLt _) top (old.saved save member)
    ret := by
      have := frameWordKept (d:=0) (v:=0x401220) w slot fr (by decide) (by decide) top (by simpa using old.ret)
      simpa using this
    fs := fs.trans old.fs
    df := df.trans old.df
    heap := ?heap
    layout := old.layout
    kept := fun r hr i hi => (bank r hr i hi).trans (old.kept r hr i hi)
    built := old.built.stored bank fr
    fresh := old.fresh
    row := old.row
    walk := old.walk
    kernel := kernelOnMain old.kernel (by rw [eq]) fr.nextPage
    reentry := reentry
    shutdown := ⟨⟨readS old.shutdown.fini.1,(static (by decide)).trans old.shutdown.fini.2⟩,
      ⟨readS old.shutdown.weak.1,(static (by decide)).trans old.shutdown.weak.2⟩,
      ⟨readS old.shutdown.lock.1,(static (by decide)).trans old.shutdown.lock.2⟩,
      readS old.shutdown.tid,readS old.shutdown.flag⟩
    tid := (static (by decide)).trans old.tid
    auxv := fun z => absurd z init
    beforeChat := old.beforeChat.ofFields (static (by decide)) (static (by decide)) (static (by decide)) }
  case heap =>
    have safe := old.heap.windowSafe (slot ▸ slotIn S)
    exact old.heap.keptSafe init fr (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact safe)

/-- A store to an eight-byte slot keeps every byte of the ranges numerically apart from it. -/
theorem bytesKeptOfStore {m : KernelData} {a : BitVec 64} {val : BitVec 64} {A : List Range}
    (inj : AllInjective m) (ha : a.toNat+8 ≤ Memory.userLimit)
    (apart : ∀ r ∈ A, r.1.toNat+r.2 ≤ Memory.userLimit ∧ (r.1.toNat+r.2 ≤ a.toNat ∨ a.toNat+8 ≤ r.1.toNat)) :
    BytesKept m (memStore m a val) A := by
  intro r hr i hi
  obtain ⟨bound,dis⟩ := apart r hr
  have pos : (r.1+BitVec.ofNat 64 i).toNat = r.1.toNat+i := toNat_add_ofNat bound hi
  have fr := KeptBytes.store m a val
  apply fr.bytes _ (by rw [pos]; omega)
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact inj.apart (by rw [pos]; omega) ha (by unfold NumDisjoint; dsimp only; rw [pos]; omega)

/-- The CALL's store at the entry RSP−80 keeps main's bank, the argv mode
    string above the window, the two static literals and chat's sentinels. -/
theorem frameKeepPushed {l H} {s₀ : KernelState} {m : KernelData} {val : BitVec 64}
    (slot : TokenizerSlot l H s₀) (w : Window m (reg s₀ .rsp+8+968) 32712 56) :
    BytesKept m (memStore m (reg s₀ .rsp-80) val) (frameKeep s₀) := by
  have hU : Memory.userLimit = 2^47 := rfl
  have e0 : reg s₀ .rsp-80 = (reg s₀ .rsp+8+968)-BitVec.ofNat 64 1056 := by bv_omega
  have e1 : reg s₀ .rsp+8 = (reg s₀ .rsp+8+968)-BitVec.ofNat 64 968 := by bv_omega
  have e2 : reg s₀ .rsp+8+912 = (reg s₀ .rsp+8+968)-BitVec.ofNat 64 56 := by bv_omega
  have e3 : reg s₀ .rsp+8-1729 = (reg s₀ .rsp+8+968)-BitVec.ofNat 64 2697 := by bv_omega
  have e4 : reg s₀ .rsp+8-1217 = (reg s₀ .rsp+8+968)-BitVec.ofNat 64 2185 := by bv_omega
  have n0 := w.at_ (k:=1056) (by decide)
  have n1 := w.at_ (k:=968) (by decide)
  have n2 := w.at_ (k:=56) (by decide)
  have n3 := w.at_ (k:=2697) (by decide)
  have n4 := w.at_ (k:=2185) (by decide)
  rw [←e0] at n0; rw [←e1] at n1; rw [←e2] at n2; rw [←e3] at n3; rw [←e4] at n4
  have low := w.low
  have top : (reg s₀ .rsp+8+968).toNat+56 ≤ 2^47-4096 := slot.top
  have floor : 0x419000 ≤ (reg s₀ .rsp+8+968).toNat-32712 := slot.layout.stackBase
  have high : (reg s₀ .rsp+8+968).toNat ≤ (memLoad s₀.external (reg s₀ .rsp+8+8) 64).toNat := slot.argvHigh
  have read := slot.mode.argument.2.1.1
  rw [show ProvableZdr.Llama2c.Main.Mode.Test.chat.bytes.length+1 = 5 by decide +kernel,hU] at read
  generalize (reg s₀ .rsp+8+968).toNat = N at n0 n1 n2 n3 n4 low top floor high
  apply bytesKeptOfStore w.injective (by rw [n0,hU]; omega)
  intro r hr
  simp only [frameKeep,List.mem_cons,List.not_mem_nil,or_false] at hr
  rw [hU,n0]
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · dsimp only; rw [n1]; constructor <;> omega
  · dsimp only; rw [n2]; constructor <;> omega
  · dsimp only; constructor <;> omega
  · have lit : (ProvableZdr.Llama2c.Main.Mode.Test.generate.literal).toNat = 0x4130ed := rfl
    dsimp only; rw [lit]; constructor <;> omega
  · have lit : (ProvableZdr.Llama2c.Main.Mode.Test.chat.literal).toNat = 0x413104 := rfl
    dsimp only; rw [lit]; constructor <;> omega
  · dsimp only; rw [n3]; constructor <;> omega
  · dsimp only; rw [n4]; constructor <;> omega

end ProvableZdr.Llama2c.BuildTokenizer.Machine
