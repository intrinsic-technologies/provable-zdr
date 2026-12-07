import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

/-- The CALL return word and the inlined sampler object's four fields in main. -/
def MainStore (base : Ptr) (r : Range) : Prop :=
  r = (base-8,8) ∨ ∃ k : Nat, 48≤k ∧ k+r.2≤80 ∧ r.1=base+BitVec.ofNat 64 k

theorem MainStore.window {base r} (cell : MainStore base r) :
    Llama2c.Calls.InWindow (base+968) 32712 56 r := by
  rcases cell with rfl|⟨k,lo,hi,addr⟩
  · exact ⟨976,by decide,by change 8≤976+56; decide,by change base-8=(base+968)-976; bv_normalize⟩
  · refine ⟨968-k,by omega,by omega,?_⟩
    rw [addr,←BitVec.ofNat_sub_ofNat_of_le 968 k (by omega) (by omega)]
    bv_omega

theorem MainStore.bounds {l H s base r} (old : MainLocalsMem l H s base) (cell : MainStore base r) :
    base.toNat-8≤r.1.toNat ∧ r.1.toNat+r.2≤base.toNat+80 ∧
      (r.1.toNat+r.2≤base.toNat ∨ base.toNat+48≤r.1.toNat) := by
  have w := old.heap.window
  have pos := w.at_ (by decide : 968≤32712)
  change ((base+968)-968).toNat=(base+968).toNat-968 at pos
  simp only [BitVec.add_sub_cancel] at pos
  have low := w.low
  have top := w.high
  rcases cell with rfl|⟨k,lo,hi,addr⟩
  · have push : (base-8).toNat=base.toNat-8 := rsp_sub_toNat old.mode.low
    change _≤(base-8).toNat ∧ (base-8).toNat+8≤_ ∧ ((base-8).toNat+8≤_ ∨ _≤(base-8).toNat)
    omega
  · rw [addr,toNat_add_ofNat (a:=base) (n:=969) (by omega) (by omega)]
    omega

/-- The last prompt bytes, mode string, FILE state and original caller window
are determined by memory on either side of these stores. -/
theorem localsMemAfterStores {l H s base} {z : KernelState} {W}
    (old : MainLocalsMem l H s base) (fr : KeptBytes s.external z.external W)
    (writes : ∀ r∈W, MainStore base r)
    (fs : word (argsOf (Machine.ThreadContext.capture z)) 53=0x418078)
    (df : (argsOf (Machine.ThreadContext.capture z))[22].get 1=0) : MainLocalsMem l H z base := by
  have w := old.heap.window
  have pos := w.at_ (by decide : 968≤32712)
  change ((base+968)-968).toNat=(base+968).toNat-968 at pos
  simp only [BitVec.add_sub_cancel] at pos
  have low := w.low
  have high := w.high
  have bot := old.layout.stackBase
  have bound := fun r hr => (writes r hr).bounds old
  have small (r) (hr : r∈W) : r.1.toNat+r.2≤LinuxUserProofs.Memory.userLimit := by
    have := bound r hr; omega
  have slot (k n : Nat) (fits : k+n/8≤48) :
      memLoad z.external (base+BitVec.ofNat 64 k) n = memLoad s.external (base+BitVec.ofNat 64 k) n := by
    have addr := toNat_add_ofNat (a:=base) (n:=969) (by omega) (show k<969 by omega)
    apply fr.load_disj w.injective (by rw [addr]; omega)
    intro r hr
    have b := bound r hr
    exact ⟨small _ hr,by unfold NumDisjoint; dsimp only; rw [addr]; omega⟩
  have static (p : BitVec 64) (n : Nat) (fits : p.toNat+n/8≤0x419000) :
      memLoad z.external p n = memLoad s.external p n := by
    apply fr.load_disj w.injective (Nat.le_trans fits (by decide))
    intro r hr
    have b := bound r hr
    exact ⟨small _ hr,.inl (by change p.toNat+n/8≤r.1.toNat; omega)⟩
  have sent (k : Nat) (depth : k=1729 ∨ k=1217) :
      memLoad z.external (base-BitVec.ofNat 64 k) 8 = memLoad s.external (base-BitVec.ofNat 64 k) 8 := by
    have off : base-BitVec.ofNat 64 k=(base+968)-BitVec.ofNat 64 (968+k) := by
      rcases depth with rfl|rfl <;> bv_normalize
    have addr := w.at_ (show 968+k≤32712 by omega)
    rw [off]
    apply fr.load_disj w.injective (by rw [addr]; omega)
    intro r hr
    have b := bound r hr
    exact ⟨small _ hr,.inl (by change ((base+968)-BitVec.ofNat 64 (968+k)).toNat+1≤r.1.toNat; rw [addr]; omega)⟩
  have ptr : memLoad z.external (base+8) 64 = memLoad s.external (base+8) 64 := slot 8 64 (by decide)
  have fields := old.beforeChat.ofFields (static _ _ (by decide)) (static _ _ (by decide)) (static _ _ (by decide))
  have queue (port) : Llama2c.pipeBytes z port = Llama2c.pipeBytes s port := by
    obtain ⟨_,store⟩ := fr.eq
    unfold Llama2c.pipeBytes; rw [store]; rfl
  refine ⟨?_,ptr ▸ old.argvHigh,(slot 24 64 (by decide)).trans old.user,
    (slot 32 64 (by decide)).trans old.system,fs,df,old.abi,old.top,?_,old.layout,
    (static _ _ (by decide)).trans old.noFiles,⟨(sent 1729 (.inl rfl)).trans old.sentinels.1,
    (sent 1217 (.inr rfl)).trans old.sentinels.2⟩,fields,?_⟩
  · rw [ptr]
    have m := old.mode
    refine ⟨w.injective.of_space fr.space,m.low,fr.readable m.stack,fr.readable m.retRead,fr.writable m.retWrite,
      ptr,keptString m.argument w.injective fr ?_,fun t => keptString (m.literal t) w.injective fr ?_,
      m.argApart,m.litApart⟩
    · intro r hr
      have b := bound r hr
      have above := old.argvHigh
      exact ⟨small _ hr,.inr (by change r.1.toNat+r.2≤(memLoad s.external (base+8) 64).toNat; omega)⟩
    · intro r hr
      have b := bound r hr
      have text : t.literal.toNat+(t.bytes.length+1)≤0x419000 := by cases t <;> decide +kernel
      exact ⟨small _ hr,.inl (by change t.literal.toNat+(t.bytes.length+1)≤r.1.toNat; omega)⟩
  · simpa only [samplerKeep,ptr] using old.heap.kept fr (fun r hr => (writes r hr).window)
  · apply old.pristine.ofFields (queue _) (queue _) fields.empty
    intro f hf off ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ho
    rcases hf with rfl|rfl <;> rcases ho with rfl|rfl <;> exact static _ _ (by decide)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
