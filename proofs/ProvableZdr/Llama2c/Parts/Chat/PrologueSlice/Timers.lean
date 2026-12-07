import ProvableZdr.Llama2c.Parts.Chat.PrologueSlice.Token
import ProvableZdr.Llama2c.RunState.Machine.BeforeExpiry

namespace ProvableZdr.Llama2c.Parts.Chat.PrologueSlice
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

/-- Pull the observed expiries back through stores that preserve the open files and commute with expiry. -/
theorem liftTimers (f : KernelData → KernelData) (files : ∀ k, (f k).openFiles = k.openFiles)
    (commute : ∀ k file st dl tm, f (expiredKernel k file st dl tm) = expiredKernel (f k) file st dl tm)
    {a b} (times : TimersExpired a b) {k} (orig : f k = a) :
    ∃ k', TimersExpired k k' ∧ f k' = b := by
  induction times generalizing k with
  | refl => exact ⟨_,.refl _,orig⟩
  | expire tm found type_ armed _ ih =>
    subst_vars
    rw [files] at found
    obtain ⟨k',later,eq⟩ := ih (commute k _ _ _ tm)
    exact ⟨k',.expire tm found type_ armed later,eq⟩

theorem prologueTimers (c : Call) {m} (times : TimersExpired (Alloc.stored c) m) :
    ∃ k, TimersExpired c.mem k ∧ Alloc.stored {c with mem := k} = m := by
  apply liftTimers (fun k => Alloc.stored {c with mem := k}) _ _ times rfl
  · intro k
    obtain ⟨_,h⟩ := (Alloc.frame {c with mem := k}).eq
    rw [h]
  · intro k file st dl tm
    change Compute.Forward.Slot.record (Alloc.bottom c) (expiredKernel k file st dl tm) (Alloc.saves c ++ Alloc.fields c) =
      expiredKernel (Compute.Forward.Slot.record (Alloc.bottom c) k (Alloc.saves c ++ Alloc.fields c)) file st dl tm
    generalize Alloc.saves c ++ Alloc.fields c = items
    induction items generalizing k with
    | nil => rfl
    | cons first tail ih =>
      simp only [Compute.Forward.Slot.record,List.foldl_cons,Compute.Forward.Slot.save,memStore_expiredKernel] at ih ⊢
      exact ih _

theorem guideTimers (c : Call) (o : Public.Out) {m} (times : TimersExpired (Alloc.bufferSaved c o) m) :
    ∃ k, TimersExpired o.store k ∧ Alloc.bufferSaved c {o with store := k} = m := by
  apply liftTimers (fun k => Alloc.bufferSaved c {o with store := k}) _ _ times rfl
  · intro k
    unfold Alloc.bufferSaved
    rw [(KeptBytes.store k (Alloc.sp c+8) (word o.values 0)).eq.choose_spec]
  · exact fun k file st dl tm => memStore_expiredKernel k file st dl tm _ _

theorem physTimers {l s m} (phys : Llama2c.ChatLoop.ChatPhysInv l s) (times : TimersExpired s.external m) :
    Llama2c.ChatLoop.ChatPhysInv l {s with external := m} := by
  generalize eq : s.external = old at times
  induction times generalizing s with
  | refl => simpa [←eq] using phys
  | expire tm found target armed _ ih =>
    subst_vars
    apply ih (s := {s with external := expiredKernel s.external _ _ _ tm}) _ rfl
    exact ⟨safeAfterExpiry _ tm phys.safe found target,pipeFrameAfterExpiry _ tm phys.pipe found target,
      kernelFacts_afterExpiry phys.kernel phys.safe found target armed,phys.only⟩

theorem roomTimers {c : Call} {k} (times : TimersExpired c.mem k) (h : Alloc.Room c) :
    Alloc.Room {c with mem := k} := h.ofSpace (congrArg (·.getD {}) times.memory.1)

theorem postTimers {hc : HeapCall} {o : Public.Out} {J k} (hp : HeapPost hc o J)
    (live : BytesKept hc.call.mem o.store hc.H.allocs)
    (result : (word o.values 0 = 0 ∧ J.allocs = hc.H.allocs) ∨
      NewAlloc hc.E o.store hc.H J (word o.values 0) 4608) (times : TimersExpired o.store k) :
    HeapPost hc {o with store := k} J ∧ BytesKept hc.call.mem k hc.H.allocs ∧
    ((word o.values 0 = 0 ∧ J.allocs = hc.H.allocs) ∨ NewAlloc hc.E k hc.H J (word o.values 0) 4608) := by
  generalize eq : o.store = old at times
  induction times generalizing o with
  | refl => subst_vars; exact ⟨hp,live,result⟩
  | expire tm found type_ armed _ ih =>
    subst_vars
    apply ih (o := {o with store := expiredKernel o.store _ _ _ tm}) _ _ _ rfl
    · exact ⟨hp.returns,hp.inv.expired,AllInjective.expired hp.inj,hp.errno.expired,hp.keep,
        ⟨hp.frame.mappings,hp.frame.bytes,hp.frame.files,hp.frame.kernel.expiredKernel tm found type_ armed⟩,
        hp.sys.expiredKernel tm found type_ armed,hp.dataBase,fun r hr =>
          ⟨(hp.keepAfterAtLeastOne r hr).1,readable_expired (hp.keepAfterAtLeastOne r hr).2⟩,hp.df,hp.charge,hp.cold⟩
    · exact live
    · rcases result with failure | ⟨nz,allocs,read,write⟩
      · exact .inl failure
      · exact .inr ⟨nz,allocs,readable_expired read,writable_expired write⟩

end ProvableZdr.Llama2c.Parts.Chat.PrologueSlice
