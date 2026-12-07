import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Forms
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode
import ProvableZdr.Mallocng.ScratchDepth.Interior.ExpiredResidual
import ProvableZdr.Llama2c.Game.SiteIntervals

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86 X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng.ScratchDepth.Interior

private noncomputable abbrev symbol : Entry KernelData := ⟨Img.Fn.free_tokenizer.fn,Img.place_free_tokenizer⟩

private theorem linked : Img.image.entry "free_tokenizer"=some symbol :=
  Image.ofList_entry (code:=Img.code) Img.namesNodup (e:=symbol)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="free_tokenizer")) rfl

theorem cursor {t base s} (at_ : ThreadAt Img.instrs base t s) (fn : t.fn="free_tokenizer") :
    BodyKeeps t.cursor.body ∧ ExpiryLocal Img.code t.cursor.body := by
  constructor
  · apply BodyKeeps.cursorOfBlocks at_
    intro e found
    rw [fn,linked] at found
    cases Option.some.inj found
    exact writes
  · obtain ⟨e,found,⟨_,b⟩,is,_,pos,bodyEq,_⟩ := at_
    rw [fn,linked] at found
    cases Option.some.inj found
    have local_ := localBlocks _ _ b
    have registered : Img.image.entry t.fn=some symbol := fn ▸ linked
    rw [←((Img.instrs.fn _ _ registered).block _ _ b).block] at local_
    have tail := residual_local local_ t.index
    rw [pos] at tail
    exact bodyEq.symm ▸ tail

private noncomputable def offsets := 0 :: ProvableZdr.Linux.Decode.tableVals symbol.fn.code.offsets

private theorem bounds : ∀ off∈offsets,
    let pc := symbol.place.base + BitVec.ofNat 64 off
    (0x404530≤pc.toNat ∧ pc.toNat<0x404600) ∧ Observe.requirement pc=.ordinary := by
  decide +kernel

/-- The released function has no locked or privileged form, allocator
entry, or exit PC anywhere inside its seven blocks. -/
theorem ordinaryCursor {l x u i} (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (fn : u.fn="free_tokenizer") :
    (0x404530≤x.machine.RIP.toNat ∧ x.machine.RIP.toNat<0x404600) ∧ Observed l x.machine (.run i) := by
  obtain ⟨e,atFn,rip⟩ := (running_relation ag run).boundary.rip
  rw [fn,linked] at atFn
  cases Option.some.inj atFn
  let pos := symbol.fn.code.firsts.get u.label + u.index
  have used : symbol.fn.code.offsets.get pos∈offsets := by
    rcases ProvableZdr.Linux.Decode.get_mem_vals symbol.fn.code.offsets pos with zero|found
    · rw [zero]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ found
  have checked : Observe.checkedPC x.machine.RIP=true := rip ▸ List.all_eq_true.mp decodes _ used
  have addr := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  have valid := bounds _ used
  have ordinary : Observe.requirement x.machine.RIP=.ordinary := rip ▸ valid.2
  refine ⟨rip ▸ valid.1,by simp [Composition.callAt],?_⟩
  intro q hq
  simp only [Composition.decodeAt,List.mem_singleton] at hq
  subst q
  exact Observe.decoded rfl (Observe.fetch ag run addr.1 addr.2) checked (ordinary ▸ trivial)

theorem away {l p x u} (state : atPrefix l p=x.machine) (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid u) (fn : u.fn="free_tokenizer") :
    publicRequest x.machine x.machine.RIP=none ∧ SiteFacts l p := by
  obtain ⟨low,high⟩ := (ordinaryCursor (i:={}) ag run fn).1
  have neq (p : BitVec 64) (off : p.toNat<0x404530 ∨ 0x404600≤p.toNat) : x.machine.RIP≠p := by
    intro h; rw [h] at low high; omega
  refine ⟨by simp only [publicRequest,ite_eq_right (neq 0x40639d (.inr (by decide))),
    ite_eq_right (neq 0x406040 (.inr (by decide))),ite_eq_right (neq 0x406127 (.inr (by decide)))],?_⟩
  constructor
  · rintro pc atPC (rfl|rfl)
    all_goals exact (neq _ (.inr (by decide)) (state ▸ atPC.rip)).elim
  · intro atPC
    exact (neq _ (.inl (by decide)) (state ▸ atPC.rip)).elim

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
