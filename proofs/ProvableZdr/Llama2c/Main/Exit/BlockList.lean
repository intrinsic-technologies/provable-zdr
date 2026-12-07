import ProvableZdr.Llama2c.Main.Exit.BoundedSpan

namespace ProvableZdr.Llama2c.Main.Exit.Trace

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure CheckedSite where
  fn : Sym
  label : Nat
  checked : ∀ {F body}, image.func fn = some F → F.blocks label = some body → CheckedBlock fn label body

def accepts (sites : List CheckedSite) (fn : Sym) (label : Nat) : Bool :=
  sites.any fun site => site.fn == fn && site.label == label

theorem certifiedSites (sites : List CheckedSite) : Certified (accepts sites) := by
  intro f b F body ok found block
  obtain ⟨site,_,equal⟩ := List.any_eq_true.mp ok
  obtain ⟨name,label⟩ := Bool.and_eq_true_iff.mp equal
  cases beq_iff_eq.mp name
  cases beq_iff_eq.mp label
  exact site.checked found block

def checkedSite {f b e body} (entry : image.entry f = some e) (block : e.func.blocks b = some body)
    (loc : ExpiryLocal code body) (stores : Guarded body)
    (clean : ∀ i : Fin (e.func.counts b).length, let p := e.place.pc e.fn.code (e.fn.code.firsts.get b+i)
      0x401000 ≤ p.toNat ∧ p.toNat+shutdownWidth p ≤ 0x401000+69718 ∧ shutdownDecode p = true ∧ outsideSites p = true) :
    CheckedSite where
  fn := f
  label := b
  checked := by
    intro F other found hit
    cases Option.some.inj ((Image.func_of_entry entry).symm.trans found)
    cases Option.some.inj (block.symm.trans hit)
    exact linkedBlock entry loc stores clean

macro "shutdown_decoder" : tactic => `(tactic|
  (delta shutdownDecode Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
   simp only [←Array.findSome?_toList]
   decide +kernel))

end ProvableZdr.Llama2c.Main.Exit.Trace
