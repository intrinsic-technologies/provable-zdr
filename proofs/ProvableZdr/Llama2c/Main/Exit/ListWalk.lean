import ProvableZdr.Llama2c.Main.Exit.ListSites
import ProvableZdr.Llama2c.Main.Exit.StdioEntry

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Trace

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

private theorem listPrefixChecked : unchecked (accepts ListSites.sites)
    (.atBlock "close_file" 0 [some ("__stdio_exit",6)]) 20 false (.atBlock "__stdio_exit" 0 []) = false := by
  decide +kernel

/-- Reflect the empty list walk through musl's real lock fast path. The next
    activation is close_file(stdin), with the stdout visit on the return stack. -/
theorem firstStaticSpan {c : Call} (entry : Musl.Stdio.Exit.Entry c) (initial : Musl.Stdio.Exit.Initial c [])
    (rs : List (Frame KernelData)) :
    ∃ t v inner u, Thread.enterFn image "__stdio_exit" c.args c.mem rs = some t ∧
      Musl.Stdio.Exit.Live c v ∧ Musl.Stdio.Exit.Child c .input v (Musl.Stdio.Exit.locked c) Musl.Stdio.stdin inner ∧
      Thread.enterFn image "close_file" inner.args inner.mem (Musl.Stdio.Exit.frame 6 0x411b3e::rs) = some u ∧
      Span 20 t u := by
  obtain ⟨t,v,inner,u,start,live,child,finish,steps⟩ := firstStatic entry initial []
  obtain ⟨F,found,orig,src⟩ := originOfFunction start
  obtain ⟨G,lookup,_,dst⟩ := originOfFunction finish
  cases Option.some.inj (Musl.Stdio.Exit.lookup.symm.trans found)
  cases Option.some.inj (Musl.Stdio.ExitFile.lookup.symm.trans lookup)
  have cert := spanOfChecked (certifiedSites ListSites.sites) steps orig (by rw [src,dst]; exact listPrefixChecked)
  have replay := cert.append rs
  rw [Thread.enterFn_stack_eq start,Thread.enterFn_stack_eq finish,List.nil_append,List.cons_append,List.nil_append] at replay
  refine ⟨_,v,inner,_,?_,live,child,?_,replay⟩
  · rw [Thread.enterFn_stack (stack:=[]) rs,start]; rfl
  · rw [Thread.enterFn_stack (stack:=[Musl.Stdio.Exit.frame 6 0x411b3e]) (Musl.Stdio.Exit.frame 6 0x411b3e::rs),finish]; rfl

end ProvableZdr.Llama2c.Main.Exit
