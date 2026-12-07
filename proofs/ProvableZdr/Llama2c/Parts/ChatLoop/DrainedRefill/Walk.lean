import ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill.Closure

namespace ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Llama2c.ChatLoop Musl.Stdio Mallocng ScratchDepth.Interior
open Llama2c.Main.BuildTokenizerSampler Parts.Chat Parts.Chat.NativePrompt

abbrev under (u : Thread KernelData) (outer : Public.Frames) := u.withStack (u.stack ++ outer)

theorem guideStack (s : Guide.Site) : ChatStack (Guide.readFrames s mainCaller) := by
  refine ⟨[_],rfl,?_⟩
  intro fr h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨_,_,_,rfl,.inl (by decide),trivial⟩

theorem callersChat {outer stack} (base : ChatStack outer) (h : Callers cert.Member outer stack) :
    ChatStack stack := by
  induction h with
  | root => exact base
  | @call f k pc _ known _ ih =>
    obtain ⟨fr,rfl,all_⟩ := ih
    refine ⟨.call f k pc :: fr,rfl,?_⟩
    intro fr hfr
    rcases List.mem_cons.mp hfr with rfl | mem
    · exact ⟨_,_,_,rfl,(labels (b := k) known).1,(labels (b := k) known).2.1⟩
    · exact all_ _ mem

private theorem pureHead {l : Launch} {outer a b : _} {n : Nat}
    (base : ChatStack outer) (here : ClosureCertificate.InFunction cert outer a)
    (apart : Basic.Space.FilesApart a.cursor.store) {root state}
    (at_ : ThreadAt Img.instrs root a state) (step : a.step Img.image = .next b)
    (rest : PurePath l b n) : PurePath l a (n+1) := by
  intro i u v hi path go
  cases i with
  | zero =>
    cases path
    cases Thread.Outcome.next.inj (go.symm.trans step)
    have kept := (writes.cursor at_ here.fn).next (start := a.cursor.store) ⟨apart,rfl,fun _ _ _ _ => rfl⟩ step
    have h := labels (b := a.label) here.fn
    refine ⟨h.1,h.2.1,callersChat base here.callers,h.2.2,?_,kept.2⟩
    intro root s aAt
    obtain ⟨e,hf,pc⟩ := aAt.rip
    rw [pc]; exact cert.addresses here.fn hf _
  | succ i =>
    cases path with
    | succ first tail =>
      cases Thread.Outcome.next.inj (first.symm.trans step)
      exact rest (by omega) tail go

theorem pureWalk {l a b n k outer x} (path : StepsN Img.image n a b)
    (base : ChatStack outer) (inside : ClosureCertificate.InFunction cert outer (under a outer))
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (under a outer)) (apart : Basic.Space.FilesApart a.cursor.store)
    (end_ : ∀ {y}, Agrees Img.instrs.lifting y → Running y l.tid (under b outer) →
      ClosureCertificate.InFunction cert outer (under b outer) → Basic.Space.FilesApart b.cursor.store →
      PurePath l (under b outer) k) : PurePath l (under a outer) (n+k) := by
  induction path generalizing x with
  | zero => rw [Nat.zero_add]; exact end_ ag run inside apart
  | @succ n a a' b step path ih =>
    have go := Thread.step_append_next step outer
    obtain ⟨y,_,next,ag'⟩ := Img.instrs.run_step go ag run {}
    have at_ := (running_relation ag run).boundary
    have before : ∀ o, ¬ ReturnThread Img.image outer o (under a outer) := by
      rintro o ⟨F,found,last,stack,ret⟩
      change a.stack ++ outer = outer at stack
      have nil : a.stack = [] := by have len := congrArg List.length stack; simp at len; simpa using len
      have back : ReturnThread Img.image [] o a := ⟨F,found,last,nil,ret⟩
      rw [back.step] at step; contradiction
    have inside' := ClosureCertificate.nextFunction inside at_ before go
    have apart' := ((writes.cursor at_ inside.fn).next (start := a.cursor.store) ⟨apart,rfl,fun _ _ _ _ => rfl⟩ go).1
    rw [Nat.succ_add]
    intro i u v hi pr g
    exact pureHead base inside apart at_ go (ih inside' ag' next apart' end_) hi pr g

theorem pathCert {l a b n outer x} (path : StepsN Img.image n a b)
    (base : ChatStack outer) (inside : ClosureCertificate.InFunction cert outer (under a outer))
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (under a outer))
    (apart : Basic.Space.FilesApart a.cursor.store) : PurePath l (under a outer) n :=
  pureWalk (k := 0) path base inside ag run apart (fun _ _ _ _ hi => by omega)

theorem returnCert {l a b n outer x o target} (path : StepsN Img.image n a b)
    (base : ChatStack outer) (inside : ClosureCertificate.InFunction cert outer (under a outer))
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (under a outer))
    (apart : Basic.Space.FilesApart a.cursor.store) (last : b.step Img.image = .done o)
    (back : Thread.ret Img.image outer o = .next target) :
    StepsN Img.image (n+1) (under a outer) target ∧ PurePath l (under a outer) (n+1) := by
  obtain ⟨nil,step⟩ := step_done_withStack last outer
  have go : (under b outer).step Img.image = .next target := by simpa [under,nil] using step.trans back
  exact ⟨(path.append outer).trans (.succ go (.zero _)),
    pureWalk path base inside ag run apart (fun ag' run' here ap =>
      pureHead base here ap (running_relation ag' run').boundary go (fun hi => by omega))⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill
