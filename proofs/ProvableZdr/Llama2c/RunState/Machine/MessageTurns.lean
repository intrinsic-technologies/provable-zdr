import ProvableZdr.Llama2c.RunState.Machine.MessageTerminal

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Llama2c.Main.Exit

def TerminalHeld (l : Launch) (x : State image) : Prop :=
  ∃ I : State image → Prop, TerminalResources l I ∧ I x

theorem universalTerminal (l : Launch) : TerminalResources l (TerminalHeld l) where
  agree := fun ⟨_,frame,h⟩ => frame.agree h
  pipes := fun ⟨_,frame,h⟩ => frame.pipes h
  request := fun ⟨_,frame,h⟩ => frame.request h
  reject := fun ⟨_,frame,h⟩ => frame.reject h
  count := fun ⟨_,frame,h⟩ => frame.count h
  advance := by
    rintro x d t es ⟨I,frame,h⟩ step cont
    obtain ⟨y,go,hy⟩ := frame.advance h step cont
    exact ⟨y,go,I,frame,hy⟩

/-- Extend an existing terminal frame by states that can enter it on a
    nonterminal decision, including yield replies in exit_group. -/
theorem terminalExtend {l} (J : State image → Prop)
    (agree : ∀ {x}, J x → Agrees instrs.lifting x) (pipe : ∀ {x}, J x → PipeFrame l x.machine)
    (request : ∀ {x e}, J x → PendingPipe l x.machine e → PipeQuiet x.machine ∧ Nonempty (PipeRequest l x.machine e))
    (reject : ∀ {x d}, J x → RejectExternal d=true → Engine.step P x.machine d=.reject)
    (count : ∀ {x d t es}, J x → (∀ f a, d≠.trigger f a) → Engine.step P x.machine d=.next t es →
      armedCount t.external≤armedCount x.machine.external)
    (advance : ∀ {x d t es}, J x → Engine.step P x.machine d=.next t es →
      (Ladder.exitStatus? es).isSome=false → ∃ y, (linuxUserVM image instrs.knows).step x d=.next y es ∧
        (J y ∨ TerminalHeld l y)) {x} (h : J x) : TerminalHeld l x := by
  let prior := universalTerminal l
  refine ⟨fun y => J y ∨ TerminalHeld l y,⟨?_,?_,?_,?_,?_,?_⟩,.inl h⟩
  · exact fun hh => hh.elim agree prior.agree
  · exact fun hh => hh.elim pipe prior.pipes
  · exact fun hh pending => hh.elim (fun a => request a pending) (fun a => prior.request a pending)
  · exact fun hh ext => hh.elim (fun a => reject a ext) (fun a => prior.reject a ext)
  · exact fun hh ordinary go => hh.elim (fun a => count a ordinary go) (fun a => prior.count a ordinary go)
  · rintro y d t es (a|a) go cont
    · exact advance a go cont
    · obtain ⟨z,step,hz⟩ := prior.advance a go cont
      exact ⟨z,step,.inr hz⟩

structure TerminalGame (l : Launch) (x : State image) (n : Nat) : Prop where
  path : ExitPath l x.machine n
  held : TerminalHeld l x

theorem TerminalGame.weaken {l x n m} (h : TerminalGame l x n) (le : n≤m) : TerminalGame l x m :=
  ⟨h.path.weaken le,h.held⟩

/-- A scheduler turn at an ordinary instruction or syscall may idle on the
    same VM. A productive successor carries its own terminal invariant. -/
theorem terminalGameTurn {l x n} (ag : Agrees instrs.lifting x) (pipe : PipeFrame l x.machine)
    (admitted : ∀ {e}, PendingPipe l x.machine e → PipeQuiet x.machine ∧ Nonempty (PipeRequest l x.machine e))
    (site : SiteState l x.machine) (facts : StateFacts x.machine l.tid)
    (safe : Safe l.initial x.machine l.tid l.ports) (enabled : Advance x.machine)
    (reject : ∀ {d}, RejectExternal d=true → Engine.step P x.machine d=.reject)
    (turn : ∀ d, NoOutsidePipeActions d → (linuxUserVM image instrs.knows).step x d=.reject ∨
      (∃ tid, d=.schedule tid ∧ (linuxUserVM image instrs.knows).step x d=.next x []) ∨
      ∃ y, (linuxUserVM image instrs.knows).step x d=.next y [] ∧ Observed l x.machine d ∧
        armedCount y.machine.external≤armedCount x.machine.external ∧ TerminalGame l y n) :
    TerminalGame l x (n+1) := by
  refine ⟨ExitPath.turn site facts safe enabled (fun d passive => ?_),?_⟩
  · rcases turn d passive with rej | ⟨tid,eq,go⟩ | ⟨y,go,obs,_,next⟩
    · exact .inl (.inl (step_reject.mp rej))
    · exact .inl (.inr ⟨tid,eq,(step_next go).1⟩)
    · exact .inr ⟨_,(step_next go).1,obs,next.path⟩
  let old := universalTerminal l
  let I := fun z : State image => z=x ∨ TerminalHeld l z
  refine ⟨I,⟨?_,?_,?_,?_,?_,?_⟩,.inl rfl⟩
  · rintro _ (rfl|h); exact ag; exact old.agree h
  · rintro _ (rfl|h); exact pipe; exact old.pipes h
  · rintro _ _ (rfl|h); exact admitted; exact old.request h
  · rintro _ d (rfl|h); exact reject; exact old.reject h
  · rintro z d t es (rfl|h) ordinary step
    · rcases turn d (noOutsidePipeActions_of_ne fun _ hid => by
          subst hid; exact engine_externalPipeEnd_ne_next step) with rej | ⟨_,_,go⟩ | ⟨_,go,_,count,_⟩
      · rw [step_reject.mp rej] at step;cases step
      · rw [(step_next go).1] at step;cases step;exact Nat.le_refl _
      · rw [(step_next go).1] at step;cases step;exact count
    · exact old.count h ordinary step
  · rintro z d t es (rfl|h) step cont
    · rcases turn d (noOutsidePipeActions_of_ne fun _ hid => by
          subst hid; exact engine_externalPipeEnd_ne_next step) with rej | ⟨_,_,go⟩ | ⟨y,go,_,_,next⟩
      · rw [step_reject.mp rej] at step;cases step
      · rw [(step_next go).1] at step;cases step;exact ⟨_,go,.inl rfl⟩
      · rw [(step_next go).1] at step;cases step;exact ⟨y,go,.inr next.held⟩
    · obtain ⟨y,go,held⟩ := old.advance h step cont
      exact ⟨y,go,.inr held⟩

end ProvableZdr.Llama2c.RunState.Machine
