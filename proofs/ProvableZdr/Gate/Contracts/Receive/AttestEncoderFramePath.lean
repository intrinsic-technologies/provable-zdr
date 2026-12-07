import ProvableZdr.Gate.Contracts.Wire.AttestEncoderSpan

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup
open ProvableZdr.Gate.Contracts.Wire

/-- Run a checked block up to its first exit. Each executed row accounts for
its writes, and a scheduler or network interleaving preserves the same bytes. -/
theorem attest_encoder_frame_path {base count : Nat} {stop : BitVec 64} (state : KernelState → Prop)
    (idle : ∀ {a b}, SameProcessView a b → state a → state b)
    (row : ∀ {h a b i es}, Control.MachineControl h a → Control.selected a →
      state a → a.RIP ≠ stop → Engine.step P a (.run i) = .next b es →
      KernelTables a b ∧ state b ∧ AttestUnwritten base count h a (h ++ [⟨a,.run i,b,es⟩]) b)
    {a steps t h w} (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a) (start : state a)
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ stop) :
    state t ∧ Solo pid1 t ∧ AttestUnwritten base count h a (h ++ steps) t := by
  induction path generalizing h with
  | nil => exact ⟨start,solo,by simpa using (AttestUnwritten.nil (h := h) (s := _))⟩
  | @cons a d b es tail t step _ _ ih =>
    let e : Edge := ⟨a,d,b,es⟩
    obtain ⟨v,snap⟩ := inv.prefix h.length e (by simp [e])
    have m : Control.MachineControl h a := by simpa only [List.take_left] using snap.endpoint.refined.machine
    have rest : Invariant installed ((h ++ [e]) ++ tail) t w := by simpa [e] using inv
    have ft := fun x (mem : x ∈ tail) => first x (List.mem_cons_of_mem _ mem)
    suffices next : state b ∧ Solo pid1 b ∧ AttestUnwritten base count h a (h ++ [e]) b by
      obtain ⟨last,active,kept⟩ := ih rest next.2.1 next.1 ft
      exact ⟨last,active,by simpa [e] using next.2.2.append kept⟩
    by_cases ran : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := ran
      obtain ⟨task,found,user⟩ := solo.user
      have on : Control.selected a := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
      obtain ⟨tables,next,kept⟩ := row m on start (first _ List.mem_cons_self i rfl) step
      exact ⟨next,solo.of_tables tables,kept⟩
    · obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (ran ⟨i,eq⟩).elim) step
      · exact ⟨idle view start,view.solo solo,.tables (e := e) rfl
          (by change (b.external.task? pid1).map Task.space = _; simp only [KernelData.task?,view.tasks])
          view.spaces view.backing⟩
      · contradiction

end ProvableZdr.Gate.Proof.Receive
