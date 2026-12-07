import LinuxUser.Syscalls.Files.Iovec
import Std.Tactic

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

theorem bind_success {α β : Type} {x : Except Stop α} {f : α → Except Stop β} {y : β}
    (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases ok
  | ok a => exact ⟨a, rfl, ok⟩

private theorem loop_preserves {α β : Type} (f : α → β → SysM (ForInStep β)) (inv : β → Prop)
    (body : ∀ b a ctx next t, inv a → (f b a).run ctx = .ok (next, t) →
      match next with | .done v | .yield v => inv v)
    (bs : List α) (a : β) (ctx : Context) {v t} (start : inv a)
    (done : (forIn bs a f).run ctx = .ok (v,t)) : inv v := by
  induction bs generalizing a ctx with
  | nil => cases done; exact start
  | cons b bs ih =>
    rw [List.forIn_cons, StateT.run_bind] at done
    obtain ⟨⟨step, mid⟩, hstep, rest⟩ := bind_success done
    have holds := body _ _ _ _ _ start hstep
    cases step with
    | done s => cases rest; exact holds
    | yield s => exact ih s mid holds rest

private theorem readBytes_length {sp : AddressSpace} {back : BackingStore} {addr n : Nat}
    {bs : List UInt8} (h : sp.readBytes back addr n = some bs) : bs.length = n := by
  unfold AddressSpace.readBytes at h
  by_cases accessible : sp.accessiblePrefix back .read addr n = n <;> simp [accessible, guard, Option.bind] at h
  subst bs
  simp

/-- Each gather from any number of imported segments either faults, or supplies the
requested number of bytes. Earlier segments of a faulted chunk are never published. -/
theorem gather_length (bs : List UserBuffer) (n : Nat) (fault : Option Nat) (ctx : Context)
    {data : List UInt8} {after : Context}
    (done : (readBuffers bs n fault).run ctx = .ok (some data, after)) : data.length = n := by
  unfold readBuffers at done
  rw [StateT.run_bind] at done
  obtain ⟨⟨⟨ret, seg, rem, parts⟩,mid⟩, loop, finish⟩ := bind_success done
  let inv (v : Option (Option (List UInt8)) × Nat × Nat × List (List UInt8)) :=
    (v.1 = none ∨ v.1 = some none) ∧ v.2.2.1 + v.2.2.2.reverse.flatten.length = n
  have result : inv (ret,seg,rem,parts) := by
    refine loop_preserves _ inv ?_ bs (none,0,n,[]) ctx (by simp [inv]) loop
    intro b a c next t start step
    obtain ⟨sel, segment, left, rev⟩ := a
    have eq := start.2
    dsimp only at eq
    dsimp only at step
    split at step
    · cases step; exact ⟨.inl rfl, eq⟩
    · split at step
      · cases step; exact ⟨.inl rfl, eq⟩
      · rw [StateT.run_bind] at step
        obtain ⟨⟨_, c'⟩, _, step⟩ := bind_success step
        split at step
        · cases step; exact ⟨.inr rfl, eq⟩
        · rw [StateT.run_bind] at step
          obtain ⟨⟨sp, c''⟩, _, step⟩ := bind_success step
          simp only [StateT.run_bind, StateT.run_get, pure_bind] at step
          split at step
          next bytes present =>
            cases step
            split at present
            · have len := readBytes_length present
              refine ⟨.inl rfl, ?_⟩
              simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
                List.append_nil, List.length_append, len]
              omega
            · cases present
          next => cases step; exact ⟨.inl rfl, eq⟩
  obtain ⟨retEq, countEq⟩ := result
  dsimp only at retEq countEq finish
  rcases retEq with rfl | rfl
  · by_cases injected : fault.isSome = true <;> simp [injected] at finish
    · cases finish
    · split at finish <;> cases finish <;> omega
  · cases finish

end ProvableZdr.Llama2c.Pipe
