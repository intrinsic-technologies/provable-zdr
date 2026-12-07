import ProvableZdr.Llama2c.Main.Exit.Targets

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- For a checked call graph, the entry of each registered block admits the
    instruction decoder, native stores and timer-expiry transport. -/
structure NativeRegion where
  count : Sym → Nat
  blocks : ∀ {f F b body}, 0 < count f → image.func f = some F → F.blocks b = some body →
    0 < (F.counts b).length ∧ Targets.targets count f body = true ∧
    ExpiryLocal code body ∧ Guarded body
  pc : ∀ {f F b body}, 0 < count f → image.func f = some F → F.blocks b = some body →
    ∀ t : Thread KernelData, t.fn = f → t.label = b → t.index < (F.counts b).length → OrdinaryPC t

namespace NativeRegion

def callers (R : NativeRegion) : List (Frame KernelData) → Prop
  | [] => True
  | .call f _ _ :: s => 0 < R.count f ∧ callers R s
  | _ => False

/-- The cursor may be in the middle of a checked block. The original block
    remains available for looking up the physical instruction address. -/
structure Cursor (R : NativeRegion) (t : Thread KernelData) : Prop where
  member : 0 < R.count t.fn
  stack : R.callers t.stack
  block : ∃ F body, image.func t.fn = some F ∧ F.blocks t.label = some body ∧ t.index < (F.counts t.label).length
  targets : Targets.targets R.count t.fn t.cursor.body = true
  locality : ExpiryLocal code t.cursor.body
  stores : Guarded t.cursor.body

theorem atBlock {R : NativeRegion} {f b v m stack t} (en : Thread.enter image f b v m stack = some t)
    (member : 0 < R.count f) (prior : R.callers stack) : Cursor R t := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enter_eq_some en
  obtain ⟨positive,checked,locality,stores⟩ := R.blocks member found block
  exact ⟨member,prior,⟨F,body,found,block,positive⟩,checked,locality,stores⟩

theorem atFunction {R : NativeRegion} {f v m stack t} (en : Thread.enterFn image f v m stack = some t)
    (member : 0 < R.count f) (prior : R.callers stack) : Cursor R t := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some en
  exact atBlock (Thread.enter_of_blocks found block ..) member prior

private theorem afterTransfer {R : NativeRegion} {f b frames u} (member : 0 < R.count f) (prior : R.callers frames)
    (tr : Transfer Value KernelData Target Target.sig Reg.count) (safe : Targets.allowed R.count tr)
    (go : Thread.transfer image f b frames tr = .next u) : Cursor R u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases frames with
    | nil => contradiction
    | cons fr rest =>
      cases fr with
      | call caller label guard =>
        simp only [Thread.transfer_returned,Thread.ret_call] at go
        split at go
        · exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) prior.1 prior.2
        · contradiction
      | restorer | signal => exact prior.elim
  | jump loc =>
    obtain ⟨target,args,k⟩ := loc
    cases target with
    | «local» _ => exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) member prior
    | fn _ => exact atFunction (Thread.Outcome.ofOption_eq_next.mp go) safe prior
    | dyn | sigreturn | sys | trap => exact False.elim safe
  | call loc ret =>
    obtain ⟨target,args,k⟩ := loc
    obtain @⟨_,dest,kept,arity,pc⟩ := ret
    cases dest with
    | «local» r =>
      cases target with
      | «local» _ => exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) member ⟨member,prior⟩
      | fn _ => exact atFunction (Thread.Outcome.ofOption_eq_next.mp go) safe ⟨member,prior⟩
      | dyn | sigreturn => exact False.elim safe
      | sys | trap => contradiction
    | _ => cases target <;> contradiction

theorem Cursor.clean {R t} (h : Cursor R t) : OrdinaryPC t := by
  obtain ⟨_,_,found,body,ix⟩ := h.block
  exact R.pc h.member found body t rfl rfl ix

theorem Cursor.next {R t u} (h : Cursor R t) (go : t.step image = .next u) :
    Cursor R u ∧ NativeStore t.cursor.store u.cursor.store := by
  obtain ⟨F,body,found,block,index⟩ := h.block
  by_cases inner : t.index+1 < (F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go
    · rename_i cur advance
      cases go
      obtain ⟨stores,frame⟩ := h.stores.advance advance
      exact ⟨⟨h.member,h.stack,⟨F,body,found,block,inner⟩,Targets.advance h.targets advance,
        (h.locality.advance advance 0 {} ⟨.monotonic,0⟩ default).2.1,stores⟩,frame⟩
    · contradiction
  · rw [Thread.step_last found inner] at go
    exact ⟨afterTransfer h.member h.stack _ (Targets.evalAllowed _ h.targets _ _) go,h.stores.finish (transfer_store go)⟩

/-- Reflect the original StepsN in a caller stack, retaining the exact
    cursor and all intermediate physical stores through the last instruction. -/
theorem reflectSteps {R endAt n k t u} (steps : StepsN image n t u) (start : Cursor R t)
    (outer : List (Frame KernelData))
    (tail : Cursor R u → ShutdownWalk endAt k (u.withStack (u.stack ++ outer))) :
    ShutdownWalk endAt (k+n) (t.withStack (t.stack ++ outer)) := by
  induction steps with
  | zero => exact tail start
  | succ go _ ih =>
    obtain ⟨cursor,store⟩ := start.next go
    exact .move start.clean start.locality (Thread.step_append_next go outer) store (ih cursor tail)

/-- The last RET of a checked pure call uses the same native output and
    ABI post as the empty-stack proof. The return edge installs its caller. -/
theorem reflectCall {R : NativeRegion} {endAt k B t out} (exec : ExecWithin image B t out)
    (start : Cursor R t) (empty : t.stack = []) (outer : List (Frame KernelData)) {resume}
    (ret : Thread.ret image outer out = .next resume) (tail : ShutdownWalk endAt k resume) :
    ∃ n ≤ B+1, ShutdownWalk endAt (k+n) (t.withStack outer) := by
  obtain ⟨n,u,limit,steps,done_⟩ := exec
  obtain ⟨emptyEnd,last⟩ := step_done_withStack done_ outer
  have ref := reflectSteps (k:=k+1) steps start outer (by
    intro cursor
    rw [emptyEnd,List.nil_append]
    have go := last.trans ret
    obtain ⟨F,body,found,block,ix⟩ := cursor.block
    by_cases inside : u.index+1 < (F.counts u.label).length
    · rw [Thread.step_inside found inside] at done_
      split at done_ <;> contradiction
    · have edge := go
      rw [Thread.step_last (t:=u.withStack outer) found inside] at edge
      exact .move cursor.clean cursor.locality go (cursor.stores.finish (transfer_store edge)) tail)
  rw [empty,List.nil_append] at ref
  exact ⟨n+1,by omega,by simpa only [Nat.add_assoc,Nat.add_comm 1 n] using ref⟩

end NativeRegion
end ProvableZdr.Llama2c.Main.Exit
