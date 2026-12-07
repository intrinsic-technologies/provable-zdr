import ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode.FormatWrites

namespace ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat NativePrompt Llama2c.Main.BuildTokenizerSampler

def Ordinary (f : Sym) := ∀ {e}, Img.image.entry f = some e →
  ∀ i, MallocReach.ordinaryPC (e.place.pc e.fn.code i) = true

theorem ordinaryOfTable {f : Sym} {e : Entry KernelData} (found : Img.image.entry f = some e)
    (table : (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
      (fun off => MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 off)) = true) :
    Ordinary f := by
  intro e' eq i
  cases Option.some.inj (found.symm.trans eq)
  exact List.all_eq_true.mp table _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _))

structure Point (t : Thread KernelData) : Prop where
  member : Certificates.ChatCode.RegisteredExt.chatAllocMember t.fn
  reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label
  frames : ChatFrames t.stack
  fn : t.fn ≠ "main"
  pc : Ordinary t.fn
  writes : BodyKeeps t.cursor.body

inductive Walk : Thread KernelData → Thread KernelData → Prop where
  | nil (u) : Walk u u
  | cons {u v w} : Point u → u.step Img.image = .next v → Walk v w → Walk u w

theorem Walk.trans {a b c} (h : Walk a b) (r : Walk b c) : Walk a c := by
  induction h with
  | nil => exact r
  | cons pt go _ ih => exact .cons pt go (ih r)

private theorem appendFrames {a b} (ha : ChatFrames a) (hb : ChatFrames b) : ChatFrames (a++b) :=
  fun fr h => (List.mem_append.mp h).elim (ha fr) (hb fr)

theorem Walk.append {u v} (h : Walk u v) (s) (frames : ChatFrames s) :
    Walk (u.withStack (u.stack++s)) (v.withStack (v.stack++s)) := by
  induction h with
  | nil => exact .nil _
  | cons pt go _ ih =>
    exact .cons ⟨pt.member,pt.reach,appendFrames pt.frames frames,pt.fn,pt.pc,pt.writes⟩
      (Thread.step_append_next go s) ih

theorem Walk.path {u v} (h : Walk u v) (l : Launch) (apart : Basic.Space.FilesApart u.cursor.store) :
    ∃ n, StepsN Img.image n (u.withStack (u.stack++mainCaller)) (v.withStack (v.stack++mainCaller)) ∧
      PurePath l (u.withStack (u.stack++mainCaller)) n := by
  induction h with
  | nil => exact ⟨0,.zero _,fun lt => (Nat.not_lt_zero _ lt).elim⟩
  | @cons a b c pt go _ ih =>
    have files : Files a.cursor.store a.cursor.store := ⟨apart,rfl,fun _ _ _ _ => rfl⟩
    have kept := pt.writes.next files go
    obtain ⟨n,steps,safe⟩ := ih kept.1
    have moved := Thread.step_append_next go mainCaller
    refine ⟨n+1,.succ moved steps,?_⟩
    intro i u v lt path move
    cases path with
    | zero =>
      cases Thread.Outcome.next.inj (moved.symm.trans move)
      refine ⟨pt.member,pt.reach,⟨_,rfl,pt.frames⟩,pt.fn,?_,kept.2⟩
      intro base s pos
      obtain ⟨e,found,rip⟩ := pos.rip
      rw [rip]
      exact pt.pc found _
    | succ first tail =>
      cases Thread.Outcome.next.inj (moved.symm.trans first)
      exact safe (by omega) tail move

end ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode
