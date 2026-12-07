import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Memory
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Program

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
open Sec1.Coordinate (Area Point Facts Changes At keepReg keepSlot Place)
open InverseWalk (Flags Address Window ScalarRow)
attribute [local instance] bodyBindings

/-- Saved words remain available across disjoint writes to the same stack frame. -/
def keeps (c : Changes) : Place → Bool
  | .reg n => decide (n ∉ c.regs)
  | .slot off => match c.store with
    | none => true
    | some d => decide (d.area = .stack ∧ off+8 ≤ 168 ∧ d.offset+d.bytes ≤ 168 ∧
        (off+8 ≤ d.offset ∨ d.offset+d.bytes ≤ off))

/-- Transfer live addresses and saved return words through the instruction's decoded writes. -/
theorem transferRegisters {before added after : Facts} {c : Changes} {s r t : RamState} {eff : Effect}
    (held : eff.Holds r t) (writes : c.writes s eff.writes) (old : before.Hold s r) (changed : added.Hold s t)
    (cover : ∀ f ∈ after, f ∈ added ∨ f ∈ before ∧ (keeps c f.1) = true) : after.Hold s t := by
  rintro ⟨place,pointer⟩ member
  rcases cover _ member with fresh | ⟨prior,kept⟩
  · exact changed _ fresh
  · cases place with
    | slot off =>
      apply Eq.trans _ (old _ prior)
      apply keepSlot held
      intro i hi item member covered
      have ok := c.component writes member
      cases item <;> try exact covered.elim
      obtain ⟨d,store,rfl,rfl⟩ := ok
      simp only [keeps,store,decide_eq_true_eq] at kept
      obtain ⟨area,word,span,apart⟩ := kept
      obtain ⟨j,hj,eq⟩ := covered
      simp only [Sec1.Coordinate.Slice.addr,area] at eq
      exact RangeApart.offsets (Area.stack.base s) (a := off) (b := d.offset) (len := 8) (count := d.bytes)
        (by omega) (by omega) apart i hi j hj eq
    | reg n =>
      apply Eq.trans _ (old _ prior)
      apply keepReg held
      intro hc
      exact (of_decide_eq_true kept) (c.component writes hc)

inductive OperandAt (l : Layout) (point : Point) : Window → Prop
  | plain (addr : Address) : OperandAt l point ⟨.plain,addr,0⟩
  | region {x : Window} (a : Area) (off : Nat) (fits : l.Fits a off x.bytes)
      (edit : x.kind = .write → a.writes = true)
      (pos : ∀ {s r}, point.facts.Hold s r → x.addr.eval r = a.base s + BitVec.ofNat 64 off)
      (target : x.kind = .ret → ∀ {s r}, point.facts.Hold s r → (x.word r).toNat < 2^32) : OperandAt l point x

/-- One linked instruction establishes the live pointers and flags for its static successor. -/
inductive Checked (l : Layout) (pt dest : Point) : Prop
  | row {win flags eff} (matched : ScalarRow table pt.ip win pt.flags flags eff) (operand : OperandAt l pt win)
      (next : ∀ {s r t}, pt.facts.Hold s r → (eff r).Holds r t →
        t.RIP = dest.ip ∧ dest.facts.Hold s t ∧ ∀ f, dest.flags.live f → flags.live f)

inductive Block (l : Layout) : Nat → Point → Point → Prop
  | stop (p : Point) : Block l 0 p p
  | cons {n a b c} : Checked l a b → Block l n b c → Block l (n+1) a c

theorem Block.append {l n m a b c} (first : Block l n a b) (rest : Block l m b c) : Block l (n+m) a c := by
  induction first with
  | stop => simpa using rest
  | cons head _ ih => simpa only [Nat.succ_add] using Block.cons head (ih rest)

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
variable {h e ret state initial f g n m first s} {l : Layout}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
  (entry : Advances (returnBoundary initial) first initial s)
  (mem : Memory (w := w) v s l)

include rc ep call machine valid fp src entry mem in
theorem Checked.step {tick pt dest} (code : Checked l pt dest) (past : first ≤ tick)
    (start : At image v (s := s) tick pt) : At image v (s := s) (tick+1) dest := by
  obtain @⟨win,flags,eff,matched,op,next⟩ := code
  let key := p256Key image
  have go {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (p256Owned w e) r p k i t q u ∧
        KeyReady dest.flags.live t q u ∧ t.RIP = dest.ip ∧ dest.facts.Hold s t := by
    have facts := start.facts here
    have prepared : win.Prepared (w := w) v r := by
      cases op with
      | plain addr => exact Window.preparePlain (w := w) (r := r) (addr := addr) v
      | region a offset fit edit pos rtrn => exact prepare v here entry past mem _ a offset fit (pos facts) edit (fun eq => rtrn eq facts)
    have link := forWrapper (key := key) image (fun tbl => ScalarRow tbl _ _ _ _ _) matched
    obtain ⟨t,q,u,own,rd,held⟩ := link.run image v rc ep call machine valid fp src here (start.atPC.rip here)
      (start.atPC.paired.2 here) prepared i
    obtain ⟨target,props,use⟩ := next facts held
    exact ⟨t,q,u,own,⟨rd.ram,rd.shadow,rd.kernel,
      fun f h => rd.flags f (use f h),fun f h => rd.shadowFlags f (use f h)⟩,target,props⟩
  constructor
  · apply start.atPC.advance src
    intro r p k here i
    obtain ⟨t,q,u,own,ready,ip,_⟩ := go here i
    exact ⟨t,q,u,own,ready,ip⟩
  · intro r p k here
    apply here.afterOne src (fun r _ _ => dest.facts.Hold s r) (fun _ old => old)
    intro r p k before i
    obtain ⟨t,q,u,owned,_,_,facts⟩ := go before i
    exact ⟨t,q,u,owned,facts⟩

include rc ep call machine valid fp src entry mem in
theorem Block.run {count a b tick} (code : Block l count a b) (past : first ≤ tick)
    (start : At image v (s := s) tick a) : At image v (s := s) (tick+count) b := by
  induction code generalizing tick with
  | stop => exact start
  | @cons count a b c head _ ih =>
    have next := head.step image v rc ep call machine valid fp src entry mem past start
    simpa only [Nat.add_assoc,Nat.add_comm 1 count] using ih (tick := tick+1) (by omega) next

end
end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters
