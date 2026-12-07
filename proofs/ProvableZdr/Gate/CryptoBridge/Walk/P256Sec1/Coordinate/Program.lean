import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Row
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Access
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Transfer

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Sec1.Decompress.Convert
open InverseWalk (Flags Address Window ScalarRow)
attribute [local instance] bodyBindings

structure Point where
  ip : BitVec 64
  flags : InverseWalk.Flags
  facts : Facts

inductive OperandAt (point : Point) : Window → Prop
  | plain (addr : Address) : OperandAt point ⟨.plain,addr,0⟩
  | region {x : Window} (a : Area) (off : Nat) (fits : off+x.bytes ≤ a.size)
      (edit : x.kind = .write → a.writes = true)
      (pos : ∀ {s r}, point.facts.Hold s r → x.addr.eval r = a.base s + BitVec.ofNat 64 off)
      (ret : x.kind = .ret → ∀ {s r}, point.facts.Hold s r → (x.word r).toNat < 2^32) : OperandAt point x

/-- One linked instruction establishes the live pointers and flags for its static successor. -/
inductive Checked (pt dest : Point) : Prop
  | row {win flags eff} (matched : ScalarRow table pt.ip win pt.flags flags eff) (operand : OperandAt pt win)
      (next : ∀ {s r t b}, Pre s b → pt.facts.Hold s r → (eff r).Holds r t →
        t.RIP = dest.ip ∧ dest.facts.Hold s t ∧ ∀ f, dest.flags.live f → flags.live f)

inductive Block : Nat → Point → Point → Prop
  | stop (p : Point) : Block 0 p p
  | cons {n a b c} : Checked a b → Block n b c → Block (n+1) a c

theorem Block.append {n m a b c} (first : Block n a b) (rest : Block m b c) : Block (n+m) a c := by
  induction first with
  | stop => simpa using rest
  | cons head _ ih => simpa only [Nat.succ_add] using Block.cons head (ih rest)

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
variable {h e ret state initial f g n m first s}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
  (entry : Advances (returnBoundary initial) first initial s) (pre : Pre s (returnBoundary initial))
  (mem : Memory (w := w) v s)

structure At (tick : Nat) (pt : Point) : Prop where
  atPC : P256At image v tick pt.ip pt.flags.live
  facts : ∀ {r p k}, KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial)
    v.watch initial (runnerRAM v) e.after tick r p k → pt.facts.Hold s r

include rc ep call machine valid fp src entry pre mem in
theorem Checked.step {tick pt dest} (code : Checked pt dest) (past : first ≤ tick)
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
      | region a offset fit edit pos rtrn => exact prepareOperand v here entry past mem _ a offset fit (pos facts) edit (fun h => rtrn h facts)
    have link := forWrapper (key := key) image (fun tbl => ScalarRow tbl _ _ _ _ _) matched
    obtain ⟨t,q,u,own,rd,held⟩ := link.run image v rc ep call machine valid fp src here (start.atPC.rip here)
      (start.atPC.paired.2 here) prepared i
    obtain ⟨target,props,use⟩ := next pre facts held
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

include rc ep call machine valid fp src entry pre mem in
theorem Block.run {count a b tick} (code : Block count a b) (past : first ≤ tick)
    (start : At image v (s := s) tick a) : At image v (s := s) (tick+count) b := by
  induction code generalizing tick with
  | stop => exact start
  | @cons count a b c head _ ih =>
    have next := head.step image v rc ep call machine valid fp src entry pre mem past start
    simpa only [Nat.add_assoc,Nat.add_comm 1 count] using ih (tick := tick+1) (by omega) next

end
end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
