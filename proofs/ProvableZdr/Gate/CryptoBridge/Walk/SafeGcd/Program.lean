import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Row
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Path
import ProvableZdr.Gate.CryptoBridge.Walk.InverseWrapper
import P256.Proofs.Field.Inverse.SafeGcd.FirstReturn

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field.Inverse P256.Proofs.Field.Inverse.SafeGcd
attribute [local instance] bodyBindings

structure Point where
  ip : BitVec 64
  flags : Flags
  facts : Facts

def Point.Holds (point : Point) (entry r p : RamState) (k : KernelState) : Prop :=
  r.RIP = point.ip ∧ point.facts.Hold entry r ∧ KeyReady point.flags.live r p k

def Point.start : Point := ⟨0x111b70,.none,initialFacts⟩

inductive OperandAt (point : Point) : Window → Prop
  | plain (addr : Address) : OperandAt point ⟨.plain,addr,0⟩
  | region {x : Window} (a : Area) (off : Nat) (fits : off+x.bytes ≤ a.size)
      (edit : x.kind = .write → a.writes = true)
      (pos : ∀ {s r}, point.facts.Hold s r → x.addr.eval r = a.base s + BitVec.ofNat 64 off)
      (ret : x.kind = .ret → ∀ {s r}, point.facts.Hold s r → (x.word r).toNat < 2^32) : OperandAt point x

inductive Checked (allowed : Point → Prop) (pt : Point) : Prop
  | returned (ip : pt.ip = 0x11411e) (sp : ∀ {s r}, pt.facts.Hold s r → stackPtr r = stackPtr s + 8)
  | panic (bad : pt.ip.toNat ∈ panicContinuations)
  | row {win flags eff} (matched : ScalarRow table pt.ip win pt.flags flags eff) (operand : OperandAt pt win)
      (next : ∀ {s r t b}, SafeGcdPre s b → pt.facts.Hold s r → (eff r).Holds r t →
        ∃ dest, allowed dest ∧ t.RIP = dest.ip ∧ dest.facts.Hold s t ∧ ∀ f, dest.flags.live f → flags.live f)

theorem coreRowsOfProgram {allowed : Point → Prop} (start : allowed Point.start)
    (checked : ∀ pt, allowed pt → Checked allowed pt) : CoreRows := by
  intro z w image args h e ret state initial f g n m first s v
  dsimp only
  intro rc ep call machine valid fp src entered base hp reads owned
  obtain ⟨pre,word,input⟩ := hp
  have mem := coreMemory v rc ep call fp src pre reads owned
  obtain ⟨count,final,path,result,values⟩ := Core.returnPath pre word input
  let inv (r p : RamState) (k : KernelState) := ∃ pt, allowed pt ∧ pt.Holds s r p k
  refine ⟨count,final,path.advances,result,values,?_⟩
  apply pairPath image v src entered path (by rintro ⟨ip,_⟩; rw [pre.rip,word] at ip; contradiction)
    result.rip base inv
  · intro p k ready
    exact ⟨Point.start,start,pre.rip,initialFacts_hold word,ready⟩
  · rintro r p k u same ⟨pt,member,ip,facts,ready⟩
    exact ⟨pt,member,ip,facts,ready.peer same⟩
  · rintro r p k ⟨pt,_,_,_,ready⟩
    exact ⟨ready.ram,ready.shadow,ready.kernel,fun _ h => h.elim,fun _ h => h.elim⟩
  · rintro j r p k ran off here ⟨pt,member,ip,facts,ready⟩ i
    cases checked pt member with
    | returned exit stack =>
      exact (off ⟨ip.trans (exit.trans word.symm),stack facts⟩).elim
    | panic bad =>
      exact (Core.excludes_panic pre word ran (ip ▸ bad)).elim
    | @row win flags eff matched op next =>
      have prepared : win.Prepared (w := w) v r := by
        cases op with
        | plain addr => exact Window.preparePlain v
        | region a offset fit edit pos ret =>
          exact win.prepare v here entered (by omega) mem a offset fit (pos facts) edit (fun rtrn => ret rtrn facts)
      have link := forWrapper (key := p256Key image) image (fun tbl => ScalarRow tbl pt.ip win pt.flags flags eff) matched
      obtain ⟨t,q,u,own,rd,held⟩ := link.run image v rc ep call machine valid fp src here ip ready prepared i
      obtain ⟨dest,allowedDest,target,props,use⟩ := next pre facts held
      exact ⟨t,q,u,own,dest,allowedDest,target,props,rd.ram,rd.shadow,rd.kernel,
        fun f h => rd.flags f (use f h),fun f h => rd.shadowFlags f (use f h)⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
