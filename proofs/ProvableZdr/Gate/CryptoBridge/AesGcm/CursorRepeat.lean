import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorLive

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Spec Spec.Gate
attribute [local instance] bodyBindings

abbrev LiveStep (a : CursorInput) (r t : RamState) (k u : KernelState) (i : StepInputs) :=
  BodyTable.CursorStep AesGcmBody.table pid1 a.boundary a.inside a.watch (CursorLive a) r t k u i

theorem RepeatCursor.advance {a r k} (cursor : RepeatCursor a r k) (m : CursorMachine a r k)
    (i : StepInputs) : ∃ t u, LiveStep a r t k u i := by
  obtain ⟨op,pc,site,start,small,guard,supported,bound,flags,rejoin,j,n,count,index,ip,loop,pos,fs,ready⟩ := cursor
  obtain ⟨ref,selected⟩ := m.context.user
  obtain ⟨t,u,next⟩ := repeat_edge site guard supported index ip loop pos bound m.cpu fs ref selected
    ready m.loaded (a.watches (repeat_sites site)) m.context.executable m.context.separate a.outside m.context.resident i
  have machine : CursorMachine a t u := ⟨next.cpu,next.loaded,m.context.owned next.frame.tables⟩
  obtain ⟨row,found,held⟩ := next.decoded
  have counter : rcx.read r = BitVec.ofNat 64 (n+1) := by cases op <;> exact loop.counter
  cases n with
  | zero =>
    have nz : 0 < (rcx.read start).toNat := by omega
    have endIndex : t = nextStates (max (rcx.read start).toNat 1) start := by
      rw [Nat.max_eq_left nz,←count]
      exact next.index
    have clear : t.Repeat_String_Operation = false := by simp [next.again,repIterFlag,counter]
    have readyK := next.linuxReady.ready (next.sameRepeat ▸ clear)
    have readyR := next.ramReady.ready clear
    refine ⟨t,u,next.bare,next.ordinary,next.cpu,fun _ _ => readyK,⟨_,found,.inr held⟩,next.frame,?_⟩
    intro inside
    obtain h | ⟨c⟩ := rejoin endIndex next.sameFlags
    · exact False.elim (inside h)
    · exact .regular machine readyR readyK (Classical.choice c)
  | succ n =>
    have within : n+2 < 2^64 := by have := (rcx.read start).isLt; omega
    have minus : rcx.read r - 1 ≠ 0 := by
      intro eq
      have one : rcx.read r = 1 := by bv_omega
      have val := congrArg BitVec.toNat (counter.symm.trans one)
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt within] at val
      change n + 2 = 1 at val
      omega
    have target : t.RIP = pc := by
      have rip : t.RIP = (op.effect pc r).rip := next.raw.rip
      cases op <;> apply rip.trans <;> exact ite_eq_right minus
    have away : t.RIP ≠ a.boundary.rip := by
      intro same
      exact site_ne_continuation a.call (repeat_sites site)
        ((congrArg BitVec.toNat (target.symm.trans same)).trans a.returnPC)
    refine ⟨t,u,next.bare,next.ordinary,next.cpu,fun h _ => False.elim (away h),
      ⟨_,found,.inr held⟩,next.frame,fun _ => .repeating machine ?_⟩
    exact ⟨op,pc,site,start,small,guard,supported,bound,flags,rejoin,j+1,n,by omega,next.index,target,
      op.next_loop (unitStringStride 0) loop next.bare,next.position,next.sameFlags,next.linuxReady⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
