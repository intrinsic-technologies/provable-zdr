import P256.Proofs.Projective.Multiply.Machine.Basepoint.Prologue
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Prepared
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Table.FirstEntries
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Table.ThirdEntry
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Table.FourthEntry
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Table.FifthEntry
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Table.SixthEntry
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Table.SeventhEntry
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Table.EighthEntry

set_option autoImplicit false

namespace P256.Proofs.Projective.Multiply.Machine.Basepoint

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program ScalarFrame Table

theorem table_prepared_tracked [Bindings] {s t0 : RamState} {boundary : ReturnBoundary}
    {atState : Nat → RamState → Prop} {tick : Nat} (tracks : Tracking s boundary atState)
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (run0 : Advances boundary 7 s t0) (st0 : FrameState s t0 65 3352 1944) (rip0 : t0.RIP = 0x10e701)
    (saved0 : AgreesExcept (saveFrame s ++ [.flags]) s t0) (track0 : atState (tick+7) t0) :
    ∃ fuel u, Advances boundary fuel s u ∧ atState (tick+fuel) u ∧ Prepared s u boundary := by
  have facts0 : Facts s t0 [(.rsi, s.regValue .rsi), (.rdi, s.regValue .rdi)] [] := by
    refine ⟨⟨?_, ?_, trivial⟩, trivial⟩
    · exact saved0.read (n := 64) (r := 6) (by simp [saveFrame])
    · exact saved0.read (n := 64) (r := 7) (by simp [saveFrame])
  obtain ⟨n1, t1, run1, track1, st1, rip1, facts1⟩ := first_entries_tracked tracks track0 pre st0 rip0 facts0
  obtain ⟨n2, t2, run2, track2, st2, rip2, facts2⟩ := third_entry_tracked tracks track1 pre st1 rip1 facts1
  obtain ⟨n3, t3, run3, track3, st3, rip3, facts3⟩ := fourth_entry_tracked tracks track2 pre st2 rip2 facts2
  obtain ⟨n4, t4, run4, track4, st4, rip4, facts4⟩ := fifth_entry_tracked tracks track3 pre st3 rip3 facts3
  obtain ⟨n5, t5, run5, track5, st5, rip5, facts5⟩ := sixth_entry_tracked tracks track4 pre st4 rip4 facts4
  obtain ⟨n6, t6, run6, track6, st6, rip6, facts6⟩ := seventh_entry_tracked tracks track5 pre st5 rip5 facts5
  obtain ⟨n7, t7, run7, track7, st7, rip7, facts7⟩ := eighth_entry_tracked tracks track6 pre st6 rip6 facts6
  rcases facts7.regs with ⟨output, _, _, _, _, scalar, _⟩
  rcases facts7.points with ⟨_, _, p7, p6, p5, p4, p3, p2, p1, p0, _⟩
  let fuel := 7+n1+n2+n3+n4+n5+n6+n7
  have execution : Advances boundary fuel s t7 :=
    ((((((run0.trans run1).trans run2).trans run3).trans run4).trans run5).trans run6).trans run7
  refine ⟨fuel,t7,execution,by simpa only [fuel,Nat.add_assoc] using track7,
    st7,⟨fuel,execution⟩,rip7,output,scalar,?_⟩
  intro index
  rw [table_address]
  rcases index with ⟨i, hi⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7

theorem table_prepared [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352) :
    ∃ t, Prepared s t boundary := by
  obtain ⟨t,run,st,pc,_,saved⟩ := frame_entry pre
  obtain ⟨_,u,_,_,post⟩ := table_prepared_tracked (tick := 0) Tracking.raw pre run st pc saved trivial
  exact ⟨u,post⟩

end P256.Proofs.Projective.Multiply.Machine.Basepoint
