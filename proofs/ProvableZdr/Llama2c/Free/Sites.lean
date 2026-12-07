import ProvableZdr.Llama2c.Free.Prefix

namespace ProvableZdr.Llama2c.Free
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
set_option maxHeartbeats 1200000

private theorem linkedState (i : Nat) (bound : i<15) :
    Img.place_free_run_state.pc Img.Fn.free_run_state.code (2*i+4)=Owner.state.pc i := by
  have which : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem linkedTransformer (i : Nat) (bound : i<9) :
    Img.place_free_transformer.pc Img.Fn.free_transformer.code (2*i+4)=Owner.transformer.pc i := by
  have which : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

local macro "free_site" m:ident v:ident room:ident k:term "," i:num "," off:num "," ev:ident "," pc:term : tactic => `(tactic|
  (have ret := $pc
   have read : Readable $m (Value.get 64 $v[if $i=0 then 7 else 3]+$off) 8 := ($room).read
   have push : Writable Img.image.code $m (if $i=0 then Value.get 64 $v[4]-16 else Value.get 64 $v[4]-8) 8 := ($room).push
   try have save : Writable Img.image.code $m (Value.get 64 $v[4]-8) 8 := ($room).save (by decide)
   simp (config := { decide := true }) only [↓reduceIte,BitVec.add_zero] at read push
   try have read0 : Readable $m (Value.get 64 $v[7]) 8 := (show Value.get 64 $v[7]+(0:BitVec 64)=Value.get 64 $v[7] from BitVec.add_zero _) ▸ read
   unfold Enters Owner.block
   rw [Thread.blockStep_enter (Owner.lookup $k)]
   erw [($ev)]
   dsimp only
   try simp only [writable_memStore_iff,readable_memStore_iff]
   first
     | erw [ite_eq_left save,ite_eq_left read0,ite_eq_left push]
     | erw [ite_eq_left save,ite_eq_left read,ite_eq_left push]
     | erw [ite_eq_left read,ite_eq_left push]
   simp only [Thread.transfer_call_fn]
   erw [ret]
   refine ⟨?_,?step,?_⟩
   case step => rfl
   constructor <;> first | rfl | program_kept_but | (simp [Owner.addr,Owner.offset,object,saved,pushSP,word])))

private theorem stateSites (i : Nat) (valid : i<15) (v : Regs) (m : KernelData) (s : Frames)
    (room : Room .state i v m) : Enters .state i v m s := by
  have which : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · free_site m v room Owner.state, 0, 0, Img.Fn.free_run_state.b0_eval, linkedState 0 (by decide)
  · free_site m v room Owner.state, 1, 8, Img.Fn.free_run_state.b1_eval, linkedState 1 (by decide)
  · free_site m v room Owner.state, 2, 16, Img.Fn.free_run_state.b2_eval, linkedState 2 (by decide)
  · free_site m v room Owner.state, 3, 24, Img.Fn.free_run_state.b3_eval, linkedState 3 (by decide)
  · free_site m v room Owner.state, 4, 32, Img.Fn.free_run_state.b4_eval, linkedState 4 (by decide)
  · free_site m v room Owner.state, 5, 40, Img.Fn.free_run_state.b5_eval, linkedState 5 (by decide)
  · free_site m v room Owner.state, 6, 48, Img.Fn.free_run_state.b6_eval, linkedState 6 (by decide)
  · free_site m v room Owner.state, 7, 56, Img.Fn.free_run_state.b7_eval, linkedState 7 (by decide)
  · free_site m v room Owner.state, 8, 64, Img.Fn.free_run_state.b8_eval, linkedState 8 (by decide)
  · free_site m v room Owner.state, 9, 72, Img.Fn.free_run_state.b9_eval, linkedState 9 (by decide)
  · free_site m v room Owner.state, 10, 80, Img.Fn.free_run_state.b10_eval, linkedState 10 (by decide)
  · free_site m v room Owner.state, 11, 88, Img.Fn.free_run_state.b11_eval, linkedState 11 (by decide)
  · free_site m v room Owner.state, 12, 96, Img.Fn.free_run_state.b12_eval, linkedState 12 (by decide)
  · free_site m v room Owner.state, 13, 104, Img.Fn.free_run_state.b13_eval, linkedState 13 (by decide)
  · free_site m v room Owner.state, 14, 112, Img.Fn.free_run_state.b14_eval, linkedState 14 (by decide)

private theorem transformerSites (i : Nat) (valid : i<9) (v : Regs) (m : KernelData) (s : Frames)
    (room : Room .transformer i v m) : Enters .transformer i v m s := by
  have which : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · free_site m v room Owner.transformer, 0, 32, Img.Fn.free_transformer.b0_eval, linkedTransformer 0 (by decide)
  · free_site m v room Owner.transformer, 1, 40, Img.Fn.free_transformer.b1_eval, linkedTransformer 1 (by decide)
  · free_site m v room Owner.transformer, 2, 64, Img.Fn.free_transformer.b2_eval, linkedTransformer 2 (by decide)
  · free_site m v room Owner.transformer, 3, 72, Img.Fn.free_transformer.b3_eval, linkedTransformer 3 (by decide)
  · free_site m v room Owner.transformer, 4, 80, Img.Fn.free_transformer.b4_eval, linkedTransformer 4 (by decide)
  · free_site m v room Owner.transformer, 5, 88, Img.Fn.free_transformer.b5_eval, linkedTransformer 5 (by decide)
  · free_site m v room Owner.transformer, 6, 96, Img.Fn.free_transformer.b6_eval, linkedTransformer 6 (by decide)
  · free_site m v room Owner.transformer, 7, 104, Img.Fn.free_transformer.b7_eval, linkedTransformer 7 (by decide)
  · free_site m v room Owner.transformer, 8, 112, Img.Fn.free_transformer.b8_eval, linkedTransformer 8 (by decide)

/-- Both cleanup functions execute their ascending sequence of ordinary
    free calls, including the initial RBX save and hardware return pushes. -/
theorem enter (k : Owner) (i : Nat) (valid : i<k.calls) (v : Regs) (m : KernelData) (s : Frames)
    (room : Room k i v m) : Enters k i v m s := by
  cases k with
  | state => exact stateSites i valid v m s room
  | transformer => exact transformerSites i valid v m s room

end ProvableZdr.Llama2c.Free
