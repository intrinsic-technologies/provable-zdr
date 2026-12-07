import ProvableZdr.Llama2c.Main.Argv.Run

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs

def initialRanges (c : Call) : List Range :=
  [(c.rsp-8,8),(c.rsp-16,8),(c.rsp-24,8),(c.rsp-32,8),(c.rsp-40,8),(c.rsp-48,8),
   (sp c+40,8),(sp c,4),(sp c+32,8),(sp c+8,8),(sp c+24,8),(sp c+4,4),(sp c+16,8)]

/-- In program order, including every hardware return word written by strlen,
    atoi and atof. All ranges are relative to the original caller's stack. -/
def ranges (c : Call) : Nat → List Range
  | 0 => initialRanges c
  | i+1 => ranges c i ++ [(sp c-8,8)] ++ (if h : i<5 then effects (flag ⟨i,h⟩) (sp c) else [])

private theorem frontFrame (c : Call) : KeptBytes c.mem (initialStore c) (initialRanges c) := by
  have r15 := KeptBytes.store c.mem (c.rsp-8) (word c.args 15)
  have r14 := r15.trans (KeptBytes.store _ (c.rsp-16) (word c.args 14))
  have r13 := r14.trans (KeptBytes.store _ (c.rsp-24) (word c.args 13))
  have r12 := r13.trans (KeptBytes.store _ (c.rsp-32) (word c.args 12))
  have rbp := r12.trans (KeptBytes.store _ (c.rsp-40) (word c.args 5))
  have rbx := rbp.trans (KeptBytes.store _ (c.rsp-48) (word c.args 3))
  have file := rbx.trans (KeptBytes.store _ (sp c+40) (memLoad (saves c) (base c+8) 64))
  have top := file.trans (KeptBytes.store _ (sp c) (0x3f666666 : BitVec 32))
  have user := top.trans (KeptBytes.store _ (sp c+32) (0 : BitVec 64))
  have mode := user.trans (KeptBytes.store _ (sp c+8) (0x4130ed : BitVec 64))
  have system := mode.trans (KeptBytes.store _ (sp c+24) (0 : BitVec 64))
  have temp := system.trans (KeptBytes.store _ (sp c+4) (0x3f800000 : BitVec 32))
  exact temp.trans (KeptBytes.store _ (sp c+16) (0x4130f6 : BitVec 64))

theorem Written.frame {f v m n} (h : Written f v m n) : KeptBytes m n (effects f (word v 4)) := by
  cases f with
  | temperature => exact h.2.1
  | tokenizer | mode | seed | steps => rw [show n=_ from h]; exact KeptBytes.store ..

theorem Writes.frame {c i m} (h : Writes c i m) : KeptBytes c.mem m (ranges c i) := by
  induction h with
  | start => exact frontFrame c
  | @handle j m n v _ cursor written prior =>
    have update := written.frame
    rw [cursor.stack] at update
    simp only [ranges,dite_eq_left j.isLt]
    exact (prior.trans (KeptBytes.store m (sp c-8) lenPC)).trans update

private theorem keepTemperature {c : Call} (e : Entry c) {m : KernelData} (hs : Memory.space m=Memory.space c.mem)
    (pc : BitVec 64) : memLoad (memStore m (sp c-8) pc) (sp c+4) 32=memLoad m (sp c+4) 32 := by
  have same := e.frame.skip0 (a:=12) (r:=32) pc hs (by decide)
  have atTemp : sp c-8+BitVec.ofNat 64 12=sp c+4 := by bv_omega
  rwa [atTemp] at same

/-- The seed and step-count calls reuse the slot below RSP. Their pushes
    preserve the positive zero that atof stored in the sampler option. -/
theorem Writes.temperature {c i m} (h : Writes c i m) (e : Entry c) (late : 3≤i) :
    memLoad m (sp c+4) 32=0 := by
  induction h with
  | start => omega
  | @handle j m n v prior cur written ih =>
    have cases_ : j=2 ∨ j=3 ∨ j=4 :=
      (show ∀ k : Fin 5, 3≤k.val+1 → k=2 ∨ k=3 ∨ k=4 by decide +kernel) j late
    rcases cases_ with rfl|rfl|rfl
    · have zero := written.1
      rwa [cur.stack] at zero
    all_goals
      change n=memStore (pushed (sp c) m) (word v 4-8) _ at written
      rw [written,cur.stack,keepTemperature e (by simpa only [pushed,space_memStore] using prior.frame.space)]
      exact (keepTemperature e prior.frame.space lenPC).trans (ih (by decide))

end ProvableZdr.Llama2c.Main.Argv
