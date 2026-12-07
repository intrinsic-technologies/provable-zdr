import ProvableZdr.Llama2c.Musl.Stdio.WriterDirection

namespace ProvableZdr.Llama2c.Calls.FileDirection
open LinuxUserProofs.VM

/-- Select B's public FILE contract or its direction-preserving return
    contract. Both have exactly the same inputs and terminal alternatives. -/
def spec (directed : Bool) (core : CallsSpec true) (caller : core.Ctx → Call) : CallsSpec true :=
  {core with post := if directed then (Musl.Stdio.withDirection core caller).post else core.post}

theorem post {directed core caller a o rs} (h : (spec directed core caller).post a o rs) :
    core.post a o rs ∧ (directed=true → o.values[22]=(caller a).args[22]) := by
  cases directed with
  | false => exact ⟨h,fun flag => nomatch flag⟩
  | true => exact ⟨h.1,fun _ => h.2⟩

end ProvableZdr.Llama2c.Calls.FileDirection
