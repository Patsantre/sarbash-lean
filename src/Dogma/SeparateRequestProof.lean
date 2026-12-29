import Dogma.SeparateRequest
set_option autoImplicit false
namespace Dogma.RetryPaper.Readiness.SeparateRequest

def debtor (v : Reading) (f : File) (xs : Log) (u : Moment) (i : Nat) :=
  (decide (i < f.debt.units) && (decide (f.paid.what.units ≤ i) || u.earlier f.paid.time)) &&
    f.due.earlier u && !protects v f xs u i

theorem debtor_iff (v f xs u i) :
    debtor v f xs u i = true ↔ Due f i u ∧ ¬Protected v f xs u i := by
  simp only [debtor,Due,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    decide_eq_true_eq,Ne,protects_iff]

def evaluate (v : Reading) (s : Story) (xs : Log) (u : Moment) (i : Nat) : Option Result :=
  if resolved v s.file u && isolated v s.file xs u then
    (read s u i).map fun z =>
      {z with creditorLate:=protects v s.file xs u i,debtorLate:=debtor v s.file xs u i}
  else none

def Checks (v : Reading) (s : Story) (xs : Log) (u : Moment) (i : Nat) (z : Result) :=
  Admissible s.file ∧ s.file.paid.time.through u = true ∧ u.through s.file.cut = true ∧
  (Clear v s.file u ∧ Ordered v s.file xs u) ∧
  z.money = account s.file u ∧ z.exposed = risk s.file u ∧ z.originalHeld = retained s.file u ∧
  z.received = arrivals s u ∧ z.overclaims = repeated s u ∧
  (z.creditorLate = true ↔ Protected v s.file xs u i) ∧
  (z.debtorLate = true ↔ Due s.file i u ∧ ¬ Protected v s.file xs u i)

theorem evaluate_iff (v s xs u i z) :
    evaluate v s xs u i = some z ↔ Checks v s xs u i z := by
  have guard : (resolved v s.file u && isolated v s.file xs u) = true ↔
      Clear v s.file u ∧ Ordered v s.file xs u := by
    simp only [Bool.and_eq_true,resolved_iff,isolated_iff]
  unfold evaluate Checks
  split
  · rename_i h
    have ord := guard.mp h
    constructor
    · intro w
      cases e : read s u i with
      | none => rw [e] at w; contradiction
      | some y =>
        obtain ⟨a,b,c,rfl⟩ := (read_iff ..).mp e
        simp only [e,Option.map,Option.some.injEq] at w
        subst z
        exact ⟨a,b,c,ord,rfl,rfl,rfl,rfl,rfl,protects_iff ..,debtor_iff ..⟩
    · rintro ⟨a,b,c,_,m,n,o,p,q,r,t⟩
      rw [(read_iff s u i _).mpr ⟨a,b,c,rfl⟩]
      rw [← protects_iff] at r
      rw [← debtor_iff] at t
      have r' := (Bool.eq_iff_iff ..).mpr r
      have t' := (Bool.eq_iff_iff ..).mpr t
      cases z
      simp only at m n o p q r' t'
      simp [m,n,o,p,q,r',t']
  · rename_i h
    simp [mt guard.mpr h]

theorem serial_iff (s xs u i z) :
    Checks .serial s xs u i z ↔ Readiness.Findings s xs u i z := by
  simp only [Checks,Readiness.Findings,Clear,Ordered,Readiness.Ordered,Protected,Shielded,
    original,true_or,true_and]

theorem legacy (s xs u i) :
    evaluate .serial s xs u i = Readiness.inspect s xs u i := by
  have e (z) : evaluate .serial s xs u i = some z ↔ Readiness.inspect s xs u i = some z := by
    rw [evaluate_iff,serial_iff,Readiness.inspect_iff]
  cases h : evaluate .serial s xs u i with
  | some z => exact ((e z).mp h).symm
  | none =>
    cases q : Readiness.inspect s xs u i with
    | none => rfl
    | some z => have a := (e _).mpr q; rw [h] at a;cases a


theorem separated {v s xs u i z} (h : evaluate v s xs u i = some z) :
    z.money = account s.file u ∧ z.exposed = risk s.file u ∧
    z.originalHeld = retained s.file u ∧
    (z.creditorLate = true → z.debtorLate = false) := by
  obtain ⟨_,_,_,_,m,r,t,_,_,c,d⟩ := (evaluate_iff ..).mp h
  exact ⟨m,r,t,fun k => Bool.eq_false_iff.mpr fun a => (d.mp a).2 (c.mp k)⟩

theorem precise {v s xs u i z} (h : evaluate v s xs u i = some z) :
    z.creditorLate = true ↔ ∃ e ∈ pairs s.file, Eligible s.file e u ∧
      Identifies v s.file e ∧ Within s.file e i ∧ Pending s.file xs e u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,c,_⟩ := (evaluate_iff ..).mp h
  simpa only [Protected,Relevant,and_assoc] using c

end Dogma.RetryPaper.Readiness.SeparateRequest
