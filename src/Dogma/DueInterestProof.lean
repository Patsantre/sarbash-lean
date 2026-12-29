import Dogma.DueInterest
set_option autoImplicit false
namespace Dogma.Cession.MovedAccrual.DueInterest
open InterestShare



def title (x : Loan) (z : Panel) := do
  let u ← Mail.review x.file.original x.file.box x.file.move.date x.file.earlier
  Bundle.checked true u.current (event x) x.file.move.date true .together (stock x z)

theorem title_iff (x z b ys) : title x z = some (b,ys) ↔ Passed x z b ys := by
  simp only [title,Option.bind_eq_bind,Option.bind_eq_some,Passed]

def evaluate (v : Reading) (x : Loan) (h : Hearing) (t : Moment) : Option Result := do
  let z ← compute v x h x.file.move.date
  let p ← compute v x h t
  let (b,ys) ← title x z
  return ⟨z,p,b,ys⟩

def Outcome (v : Reading) (x : Loan) (h : Hearing) (t : Moment) (r : Result) :=
  Valid v x h x.file.move.date r.transfer ∧ Valid v x h t r.period ∧
    Passed x r.transfer r.acquired r.companions

theorem evaluate_iff (v x h t r) : evaluate v x h t = some r ↔ Outcome v x h t r := by
  cases r with
  | mk a p b ys =>
    simp only [evaluate,bind,Option.bind_eq_some,compute_iff,pure,Option.some.injEq,
      Result.mk.injEq,Outcome]
    constructor
    · rintro ⟨_,u,_,j,⟨c,z⟩,e,rfl,rfl,rfl,rfl⟩
      exact ⟨u,j,(title_iff ..).mp e⟩
    rintro ⟨u,j,d⟩
    exact ⟨_,u,_,j,(b,ys),(title_iff ..).mpr d,rfl,rfl,rfl,rfl⟩

theorem preserved {v x h t} (a : ¬ Boundary v x h x.file.move.date)
    (b : ¬ Boundary v x h t) :
    evaluate v x h t = MovedAccrual.evaluate x h t := by
  have e (r) : evaluate v x h t = some r ↔ MovedAccrual.evaluate x h t = some r := by
    simp [evaluate_iff,MovedAccrual.evaluate_iff,Allowed,Outcome,Valid,a,b]
  cases p : evaluate v x h t with
  | some r => exact ((e r).mp p).symm
  | none =>
    cases q : MovedAccrual.evaluate x h t with
    | none => rfl
    | some r => have z := (e _).mpr q;rw [p] at z;cases z

theorem legacy (x h t) : evaluate .afterDue x h t = MovedAccrual.evaluate x h t :=
  preserved (by simp [Boundary]) (by simp [Boundary])

theorem outside {x : Loan} (h t) (a : x.file.original.terms.due ≠ x.file.move.date)
    (b : x.file.original.terms.due ≠ t) :
    evaluate .includingDue x h t = MovedAccrual.evaluate x h t :=
  preserved (fun k => a k.2.1) (fun k => b k.2.1)

theorem basisTotal (m l n) : (basis m l n).total = n := by
  unfold basis
  split <;> simp [Pair.total]

theorem freeAt {v x h t z} (e : Valid v x h t z) (c : Boundary v x h t) :
    z.useFee.units = 0 ∧ z.sanction.units = 0 ∧ z.cover.units = 0 ∧
    z.account.elapsed = 0 ∧ z.account.excluded.total = 0 ∧
    z.account.exempted.total = z.account.thenBase.total ∧
    (0 < z.account.objection.total ↔ 0 < z.account.thenBase.total ∧
      CanPlead x.file z.account.share (clauses x) (question h t .interest) .sold) := by
  rcases e with ⟨_,_,_,a,_,_,rfl⟩|⟨no,_⟩
  · refine ⟨rfl,rfl,rfl,rfl,rfl,basisTotal ..,?_⟩
    change (0 < (if accepted x h t a then basis _ _ a.thenBase.total else Pair.mk 0 0).total ↔
      0 < a.thenBase.total ∧ CanPlead x.file a.share _ _ _)
    rw [←mayPlead_iff]
    unfold accepted
    split
    · next k => rw [basisTotal,k];simp
    next k => simp [k,Pair.total]
  exact False.elim (no c)

theorem conservation {v x h t z} (e : Valid v x h t z) :
    z.account.thenBase.total + z.account.thenBase.paid = x.file.original.b.units ∧
    z.account.now.total + z.account.now.paid = x.file.original.b.units := by
  rcases e with ⟨_,_,_,a,j,_,rfl⟩|⟨_,s⟩
  · exact ⟨conserve _ _ _ _ j.2.2.1,conserve _ _ _ _ j.2.2.2.1⟩
  exact ⟨s.balances.1,s.balances.2.1⟩



theorem divergence {v x h t z p} (a : Valid v x h t z) (c : Boundary v x h t)
    (u : Slice x h t p) (pos : 0 < p.account.thenBase.total) :
    z.useFee.units = 0 ∧ 0 < p.useFee.units ∧ z ≠ p := by
  have f := (freeAt a c).1
  have d := u.thresholds.1.mpr ⟨pos,(timely c).1⟩
  exact ⟨f,d,by rintro rfl;omega⟩

end Dogma.Cession.MovedAccrual.DueInterest
