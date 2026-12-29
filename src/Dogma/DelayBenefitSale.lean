import Dogma.DelayBenefitHistory


set_option autoImplicit false
namespace Dogma.Personal.Transfer.HistoryBenefits.Delay

def restate (b : Collateral.Case) (f : Redress.Fault.File) :=
  {f with breach:={f.breach with debt:=b.payment.primary.b}}

def charge (h : Wire) (w : Routes.Tape.Balance) (s : Share) (f : Redress.Fault.File) :=
  let b := book h w
  if s.delay.isSome && decide (f.breach.debt≠h.debt.principal) then none
  else assess s (restate b f) b

def Charge (h : Wire) (w : Routes.Tape.Balance) (s : Share) (f : Redress.Fault.File)
    (n : Nat) :=
  (s.delay.isSome=true → f.breach.debt=h.debt.principal) ∧
    Accrued s (restate (book h w) f) (book h w) n

theorem charge_iff (h w s f n) : charge h w s f=some n ↔ Charge h w s f n := by
  unfold charge Charge
  rw [← assess_iff]
  by_cases d : f.breach.debt=h.debt.principal
  · simp [d]
  cases e : s.delay.isSome <;> simp [e,d]

theorem actuallyCharged (h w s f n) (ok : charge h w s f=some n) (nz : 0<n) :
    f.breach.debt=h.debt.principal ∧ f.breach.kind=.missing ∧
    s.right.date.earlier f.breach.event=true ∧
    s.right.terms.due.earlier f.breach.event=true ∧
    f.breach.event.through h.cut=true ∧
    ∃ v, s.delay=some v ∧ responsibility (incident s f) h.cut=.yes ∧
      n=v.tariff.dailyBps*s.right.successor.units := by
  obtain ⟨d,a⟩ := (charge_iff ..).mp ok
  cases k : s.delay with
  | none =>
    simp [Accrued,k] at a
    omega
  | some v =>
    rw [Accrued,k] at a
    obtain ⟨⟨_,b,u,x,q⟩,_,_,(⟨m,g⟩|⟨_,g⟩)⟩ := a
    · exact ⟨d (by simp [k]),b,x,u,q,v,rfl,m,g⟩
    omega

theorem distributions {h xs m w s} (a : take h xs m=some (w,s)) (g : Market)
    (r : Collateral.Sale) :
    r ∈ Collateral.quotes (book h w) g.scope .allClaims g.proceeds ↔
      g.lien.provider≠h.cover.guaranty.surety ∧ g.lien.provider≠h.debt.principal.creditor ∧
      Collateral.Covered s.right g.scope r.interest ∧
      Collateral.Feasible .allClaims s.right g.proceeds r := by
  have title := (shift_iff ..).mpr ((take_iff ..).mp a).2.2.1
  have grant : Collateral.clause (book h w) .security=some true := by rfl
  rw [Collateral.quoted]
  simp only [title,Option.some.injEq,exists_eq_left',grant,true_and,Collateral.other_iff,and_assoc]
  rfl

def calculate (h : Wire) (xs : Earlier) (m : Material) (f : Redress.Fault.File) (g : Market) :=
  match take h xs m with
  | none => []
  | some (w,s) =>
    match charge h w s f with
    | none => []
    | some n =>
      (Collateral.quotes (book h w) g.scope .allClaims g.proceeds).map fun r =>
        (w,Report.mk s r n (available s.right.held g.cashScaled n)
          (available (s.right.held-r.toOld) g.cashScaled n))

def Final (h : Wire) (xs : Earlier) (m : Material) (f : Redress.Fault.File)
    (g : Market) (w : Routes.Tape.Balance) (y : Report) :=
  Taken h xs m w y.share ∧ Charge h w y.share f y.accrued ∧
  g.lien.provider≠h.cover.guaranty.surety ∧ g.lien.provider≠h.debt.principal.creditor ∧
  Collateral.Covered y.share.right g.scope y.sale.interest ∧
  Collateral.Feasible .allClaims y.share.right g.proceeds y.sale ∧
  Maximum y.share.right.held g.cashScaled y.accrued y.before ∧
  Maximum (y.share.right.held-y.sale.toOld) g.cashScaled y.accrued y.after

theorem calculate_iff (h xs m f g w y) : (w,y) ∈ calculate h xs m f g ↔ Final h xs m f g w y := by
  unfold Final
  rw [←take_iff,←charge_iff,←maximum_iff,←maximum_iff]
  constructor
  · intro u
    unfold calculate at u
    split at u
    · cases u
    · next t s a =>
      split at u
      · cases u
      · next n e =>
        obtain ⟨r,q,eq⟩ := List.mem_map.mp u
        cases eq
        obtain ⟨p,d,l,k⟩ := (distributions a g r).mp q
        exact ⟨a,e,p,d,l,k,rfl,rfl⟩
  · rintro ⟨a,e,p,d,l,k,i,j⟩
    simp only [calculate,a,e]
    refine List.mem_map.mpr ⟨y.sale,(distributions a g y.sale).mpr ⟨p,d,l,k⟩,?_⟩
    dsimp only
    rw [i,j]

end Dogma.Personal.Transfer.HistoryBenefits.Delay
