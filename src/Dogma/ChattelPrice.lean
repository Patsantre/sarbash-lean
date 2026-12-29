import Dogma.ChattelTrials
import Dogma.BatchCourt
set_option autoImplicit false
namespace Dogma.Redress.Chattel.Price
open Exchange



inductive When where | filing | judgment deriving DecidableEq, Repr
structure Sale where
  x : Claim
  price : Bond
  currency : Key
  rule : Batch.Rule
  deriving DecidableEq, Repr

def terms (s : Sale) : Batch.Order :=
  ⟨⟨s.x.debt,false,true,false,[]⟩,s.price,true,s.price.units,.calendar,s.x.due,{},[],false,[]⟩

def date (m : When) (f : File) (u : Moment) : Moment :=
  match m with | .filing => u | .judgment => f.cut

inductive Answer where
  | noOrder | delivered | blocked | grant (why : Why)
  deriving DecidableEq, Repr




def aligned (f : File) (s : Sale) (es : Batch.Entries) :=
  dates f s.x && s.x.debt.debtor==f.debtor && s.x.thing==f.thing &&
  s.x.debt.object==Object.thing f.thing && s.x.individual && s.x.debt.units==1 &&
  (Batch.seen es f.cut).all fun e => s.x.high.through e.time

def Origin (f : File) (s : Sale) (es : Batch.Entries) :=
  dates f s.x=true ∧ s.x.debt.debtor=f.debtor ∧ s.x.thing=f.thing ∧
  s.x.debt.object=.thing f.thing ∧ s.x.individual=true ∧ s.x.debt.units=1 ∧
  ∀ e ∈ es, e.time.through f.cut=true → s.x.high.through e.time=true

theorem aligned_iff (f s es) : aligned f s es=true ↔ Origin f s es := by
  simp [aligned,Origin,Batch.seen,List.all_eq_true,List.mem_filter,and_assoc]

def hear (m : When) (v : Control) (f : File) (s : Sale) (h : Holding) (r : Request)
    (es : Batch.Entries) : Option Answer := do
  if !aligned f s es then return ← none
  let u ← s.x.filed
  if s.price.object != Object.money s.currency then return ← none
  let z ← Batch.totals (terms s) es f.cut
  if z.taken != 0 then return .delivered
  let t := date m f u
  let p ← Batch.totals (terms s) es t
  match order v .pending f [s.x] s.x h r with
  | none => return .noOrder
  | some w =>
    if Batch.filterClaim .accepted (terms s) .buyer s.rule es p t {} 1
    then return .grant w else return .blocked

def Permit (s : Sale) (p : Batch.Totals) :=
  (s.rule.special=some true ∨ s.rule.special=none ∧ s.rule.agreed=some true) ∨
  (p.taken+1)*s.price.units ≤ p.paid

theorem filter (s es p t) :
    Batch.filterClaim .accepted (terms s) .buyer s.rule es p t {} 1=true ↔ Permit s p := by
  simp [Batch.basis,Batch.PairedRelief,Batch.sufficient,Batch.author,Permit,terms]

def Facts (m v f) (s : Sale) (h r es w) :=
  Origin f s es ∧ ∃ u, s.x.filed=some u ∧ s.price.object=.money s.currency ∧
    (∃ n, Batch.Compatible (terms s) es f.cut ∧ Received s.x.debt f.cut es 0 ∧
      Received s.price f.cut es n) ∧
    (∃ p : Batch.Totals, Batch.Compatible (terms s) es (date m f u) ∧
      Received s.x.debt (date m f u) es p.taken ∧ Received s.price (date m f u) es p.paid ∧
      Permit s p) ∧ order v .pending f [s.x] s.x h r=some w

theorem grant_iff (m v f s h r es w) :
    hear m v f s h r es=some (.grant w) ↔ Facts m v f s h r es w := by
  have endAt (t) : (∃ n, Batch.Compatible (terms s) es t ∧ Received s.x.debt t es 0 ∧
      Received s.price t es n) ↔ ∃ n, Batch.totals (terms s) es t=some ⟨0,n⟩ := by
    simp [Batch.totals_iff,terms,Batch.Order.lot]
  have paid (t) : (∃ p : Batch.Totals, Batch.Compatible (terms s) es t ∧
      Received s.x.debt t es p.taken ∧ Received s.price t es p.paid ∧ Permit s p) ↔
      ∃ p, Batch.totals (terms s) es t=some p ∧ Permit s p := by
    simp [Batch.totals_iff,terms,Batch.Order.lot,and_assoc]
  unfold Facts
  simp only [endAt,paid,← aligned_iff]
  by_cases orig : aligned f s es=true
  case neg => simp [hear,orig]
  simp only [orig,true_and]
  cases a : s.x.filed with
  | none => simp [hear,orig,a]
  | some u =>
    by_cases b : s.price.object=.money s.currency
    · cases c : Batch.totals (terms s) es f.cut with
      | none => simp [hear,orig,a,b,c]
      | some z =>
        rcases z with ⟨k,n⟩
        cases k with
        | succ k => simp [hear,orig,a,b,c]
        | zero =>
          cases d : Batch.totals (terms s) es (date m f u) with
          | none => simp [hear,orig,a,b,c,d]
          | some p =>
            cases e : order v .pending f [s.x] s.x h r with
            | none => simp [hear,orig,a,b,c,d,e]
            | some i =>
              cases g : Batch.filterClaim .accepted (terms s) .buyer s.rule es p (date m f u) {} 1 <;>
                simp [hear,orig,a,b,c,d,e,g,← filter s es p (date m f u)]
    · simp [hear,orig,a,b]

end Dogma.Redress.Chattel.Price
