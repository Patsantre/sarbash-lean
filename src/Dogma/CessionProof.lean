import Dogma.StatutoryTitle




set_option autoImplicit false
namespace Dogma.Cession.Ban.Proof

inductive Fact where | knew | should
  deriving Repr, DecidableEq

structure Record where
  what : Fact
  transfer : Move
  subject : Person
  whenKnown : Moment
  shown : Moment
  deriving Repr, DecidableEq

def relevant (m : Move) (t : Moment) (k : Fact) (x : Record) :=
  x.what == k && x.transfer == m && x.subject == m.next &&
    x.whenKnown.through m.date && x.whenKnown.through x.shown && x.shown.through t

def basis (m : Move) (t : Moment) (xs : List Record) : Knowledge :=
  ⟨xs.any (relevant m t .knew),xs.any (relevant m t .should)⟩

def Shown (m : Move) (t : Moment) (xs : List Record) (k : Fact) :=
  ∃ x ∈ xs, x.what=k ∧ x.transfer=m ∧ x.subject=m.next ∧
    x.whenKnown.through m.date=true ∧ x.whenKnown.through x.shown=true ∧ x.shown.through t=true

theorem proof_iff (m t xs k) : xs.any (relevant m t k)=true ↔ Shown m t xs k := by
  simp [Shown,List.any_eq_true,relevant,and_assoc]

def untilDecision (m : Move) (t : Moment) (s : Option Litigation) :=
  match s with
  | some a => if upheld m t a then a.upheld.getD t else t
  | none => t

theorem cutoff (m t a) (h : upheld m t a=true) :
    ∃ k, a.upheld=some k ∧ k.through t=true ∧ untilDecision m t (some a)=k := by
  obtain ⟨_,_,_,_,k,e,_,w⟩ := (decided_iff ..).mp h
  exact ⟨k,e,w,by simp [untilDecision,h,e]⟩

def file (m : Move) (t : Moment) (s : Option Litigation) (xs : List Record) : Situation :=
  {ban:=true,release:=false,prepaidShort:=0,action:=s,knowledge:=basis m (untilDecision m t s) xs}

def caseFor (m : Move) (c : Bargain) : Event := ⟨m,.agreement c,some m.date⟩

def supports (v : Reading) (r : Right) (m t s xs) :=
  (assess v .listed r m t (file m t s xs)).ground

theorem supports_iff (v r m t s xs) :
    supports v r m t s xs=true ↔
    inspect r m t=.pass ∧ (Foreign.cashBond r.b=false ∨ v=.isolated) ∧
      (Shown m (untilDecision m t s) xs .knew ∨
       v≠.actualOnly ∧ Shown m (untilDecision m t s) xs .should) := by
  simp [supports,assess,contest_iff,breach,file,forced,basis,proof_iff,Shown,relevant,and_assoc]

inductive Result where
  | incomplete
  | incompatible
  | reviewed (x : Report)
  deriving Repr, DecidableEq

def consider (v : Reading) (r : Right) (m : Move) (c : Bargain)
    (t : Moment) (s : Option Litigation) (xs : List Record) :=
  let b := file m t s xs
  if confirmed r (caseFor m c) t b && decide (c.quantity ≤ r.b.units) then
    let z := assess v .listed r m t b
    if s.any (upheld m t) && !z.ground then Result.incompatible else Result.reviewed z
  else .incomplete

theorem review_iff (v r m c t s xs z) :
    consider v r m c t s xs=.reviewed z ↔
      confirmed r (caseFor m c) t (file m t s xs)=true ∧ c.quantity ≤ r.b.units ∧
      (s.any (upheld m t)=true → supports v r m t s xs=true) ∧
      z=assess v .listed r m t (file m t s xs) := by
  unfold consider supports
  dsimp only
  split
  · rename_i k
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp k
    simp only [a,of_decide_eq_true b,true_and]
    cases s.any (upheld m t) <;> cases g : (assess v .listed r m t (file m t s xs)).ground <;>
      simp [g,eq_comm]
  · rename_i k
    simp [Bool.and_eq_true] at k
    simp; intro h b;exact (Nat.not_le.mpr (k h) b).elim

theorem victory (v r m c t s xs z)
    (ok : consider v r m c t s xs=.reviewed z) (won : z.defeated=true) :
    ∃ a d, s=some a ∧ upheld m t a=true ∧ a.upheld=some d ∧ d.through t=true ∧
      (Shown m d xs .knew ∨ (v≠.actualOnly ∧ Shown m d xs .should)) := by
  obtain ⟨_,_,required,rfl⟩ := (review_iff ..).mp ok
  obtain ⟨_,_,_,_,a,h,k⟩ := (defeat ..).mp won
  change s=some a at h
  subst s
  obtain ⟨d,p,q,w⟩ := cutoff m t a k
  have b := ((supports_iff ..).mp (required (by simp [Option.any,k]))).2.2
  rw [w] at b
  exact ⟨a,d,rfl,k,p,q,b⟩

theorem cash (r m c t s xs z) (ok : consider .systematic r m c t s xs=.reviewed z)
    (isMoney : Foreign.cashBond r.b=true) :
    z.ground=false ∧ z.defeated=false ∧ z.terminateOnClause=some false ∧ z.liabilityPreserved=true := by
  obtain ⟨h,_,_,rfl⟩ := (review_iff ..).mp ok
  have w := money .listed r m t (file m t s xs) isMoney
  refine ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.mpr ⟨?_,by rfl⟩⟩
  simp only [confirmed,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.2

theorem cashTitle (r m c t s xs z) (ok : consider .systematic r m c t s xs=.reviewed z)
    (isMoney : Foreign.cashBond r.b=true) :
    outcome .systematic .listed r (caseFor m c) t (file m t s xs) true =
      some (splitAt r m c.quantity) := by
  have ex := cash r m c t s xs z ok isMoney
  obtain ⟨h,n,_,e⟩ := (review_iff ..).mp ok
  subst z
  simp only [confirmed,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,d⟩,p⟩,b⟩,u⟩ := h
  have a : (file m t s xs).sale = procedure (caseFor m c).cause := rfl
  change inspect r m t=.pass at p
  simp only [caseFor,count,Nat.min_eq_right n] at d b u
  simp only [outcome,a,reviewBasis,caseFor,transaction,if_true,Treatment.defeated,ex.2.1]
  simp [change,d,p,b,count,Nat.min_eq_right n,u]

end Dogma.Cession.Ban.Proof
