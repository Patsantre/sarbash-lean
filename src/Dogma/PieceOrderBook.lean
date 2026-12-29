import Dogma.PieceOrder
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Amount.PieceOrder
open Components MixedPayment

def debit (xs : List Lot) (p q : Nat) :=
  sub (atAmount xs (p+q)) (atAmount xs p)
def leaves (xs : List Lot) (p : Nat) :=
  sub (total xs) (atAmount xs p)

def Change (xs : List Lot) (p q : Nat) (z : Parts) :=
  ∃ before after, Funded xs p before ∧ Funded xs (p+q) after ∧ add before z=after

theorem restores (xs p q) : add (atAmount xs p) (debit xs p q)=atAmount xs (p+q) := by
  apply byLine
  intro i
  have k := monotone xs (Nat.le_add_right p q) i
  simp only [debit,addValue,subValue]
  omega

theorem change_iff (xs p q z) :
    Change xs p q z ↔ p+q≤size xs ∧ z=debit xs p q := by
  constructor
  · rintro ⟨a,b,x,y,c⟩
    obtain ⟨_,rfl⟩ := x.invert
    obtain ⟨h,rfl⟩ := y.invert
    refine ⟨h,byLine ?_⟩
    intro i
    have a := congrArg (fun r => value r i) c
    simp only [debit,subValue,addValue] at a ⊢
    omega
  · rintro ⟨h,rfl⟩
    exact ⟨_,_,fills xs p (by omega),fills _ _ h,restores ..⟩

theorem split (xs p q r) :
    add (debit xs p q) (debit xs (p+q) r)=debit xs p (q+r) := by
  apply byLine
  intro i
  have a := monotone xs (Nat.le_add_right p q) i
  have b := monotone xs (Nat.le_add_right (p+q) r) i
  simp only [debit,subValue,addValue,←Nat.add_assoc]
  omega

theorem exhausted (xs p) (k : p≤size xs) :
    add (atAmount xs p) (leaves xs p)=total xs := by
  apply byLine
  intro i
  have h := monotone xs k i
  rw [maximum] at h
  simp only [leaves,subValue,addValue]
  omega

theorem fullDebit {xs p q z} (h : Change xs p q z) : z.total=q := by
  obtain ⟨k,rfl⟩ := (change_iff ..).mp h
  have a := restores xs p q
  have m := congrArg Parts.total a
  rw [sumAdd,charged xs p (by omega),charged xs _ k] at m
  omega

theorem residue (xs p) (k : p≤size xs) : (leaves xs p).total+p=size xs := by
  have h := congrArg Parts.total (exhausted xs p k)
  rw [sumAdd,charged xs _ k,sumAll] at h
  omega

def gross (es : List (Item Delivery)) := sum (es.map (·.what.units))

def write (xs : List Lot) (p : Nat) : List (Item Delivery) → Journal
  | [] => .closed (leaves xs p)
  | e::es => .post e.uid (debit xs p e.what.units) (write xs (p+e.what.units) es)

inductive Steps (xs : List Lot) : Nat → List (Item Delivery) → Journal → Prop
  | done {p y x} (applied : Funded xs p x) (balance : add x y=total xs) : Steps xs p [] (.closed y)
  | next {p e es z book} (paid : Change xs p e.what.units z)
      (rest : Steps xs (p+e.what.units) es book) : Steps xs p (e::es) (.post e.uid z book)

theorem Steps.invert {xs p es u} (h : Steps xs p es u) :
    p+gross es ≤ size xs ∧ write xs p es=u := by
  induction h with
  | @done p y x a b =>
    obtain ⟨m,rfl⟩ := a.invert
    have j : leaves xs p=y := by
      apply byLine
      intro i
      have k := congrArg (fun r => value r i) b
      simp only [leaves,subValue,addValue] at k ⊢
      omega
    exact ⟨by simpa [gross,sum] using m, by rw [write,j]⟩
  | @next p e es z book h _ ih =>
    obtain ⟨_,rfl⟩ := (change_iff ..).mp h
    have e1 : gross (e::es)=e.what.units+gross es := rfl
    exact ⟨by rw [e1,←Nat.add_assoc]; exact ih.1,by rw [write,ih.2]⟩

theorem steps_iff (xs p es u) :
    Steps xs p es u ↔ p+gross es≤size xs ∧ write xs p es=u := by
  refine ⟨Steps.invert,?_⟩
  rintro ⟨h,rfl⟩
  induction es generalizing p with
  | nil =>
    have a : p≤size xs := by simpa [gross,sum] using h
    exact .done (fills _ _ a) (exhausted _ _ a)
  | cons e es ih =>
    have e1 : gross (e::es)=e.what.units+gross es := rfl
    rw [e1,←Nat.add_assoc] at h
    exact .next ((change_iff ..).mpr ⟨by omega,rfl⟩) (ih _ h)

theorem outstanding (xs p es) :
    (write xs p es).remaining=some (leaves xs (p+gross es)) := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    have e1 : gross (e::es)=e.what.units+gross es := rfl
    rw [write,Journal.remaining,e1,←Nat.add_assoc,ih]

end Dogma.Amount.PieceOrder
