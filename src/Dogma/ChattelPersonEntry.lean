import Dogma.ChattelPerson
set_option autoImplicit false
namespace Dogma.Redress.Chattel.PersonOrder
open Price.Queue.First (Reach)
theorem possible (k xs p w) : first .possible k xs=some (p,w) ↔ priority k xs p=some w := by
  cases w with
  | creation => rw [arising,created]
  | suit =>
    rw [filing,sued]
    change ((∀ q, only (candidates xs) q=false) ∧ k=.impossible ∧
      filedFirst (candidates xs)≠[] ∧ ∀ x ∈ filedFirst (candidates xs), x.debt.creditor=p) ↔ _
    rw [← sole]
    constructor
    · rintro ⟨h,r,m⟩
      refine ⟨h p,r,?_,m⟩
      have u := (sole ..).mp m
      cases a : filedFirst (candidates xs) with
      | nil => exact False.elim (u.1 a)
      | cons y ys =>
        have v : y ∈ filedFirst (candidates xs) := by simp [a]
        exact ⟨y,((suit ..).mp v).1,u.2 y v⟩
    · rintro ⟨n,r,⟨x,m,e⟩,f⟩
      refine ⟨?_,r,f⟩
      intro q
      cases b : only (candidates xs) q
      · rfl
      · have u := ((sole ..).mp b).2 x m
        rw [←e,u] at n
        simp [b] at n

def sales (a : Reach) (r : Price.Queue.Circle) (m : Price.When) (k : ProofState)
    (f : File) (ss : List Price.Queue.Suit) (xs : Exchange.Batch.Entries) :=
  if Price.Queue.legal m f ss xs then first a k (Price.Queue.field r m f ss xs) else none
theorem bySale (a r m k f ss xs p w) :
    sales a r m k f ss xs=some (p,w) ↔ Price.Queue.Admissible m f ss xs ∧
      first a k (Price.Queue.field r m f ss xs)=some (p,w) := by
  rw [←Price.Queue.legal_iff]
  cases h : Price.Queue.legal m f ss xs <;> simp [sales,h]

def general (a : Reach) (r : Circle) (m : Timeliness) (k : ProofState)
    (f : File) (xs : List Claim) :=
  if xs.all (calendar r f) && regular f xs && (xs.filter (live f)).all (dateAllowed m f)
  then first a k (field r f xs) else none
theorem byClaim (a r m k f xs p w) : general a r m k f xs=some (p,w) ↔
    (∀ y ∈ xs, calendar r f y=true) ∧ Many.Distinct (xs.map (fun y => y.debt.key)) ∧
    (∀ y ∈ xs, dates f y=true) ∧ (∀ y ∈ xs, Right f y → dateAllowed m f y=true) ∧
    first a k (field r f xs)=some (p,w) := by
  have gate (b : Bool) (z : Option (Person × Why)) :
      (if b then z else none)=some (p,w) ↔ b=true ∧ z=some (p,w) := by cases b <;> simp
  unfold general
  rw [gate]
  simp [regular,Many.distinct_iff,List.all_eq_true,List.mem_filter,live_iff,and_assoc]



def direct (a : Reach) (r : Circle) (m : Timeliness) (k : ProofState)
    (f : File) (xs : List Claim) (x : Claim) (q : Request) :=
  let v := match a with | .possible => Lawsuit.Among.potential | .everyone => .everyone
  (Lawsuit.decideFor v r m .direct k f xs x .debtor q).filter
    (fun w => decide (general a r m k f xs=some (x.debt.creditor,w)))

theorem safe (a r m k f xs x q w) : direct a r m k f xs x q=some w ↔
    Lawsuit.decideFor (match a with | .possible => .potential | .everyone => .everyone)
      r m .direct k f xs x .debtor q=some w ∧
    general a r m k f xs=some (x.debt.creditor,w) := by
  have gate (z : Option Why) (test : Why → Bool) :
      z.filter test=some w ↔ z=some w ∧ test w=true := by
    cases z with
    | none => simp [Option.filter]
    | some u =>
      by_cases t : u=w
      · subst u; cases a : test w <;> simp [Option.filter,a]
      · cases a : test u <;> simp [Option.filter,a,t]
  cases a <;> simp only [direct,gate,decide_eq_true_eq]
end Dogma.Redress.Chattel.PersonOrder
