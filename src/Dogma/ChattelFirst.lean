import Dogma.ChattelPriority
set_option autoImplicit false
namespace Dogma.Redress.Chattel.Price.Queue.First



inductive Reach where | possible | everyone deriving Repr, DecidableEq

def roll (v : Reach) (ys : List Claim) :=
  match v with
  | .possible => candidates ys
  | .everyone => ys

def pick (v : Reach) (k : ProofState) (ys : List Claim) : Option (Claim × Why) :=
  match candidates ys with
  | [x] => some (x,.creation)
  | _ =>
    if k=.impossible then
      match filedFirst (roll v ys) with
      | [x] => some (x,.suit)
      | _ => none
    else none

def Selected (v : Reach) (k : ProofState) (ys : List Claim) (x : Claim) : Why → Prop
  | .creation => candidates ys=[x]
  | .suit => ¬single (candidates ys) ∧ k=.impossible ∧ filedFirst (roll v ys)=[x]

theorem decision (v k ys x w) : pick v k ys=some (x,w) ↔ Selected v k ys x w := by
  cases h : candidates ys with
  | nil =>
    cases k <;> cases w <;> simp [pick,h,Selected,single]
    all_goals cases filedFirst (roll v ys) with
      | nil => simp
      | cons a xs => cases xs <;> simp
  | cons y zs =>
    cases zs with
    | nil => cases w <;> simp [pick,h,Selected,single]
    | cons a as =>
      cases k <;> cases w <;> simp [pick,h,Selected,single]
      all_goals cases filedFirst (roll v ys) with
        | nil => simp
        | cons b xs => cases xs <;> simp

theorem old (k ys) : pick .possible k ys=ranking k ys := by
  have equal (x w) : pick .possible k ys=some (x,w) ↔ ranking k ys=some (x,w) := by
    rw [decision,ranked];cases w <;> rfl
  cases a : pick .possible k ys with
  | some t => obtain ⟨x,w⟩ := t; exact ((equal x w).mp a).symm
  | none =>
    cases b : ranking k ys with
    | none => rfl
    | some t => obtain ⟨x,w⟩ := t; exact a.symm.trans ((equal x w).mpr b)

def choose (v : Reach) (r : Circle) (m : When) (k : ProofState) (f : File) (ss : List Suit)
    (xs : Exchange.Batch.Entries) (s : Suit) : Option Why :=
  if legal m f ss xs && decide (s ∈ ss) && eligible m f xs s then
    (pick v k (field r m f ss xs)).bind (fun z => if z.1=s.sale.x then some z.2 else none)
  else none

theorem original (r m k f ss xs s) :
    choose .possible r m k f ss xs s=give r m k f ss xs s := by
  simp only [choose,old,give,byClaim]

theorem choose_iff (v r m k f ss xs s w) :
    choose v r m k f ss xs s=some w ↔
      Admissible m f ss xs ∧ s ∈ ss ∧
      Facts m .direct f s.sale .debtor s.ask (paymentsFor xs s) .creation ∧
      Selected v k (field r m f ss xs) s.sale.x w := by
  have law (a : Bool) (z : Option Why) : (if a then z else none)=some w ↔ a=true ∧ z=some w := by
    cases a <;> simp
  unfold choose
  rw [law]
  simp only [Bool.and_eq_true,legal_iff,solo,decide_eq_true_eq,← decision,and_assoc]
  cases pick v k (field r m f ss xs) with
  | none => simp
  | some t => cases t; simp

theorem unique (v r m k f ss xs s t i j) (a : choose v r m k f ss xs s=some i)
    (b : choose v r m k f ss xs t=some j) : s.sale.x=t.sale.x ∧ i=j := by
  have p := (decision ..).mpr (((choose_iff ..).mp a).2.2.2)
  have q := (decision ..).mpr (((choose_iff ..).mp b).2.2.2)
  exact Prod.mk.inj (Option.some.inj (p.symm.trans q))

theorem first (r m k f ss xs s v u) :
    choose v r m k f ss xs s=some .creation ↔ choose u r m k f ss xs s=some .creation := by
  simp [choose_iff,Selected]
end Dogma.Redress.Chattel.Price.Queue.First
