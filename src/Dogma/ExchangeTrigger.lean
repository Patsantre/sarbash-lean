import Dogma.Reciprocal



set_option autoImplicit false
namespace Dogma.Exchange.Dependency

inductive Term where
  | outside
  | receive (debt : Key) (threshold : Nat)
  | both (x y : Term)
  | either (x y : Term)
  deriving DecidableEq, Repr

def fits (k : Key) : Term → Bool
  | .outside => true
  | .receive d _ => k == d
  | .both x y | .either x y => fits k x && fits k y

def test (b : Bool) (n : Nat) : Term → Bool
  | .outside => b
  | .receive _ m => decide (m ≤ n)
  | .both x y => test b n x && test b n y
  | .either x y => test b n x || test b n y

theorem monotone (e : Term) (b : Bool) (m n : Nat) (le : m ≤ n) :
    test b m e = true → test b n e = true := by
  induction e with
  | outside => exact id
  | receive d t => simp [test]; omega
  | both x y ix iy =>
    simp only [test,Bool.and_eq_true]
    exact fun h => ⟨ix h.1,iy h.2⟩
  | either x y ix iy =>
    simp only [test,Bool.or_eq_true]
    exact fun h => h.elim (fun a => Or.inl (ix a)) (fun a => Or.inr (iy a))

def separates (e : Term) (face : Nat) (b : Bool) :=
  !test b 0 e && test b face e

theorem separates_iff (e : Term) (face : Nat) (b : Bool) :
    separates e face b = true ↔
    ∃ m n, m ≤ face ∧ n ≤ face ∧ test b m e = false ∧ test b n e = true := by
  rw [separates,Bool.and_eq_true,show (!test b 0 e) = true ↔ test b 0 e = false by cases test b 0 e <;> decide]
  constructor
  · intro h; exact ⟨0,face,Nat.zero_le _,Nat.le_refl _,h⟩
  · rintro ⟨m,n,_,hn,hm,ok⟩
    refine ⟨?_,monotone e b n face hn ok⟩
    cases t : test b 0 e with
    | false => rfl
    | true => have p := monotone e b 0 m (Nat.zero_le _) t; rw [hm] at p; contradiction

def fromTerm (a z : Bond) (e : Term) : Pair :=
  ⟨a,z,fits a.key e && (separates e a.units false || separates e a.units true)⟩

theorem relation (a z : Bond) (e : Term) :
    pair (fromTerm a z e) = true ↔
    a.key ≠ z.key ∧ a.deal = z.deal ∧ a.debtor ≠ a.creditor ∧
    a.debtor = z.creditor ∧ a.creditor = z.debtor ∧ fits a.key e = true ∧
    ∃ b m n, m ≤ a.units ∧ n ≤ a.units ∧ test b m e = false ∧ test b n e = true := by
  have casesBool (P : Bool → Prop) : (∃ b, P b) ↔ P false ∨ P true := by
    constructor
    · rintro ⟨b,h⟩; cases b; exact Or.inl h; exact Or.inr h
    · rintro (h|h); exact ⟨false,h⟩; exact ⟨true,h⟩
  simp [pair_iff,Linked,fromTerm,separates_iff,casesBool]

def opens (a z : Bond) (e : Term) (xs : List (Item Delivery)) (t : Moment) (b : Bool) :=
  pair (fromTerm a z e) && Trace.ordered xs && test b (min a.units (volume a t xs)) e


theorem extensional (a z : Bond) (u v : Term) (xs : List (Item Delivery)) (t : Moment) (b : Bool)
    (same : fits a.key u = fits a.key v)
    (h : ∀ c n, n ≤ a.units → test c n u = test c n v) :
    opens a z u xs t b = opens a z v xs t b := by
  simp only [opens,fromTerm,separates,same,h false 0 (Nat.zero_le _),h true 0 (Nat.zero_le _),
    h false a.units (Nat.le_refl _),h true a.units (Nat.le_refl _),h b _ (Nat.min_le_left _ _)]

theorem over (a z : Bond) (e : Term) (xs : List (Item Delivery)) (t : Moment) (b : Bool)
    (enough : a.units ≤ volume a t xs) :
    opens a z e xs t b =
      (pair (fromTerm a z e) && Trace.ordered xs && test b a.units e) := by
  rw [opens,Nat.min_eq_left enough]

theorem full_advance (a z : Bond) (xs : List (Item Delivery)) (t : Moment) (b : Bool) :
    opens a z (.receive a.key a.units) xs t b = afterFull ⟨a,z,true⟩ xs t := by
  apply Bool.eq_iff_iff.mpr
  simp [opens,pair,fromTerm,fits,separates,test,afterFull,and_assoc,Nat.le_min]
  simp [Nat.pos_iff_ne_zero,and_assoc,and_left_comm,and_comm]


def necessary (e : Term) (face : Nat) : Bool :=
  !test false 0 e && !test true 0 e && (test false face e || test true face e)

theorem necessary_iff (e : Term) (face : Nat) :
    necessary e face = true ↔
      (∀ b n, n ≤ face → test b n e = true → 0 < n) ∧
      ∃ b n, n ≤ face ∧ test b n e = true := by
  have step : (∀ b n, n ≤ face → test b n e = true → 0 < n) ↔
      test false 0 e = false ∧ test true 0 e = false := by
    constructor
    · intro h
      have z (b) : test b 0 e = false := by
        cases w : test b 0 e with
        | false => rfl
        | true => have bad := h b 0 (Nat.zero_le _) w; omega
      exact ⟨z false,z true⟩
    · intro h b n _ ok
      by_cases bad : n = 0
      · subst n
        have no : test b 0 e = false := by cases b; exact h.1; exact h.2
        rw [no] at ok; contradiction
      · omega
  rw [step]
  simp only [necessary,Bool.and_eq_true,Bool.or_eq_true]
  have off (b) : (!test b 0 e) = true ↔ test b 0 e = false := by cases test b 0 e <;> decide
  rw [off,off]
  apply and_congr Iff.rfl
  constructor
  · rintro (h|h)
    exact ⟨false,face,Nat.le_refl _,h⟩
    exact ⟨true,face,Nat.le_refl _,h⟩
  · rintro ⟨b,n,le,h⟩
    have w := monotone e b n face le h
    cases b; exact Or.inl w; exact Or.inr w

def strict (a z : Bond) (e : Term) : Pair :=
  ⟨a,z,fits a.key e && necessary e a.units⟩

theorem strict_influences (a z : Bond) (e : Term) (ok : pair (strict a z e) = true) :
    pair (fromTerm a z e) = true := by
  rw [pair_iff] at ok
  rcases ok with ⟨k,d,i,x,y,u⟩
  change (fits a.key e && necessary e a.units) = true at u
  rw [Bool.and_eq_true,necessary_iff] at u
  rcases u with ⟨f,p,b,n,l,h⟩
  have zero : test b 0 e = false := by
    cases w : test b 0 e with
    | false => rfl
    | true => have bad := p b 0 (Nat.zero_le _) w; omega
  exact (relation a z e).mpr ⟨k,d,i,x,y,f,b,0,n,Nat.zero_le _,l,zero,h⟩

def beforeGoods := fromTerm (price 40) (goods 4)
def delivery := opens (price 40) (goods 4)
def paid : Term := .receive 8 40

theorem two_readings :
    strict (price 40) (goods 4) paid = advance 4 10 ∧
    pair (strict (price 40) (goods 4) (.both .outside paid)) = true ∧
    pair (strict (price 40) (goods 4) (.either .outside paid)) = false ∧
    pair (beforeGoods (.either .outside paid)) = true ∧
    pair (strict (price 40) (goods 4) (.receive 8 41)) = false := by decide

theorem direction :
    beforeGoods paid = advance 4 10 ∧
    pair (beforeGoods .outside) = false ∧
    pair (beforeGoods (.receive 8 0)) = false ∧ pair (beforeGoods (.receive 8 41)) = false ∧
    pair (beforeGoods (.receive 7 40)) = false ∧
    pair (beforeGoods (.either .outside paid)) = true ∧
    pair (beforeGoods (.both .outside paid)) = true ∧
    pair (beforeGoods (.either .outside (.both .outside paid))) = false ∧
    delivery paid [wire] ⟨3,1⟩ false = false ∧ delivery paid [wire] ⟨3,2⟩ false = true ∧
    delivery paid [sent (price 40) 39 1 ⟨3,2⟩] ⟨3,2⟩ false = false ∧
    delivery (.both .outside paid) [wire] ⟨3,2⟩ false = false ∧
    delivery (.either .outside paid) [] ⟨3,2⟩ true = true := by decide

def dated : Term := .both .outside paid
def surplus : Term := .either dated (.receive 8 41)

theorem equalOnPrice (xs : List (Item Delivery)) (t : Moment) (b : Bool) :
    delivery dated xs t b = delivery surplus xs t b := by
  apply extensional
  · rfl
  · intro c n le
    change n ≤ 40 at le
    have lt : ¬41 ≤ n := by omega
    simp [surplus,test,lt]

theorem twoParts :
    let parts := [sent (price 40) 39 1 ⟨3,1⟩,sent (price 40) 1 2 ⟨3,2⟩]
    let extra := [sent (price 40) 41 1 ⟨3,1⟩]
    delivery paid parts ⟨3,1⟩ false = false ∧ delivery paid parts ⟨3,2⟩ false = true ∧
    test false 41 surplus = true ∧ test false 41 dated = false ∧
    delivery dated extra ⟨3,1⟩ false = false ∧ delivery surplus extra ⟨3,1⟩ false = false ∧
    delivery surplus extra ⟨3,1⟩ true = true := by decide

end Dogma.Exchange.Dependency
