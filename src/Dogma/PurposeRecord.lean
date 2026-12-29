import Dogma.PurposeCuts



set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Bilateral.Intent.Ties

structure Frame where
  edition : Key
  left : Person
  right : Person
  duties : List Bond
  deriving DecidableEq, Repr

structure Note where
  version : Frame
  first : Bond
  second : Bond
  tie : Evidence
  deriving DecidableEq, Repr

structure Pack where
  form : Frame
  complete : Evidence
  notes : List Note
  deriving DecidableEq, Repr

def ids (p : Pack) := p.form.duties.map Bond.key
def index (i j : Key) := (min i j,max i j)
def number (n : Note) := index n.first.key n.second.key
def seen (p : Pack) (i j : Key) (a : Evidence) :=
  p.notes.any fun n => number n == index i j && n.tie == a

def low (p : Pack) : Relation := fun i j => i != j && seen p i j .yes
def high (p : Pack) : Relation := fun i j => i != j && !(seen p i j .no)

def Sym (v : Relation) := ∀ i j, v i j = v j i
def Room (p : Pack) (v : Relation) :=
  Sym v ∧ (∀ i, v i i = false) ∧ Below (ids p) (low p) v ∧ Below (ids p) v (high p)

def forward (a b : Person) (x : Bond) := x.debtor==a && x.creditor==b

def proper (p : Pack) (n : Note) :=
  n.version==p.form && decide (n.first ∈ p.form.duties) &&
    decide (n.second ∈ p.form.duties) && n.first.key != n.second.key && n.tie != .conflict

def valid (p : Pack) :=
  let a := p.form.left
  let b := p.form.right
  let xs := p.form.duties
  p.complete == Evidence.yes && a != b && Many.distinct (ids p) &&
    xs.any (forward a b) && xs.any (forward b a) &&
    (xs.all fun x => forward a b x || forward b a x) &&
    Many.distinct (p.notes.map number) && p.notes.all (proper p) &&
    (ids p).all (fun i => (ids p).all fun j => !(low p i j) || high p i j)

def Fits (p : Pack) :=
  let a := p.form.left
  let b := p.form.right
  let xs := p.form.duties
  p.complete = .yes ∧ a ≠ b ∧ Many.Distinct (ids p) ∧
    (∃ x ∈ xs, forward a b x = true) ∧ (∃ y ∈ xs, forward b a y = true) ∧
    (∀ x ∈ xs, forward a b x = true ∨ forward b a x = true) ∧
    Many.Distinct (p.notes.map number) ∧
    (∀ n ∈ p.notes, n.version = p.form ∧ n.first ∈ xs ∧ n.second ∈ xs ∧
      n.first.key ≠ n.second.key ∧ n.tie ≠ .conflict) ∧
    Below (ids p) (low p) (high p)

theorem valid_iff (p) : valid p = true ↔ Fits p := by
  have imp (a b : Bool) : ((!a || b) = true) ↔ (a = true → b = true) := by
    cases a <;> cases b <;> decide
  simp only [valid,Fits,Below,proper,Bool.and_eq_true,Many.distinct_iff,
    List.all_eq_true,List.any_eq_true,imp,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    decide_eq_true_eq,and_assoc]

theorem atEnds {p} (h : Fits p) : Room p (low p) ∧ Room p (high p) := by
  have e (i j) (a : Evidence) : seen p i j a = seen p j i a := by
    unfold seen index
    rw [Nat.min_comm i j,Nat.max_comm i j]
  have w := h.2.2.2.2.2.2.2.2
  constructor
  · refine ⟨?_,by intro i; simp [low],fun _ _ _ _ t => t,w⟩
    intro i j
    simp only [low,e i j,show (i != j) = (j != i) by apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne,ne_comm]]
  · refine ⟨?_,by intro i; simp [high],w,fun _ _ _ _ t => t⟩
    intro i j
    simp only [high,e i j,show (i != j) = (j != i) by apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne,ne_comm]]

def possible (p : Pack) (r : Reading) : List Bool :=
  if valid p then
    [false,true].filter (fun b => if b then holds (ids p) (high p) r
      else !(holds (ids p) (low p) r))
  else []

theorem yes (p r) : true ∈ possible p r ↔ Fits p ∧ Meaning (ids p) (high p) r := by
  cases h : valid p <;> simp [possible,h,← valid_iff, List.mem_filter,holds_iff]

theorem no (p r) : false ∈ possible p r ↔ Fits p ∧ ¬ Meaning (ids p) (low p) r := by
  rw [← valid_iff,← holds_iff]
  cases h : valid p <;> cases e : holds (ids p) (low p) r <;>
    simp [possible,h,List.mem_filter,e]

theorem possible_iff (p r b) :
    b ∈ possible p r ↔ Fits p ∧ ∃ v, Room p v ∧ (b = true ↔ Meaning (ids p) v r) := by
  cases b
  · rw [no]
    constructor
    · rintro ⟨h,n⟩
      exact ⟨h,_,(atEnds h).1,by simp [n]⟩
    · rintro ⟨h,v,a,k⟩
      exact ⟨h,fun m => Bool.false_ne_true (k.mpr (expand a.2.2.1 m))⟩
  · rw [yes]
    constructor
    · rintro ⟨h,m⟩
      exact ⟨h,_,(atEnds h).2,by simp [m]⟩
    · rintro ⟨h,v,a,k⟩
      exact ⟨h,expand a.2.2.2 (k.mp rfl)⟩

theorem nonempty {p} (h : Fits p) (r) : ∃ b, b ∈ possible p r := by
  by_cases m : Meaning (ids p) (low p) r
  · exact ⟨true,(yes _ _).mpr ⟨h,expand (atEnds h).1.2.2.2 m⟩⟩
  · exact ⟨false,(no _ _).mpr ⟨h,m⟩⟩

end Dogma.Bilateral.Intent.Ties
