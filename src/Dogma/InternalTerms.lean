import Dogma.InternalPayment




set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Internal

inductive Timing where | byPayment | beforePayment deriving DecidableEq
def present (t : Timing) (d : Moment) :=
  if t=.byPayment then d.through paid else d.earlier paid

structure Offer where
  text : Text
  number : Key
  version : Key
  byWhom : Person
  toWhom : Person
  asset : Object
  units : Nat
  inPlace : Bool
  start : Moment
  deriving DecidableEq

structure Vote where
  paper : Offer
  who : Person
  time : Moment

structure Agreement where
  paper : Offer
  votes : List Vote

def accepts (t : Timing) (a : Agreement) (p : Person) :=
  a.votes.any fun v => v.paper==a.paper && v.who==p && present t v.time

def provision (x : Record) (t : Timing) (a : Agreement) :=
  let y := a.paper
  y.text==x.text && y.byWhom==x.text.ref.original && y.toWhom==x.text.ref.incoming &&
  decide (0<y.units) && y.inPlace && present t y.start &&
  accepts t a y.byWhom && accepts t a y.toWhom

def Voted (t : Timing) (a : Agreement) (p : Person) :=
  ∃ v ∈ a.votes,v.paper=a.paper ∧ v.who=p ∧ present t v.time=true

def Instead (x : Record) (t : Timing) (a : Agreement) :=
  let y := a.paper
  y.text=x.text ∧ y.byWhom=x.text.ref.original ∧ y.toWhom=x.text.ref.incoming ∧
  0<y.units ∧ y.inPlace=true ∧ present t y.start=true ∧
  Voted t a y.byWhom ∧ Voted t a y.toWhom

theorem instead (x t a) : provision x t a=true ↔ Instead x t a := by
  simp [provision,Instead,Voted,accepts,List.any_eq_true,and_assoc]

theorem privatePact (x t a) (h : proper x=true) (g : provision x t a=true) :
    a.paper.byWhom=2 ∧ a.paper.toWhom=3 ∧
    (∀ p,p=2 ∨ p=3 → ∃ v∈a.votes,v.paper=a.paper ∧ v.who=p ∧
       v.time.through paid=true ∧ (v.time=paid → t=.byPayment)) ∧
    a.paper.start.through paid=true := by
  obtain ⟨_,_,old,n,_⟩ := (actual ..).mp h
  obtain ⟨_,d,z,_,_,u,r,s⟩ := (instead ..).mp g
  have one := d.trans old
  have two := z.trans n
  have early (j : Moment) (e : present t j=true) :
      j.through paid=true ∧ (j=paid → t=.byPayment) := by
    cases t <;> simp [present] at e ⊢
    · exact e
    · simp [Moment.through,e]
      intro y
      rw [y] at e
      simp [Moment.before_iff] at e
  refine ⟨one,two,?_,(early _ u).1⟩
  intro p j
  have same : Voted t a p := by
    rcases j with j|j
    · rwa [j,←one]
    · rwa [j,←two]
  obtain ⟨v,l,b,k,q⟩ := same
  exact ⟨v,l,b,k,early _ q⟩

structure File where
  contracts : List Agreement
  complete : Evidence
  nature : Evidence



def gather (p : Offer) : List Agreement → List Vote
  | [] => []
  | a::xs => if a.paper=p then a.votes ++ gather p xs else gather p xs

def united (b : File) (p : Offer) : Agreement := ⟨p,gather p b.contracts⟩
theorem combined (v : Vote) (l r : List Vote) :
    v ∈ l ++ r ↔ v ∈ l ∨ v ∈ r := by
  induction l with
  | nil => simp
  | cons a xs ih => simp [ih,or_assoc]
theorem gathered (p xs v) : v ∈ gather p xs ↔
    ∃ a ∈ xs,a.paper=p ∧ v∈a.votes := by
  induction xs with
  | nil => simp [gather]
  | cons a xs ih =>
    by_cases g : a.paper=p
    · simp [gather,g,ih,combined]
    · simp [gather,g,ih]

def Sheet (t : Timing) (b : File) (p : Offer) (who : Person) :=
  ∃ a∈b.contracts,a.paper=p ∧ Voted t a who
theorem fromSheet (t b p who) : Voted t (united b p) who ↔ Sheet t b p who := by
  constructor
  · rintro ⟨v,i,u,j,k⟩
    obtain ⟨a,h,d,l⟩ := (gathered ..).mp i
    exact ⟨a,h,d,v,l,u.trans d.symm,j,k⟩
  rintro ⟨a,h,d,v,l,u,j,k⟩
  exact ⟨v,(gathered ..).mpr ⟨a,h,d,l⟩,u.trans d,j,k⟩

def Deal (x : Record) (t : Timing) (b : File) (p : Offer) :=
  p.text=x.text ∧ p.byWhom=x.text.ref.original ∧ p.toWhom=x.text.ref.incoming ∧
  0<p.units ∧ p.inPlace=true ∧ present t p.start=true ∧
  Sheet t b p p.byWhom ∧ Sheet t b p p.toWhom

theorem counterparts (x t b p) : provision x t (united b p)=true ↔ Deal x t b p := by
  rw [instead]
  unfold Instead Deal
  dsimp only
  rw [fromSheet,fromSheet]
  rfl

def replacing (x : Record) (t : Timing) (b : File) :=
  b.contracts.filter (fun a => provision x t (united b a.paper))
theorem matchPact (x t b a) :
    a ∈ replacing x t b ↔ a∈b.contracts ∧ Deal x t b a.paper := by
  simp [replacing,List.mem_filter,counterparts]

def agreement (x : Record) (t : Timing) (b : File) : Evidence :=
  if b.complete=.conflict then .conflict else
  if (replacing x t b).isEmpty then
    if b.complete=.yes then .no else .unknown
  else .yes

theorem agreed (x t b) :
    (agreement x t b=.yes ↔ b.complete≠.conflict ∧ ∃ p,Deal x t b p) ∧
    (agreement x t b=.no ↔ b.complete=.yes ∧ ¬∃ p,Deal x t b p) := by
  have e : (∃ p,Deal x t b p) ↔ ∃ a,a∈replacing x t b := by
    simp only [matchPact]
    constructor
    · rintro ⟨p,h⟩
      obtain ⟨a,g,m,_⟩ := h.2.2.2.2.2.2.1
      exact ⟨a,g,m.symm ▸ h⟩
    exact fun ⟨a,_,h⟩ => ⟨_,h⟩
  simp only [agreement,e]
  cases replacing x t b with
  | nil => cases b.complete <;> simp [List.isEmpty]
  | cons a l =>
    have g : ∃ m,m∈a::l := ⟨a,by simp⟩
    rw [iff_true_intro g]
    cases b.complete <;> simp [List.isEmpty]
end Dogma.Assumption.Takeover.Internal
