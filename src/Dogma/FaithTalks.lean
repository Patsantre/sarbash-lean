import Dogma.GoodFaith
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Faith.Negotiations



inductive Kind where
  | talks | text (version : Key) | signature (version : Key) | contract
  deriving Repr, DecidableEq

structure Contact where
  byWhom : Person
  withWhom : Person
  type : Kind
  deriving Repr, DecidableEq

abbrev Act := Item Contact

def visible (c : Participation) (u : Moment) (e : Act) :=
  e.deal==c.deal && e.time.through u &&
    reciprocal c e.what.byWhom e.what.withWhom

def Here (c : Participation) (u : Moment) (e : Act) :=
  e.deal=c.deal ∧ e.time.through u=true ∧ Counterparts c e.what.byWhom e.what.withWhom

theorem visible_iff (c u e) : visible c u e=true ↔ Here c u e := by
  simp [visible,Here,reciprocal,Counterparts,and_assoc]

def closes (c : Participation) (u : Moment) (xs : List Act) :=
  xs.filter fun e => visible c u e && e.what.type== .contract

theorem close_iff (c u xs e) :
    e ∈ closes c u xs ↔ e ∈ xs ∧ Here c u e ∧ e.what.type=.contract := by
  simp [closes,List.mem_filter,visible_iff]

def prior (c : Participation) (u : Moment) (xs : List Act) (e : Act) :=
  visible c u e && (closes c u xs).all (fun k => e.time.earlier k.time)

def During (c : Participation) (u : Moment) (xs : List Act) (e : Act) :=
  e ∈ xs ∧ Here c u e ∧ ∀ k ∈ xs, Here c u k → k.what.type=.contract →
    e.time.earlier k.time=true

theorem prior_iff (c u xs e) :
    e ∈ xs ∧ prior c u xs e=true ↔ During c u xs e := by
  simp only [prior,During,Bool.and_eq_true,visible_iff,List.all_eq_true,close_iff]
  constructor
  · rintro ⟨q,a,g⟩;exact ⟨q,a,fun k h b d => g _ ⟨h,b,d⟩⟩
  rintro ⟨q,a,g⟩
  exact ⟨q,a,fun k h => g _ h.1 h.2.1 h.2.2⟩

def talks (c : Participation) (u : Moment) (xs : List Act) :=
  xs.any fun e => prior c u xs e && e.what.type== .talks

theorem talks_iff (c u xs) :
    talks c u xs=true ↔ ∃ e, During c u xs e ∧ e.what.type=.talks := by
  simp only [talks,List.any_eq_true,Bool.and_eq_true,←prior_iff,and_assoc,beq_iff_eq]

def signs (a b : Act) :=
  a.time.earlier b.time && a.what.byWhom==b.what.withWhom &&
    a.what.withWhom==b.what.byWhom &&
    match a.what.type,b.what.type with
    | .text i,.signature j => i==j
    | _,_ => false

theorem signs_iff (a b) : signs a b=true ↔
    a.time.earlier b.time=true ∧ a.what.byWhom=b.what.withWhom ∧
    a.what.withWhom=b.what.byWhom ∧
    ∃ k, a.what.type=.text k ∧ b.what.type=.signature k := by
  cases h : a.what.type <;> cases g : b.what.type <;>
    simp [signs,h,g,and_assoc]
  intro _ _ _; exact eq_comm



def short (c : Participation) (u : Moment) (xs : List Act) :=
  xs.any fun a => prior c u xs a && xs.any fun b =>
    visible c u b && (closes c u xs).all (fun k => b.time.through k.time) && signs a b

theorem short_iff (c u xs) :
    short c u xs=true ↔ ∃ a b k, During c u xs a ∧ b ∈ xs ∧ Here c u b ∧
      (∀ x ∈ closes c u xs, b.time.through x.time=true) ∧
      a.time.earlier b.time=true ∧ a.what.byWhom=b.what.withWhom ∧
      a.what.withWhom=b.what.byWhom ∧ a.what.type=.text k ∧ b.what.type=.signature k := by
  simp only [short,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,visible_iff,
     signs_iff,and_assoc]
  constructor
  · rintro ⟨a,m,p,b,n,w,g,r,x,y,k,h,s⟩
    exact ⟨a,b,k,(prior_iff ..).mp ⟨m,p⟩,n,w,g,r,x,y,h,s⟩
  rintro ⟨a,b,k,v,n,w,g,r,x,y,h,s⟩
  have f := (prior_iff ..).mpr v
  exact ⟨a,f.1,f.2,b,n,w,g,r,x,y,k,h,s⟩

end Dogma.Faith.Negotiations
