import Dogma.PluralPayout




set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Plural.InsideShare
open External External.Schedule ShareBack Contract
open External.Schedule.Expense (Request duty names)



structure Edition where
  deed : Deed
  shared : Bool := false
  replaces : Option Deed := none
  deriving Repr, DecidableEq

structure Voice where
  text : Edition
  who : Person
  stamp : Moment
  yes : Bool
  deriving Repr, DecidableEq

def legacy (a : Acceptance) : Voice := ⟨{deed:=a.deed},a.who,a.signed,true⟩


def material (r : Request) (vs : List Voice) :=
  (vs ++ r.signatures.map legacy).filter fun v => v.yes && decide (v.who ∈ names r)

theorem recorded (r vs v) : v∈material r vs ↔
    (v∈vs ∨ ∃ a∈r.signatures,legacy a=v) ∧ v.yes=true ∧ v.who∈names r := by
  have join (xs ys : List Voice) : v∈xs++ys ↔ v∈xs ∨ v∈ys := by
    induction xs <;> simp_all [or_assoc]
  simp [material,List.mem_filter,join,List.mem_map]

def marks (xs : List Voice) (e : Edition) :=
  (xs.filter fun v => v.text==e).map fun v => Acceptance.mk v.who v.stamp v.text.deed

def Signed (xs : List Voice) (e : Edition) :=
  ∀ p∈e.deed.duty.group.payers.ids, ∃ v∈xs, v.who=p ∧ v.text=e ∧
    v.stamp.through e.deed.startAt=true

theorem signed_iff (xs e) : allParties e.deed (marks xs e)=true ↔ Signed xs e := by
  rw [assent]
  constructor
  · intro h p m
    obtain ⟨a,i,w,_,u⟩ := h p m
    obtain ⟨v,j,rfl⟩ := List.mem_map.mp i
    obtain ⟨f,t⟩ := List.mem_filter.mp j
    exact ⟨v,f,w,(beq_iff_eq ..).mp t,u⟩
  intro h p m
  obtain ⟨v,i,w,t,u⟩ := h p m
  exact ⟨_,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨i,(beq_iff_eq ..).mpr t⟩,rfl⟩,
    w,congrArg Edition.deed t,u⟩





def live (r : Request) (xs : List Voice) (e : Edition) :=
  let p := if e.shared then e.deed.payer else r.payer
  Expense.active {r with payer:=p,signatures:=marks xs e} e.deed

def Live (r : Request) (xs : List Voice) (e : Edition) :=
  e.deed.duty.deal=(duty r).deal ∧ e.deed.duty.key=(duty r).key ∧
  e.deed.startAt.through r.x.asOf=true ∧ Signed xs e ∧
  (e.shared=true ∨ e.deed.duty≠duty r ∨ e.deed.payer=r.payer)

theorem live_iff (r xs e) : live r xs e=true ↔ Live r xs e := by
  cases b : e.shared <;> simp [live,Expense.active,Live,signed_iff,Expense.duty,and_assoc,b]

theorem witness {r xs e} (h : Live r xs e) : ∃ v∈xs,v.text=e := by
  obtain ⟨v,m,_,t,_⟩ := h.2.2.2.1 e.deed.duty.group.payers.one (by simp [Parties.Side.ids])
  exact ⟨v,m,t⟩

def prior (e : Edition) (d : Deed) : Edition := ⟨d,e.shared,none⟩

def chain (r : Request) (xs : List Voice) (e : Edition) :=
  match e.replaces with
  | none => true
  | some d => d.duty==duty r && d.payer==r.payer &&
      d.startAt.earlier e.deed.startAt && live r xs (prior e d)

def Chain (r : Request) (xs : List Voice) (e : Edition) :=
  ∀ d, e.replaces=some d → d.duty=duty r ∧ d.payer=r.payer ∧
    d.startAt.earlier e.deed.startAt=true ∧ Live r xs (prior e d)

theorem chain_iff (r xs e) : chain r xs e=true ↔ Chain r xs e := by
  cases h : e.replaces <;> simp [chain,Chain,h,live_iff,and_assoc]

def compatible (r : Request) (xs : List Voice) (e f : Edition) :=
  f.shared != e.shared || !live r xs f || f==e ||
    (e.replaces==some f.deed && f.replaces==none)

def Only (r : Request) (xs : List Voice) (e : Edition) :=
  ∀ f, f.shared=e.shared → Live r xs f →
    f=e ∨ (e.replaces=some f.deed ∧ f.replaces=none)

theorem only_iff (r xs e) :
    (xs.all fun v => compatible r xs e v.text)=true ↔ Only r xs e := by
  simp only [List.all_eq_true,compatible,Bool.or_eq_true,Bool.and_eq_true,
    bne_iff_ne,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,live_iff,beq_iff_eq,or_assoc]
  constructor
  · intro h f a g
    obtain ⟨v,m,rfl⟩ := witness g
    exact ((h v m).resolve_left (fun k => k a)).resolve_left (fun k => k g)
  intro h v _
  by_cases a : v.text.shared=e.shared
  · by_cases g : Live r xs v.text
    · exact .inr (.inr (h _ a g))
    exact .inr (.inl g)
  exact .inl a



def checkText (r : Request) (xs : List Voice) (e : Edition) :=
  fromAll r.x.c && r.full==.yes && decide (r.payer∈names r) &&
  e.deed.duty==duty r && e.deed.payer==r.payer && live r xs e &&
  chain r xs e && xs.all (fun v => compatible r xs e v.text)

structure Current (r : Request) (xs : List Voice) (e : Edition) : Prop where
  joint : fromAll r.x.c=true
  complete : r.full=.yes
  participant : r.payer∈names r
  identity : e.deed.duty=duty r
  payer : e.deed.payer=r.payer
  active : Live r xs e
  replaces : Chain r xs e
  alone : Only r xs e

theorem check_iff (r xs e) : checkText r xs e=true ↔ Current r xs e := by
  simp only [checkText,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    live_iff,chain_iff,only_iff,and_assoc]
  exact ⟨fun ⟨j,c,p,i,d,a,t,u⟩ => ⟨j,c,p,i,d,a,t,u⟩,
    fun h => ⟨h.joint,h.complete,h.participant,h.identity,h.payer,h.active,h.replaces,h.alone⟩⟩

def accepted (r : Request) (vs : List Voice) := checkText r (material r vs)

theorem accepted_iff (r vs e) : accepted r vs e=true ↔ Current r (material r vs) e :=
  check_iff ..

theorem uniqueText {r xs e f} (h : Current r xs e) (k : Current r xs f)
    (b : e.shared=f.shared) : e=f := by
  rcases h.alone f b.symm k.active with t|⟨u,_⟩
  · exact t.symm
  rcases k.alone e b h.active with t|⟨_,v⟩
  · exact t
  rw [v] at u
  contradiction

theorem allThree {r vs e} (h : accepted r vs e=true) (p) (m : p∈names r) :
    ∃ v, (v∈vs ∨ ∃ a∈r.signatures,legacy a=v) ∧ v.yes=true ∧ v.who=p ∧
      v.text=e ∧ v.stamp.through e.deed.startAt=true ∧
      e.deed.startAt.through r.x.asOf=true ∧ v.stamp.through r.x.asOf=true := by
  have k := (accepted_iff ..).mp h
  have i : p∈e.deed.duty.group.payers.ids := by rw [k.identity];exact m
  obtain ⟨v,b,g,t,u⟩ := k.active.2.2.2.1 p i
  have w := (recorded ..).mp b
  have a := k.active.2.2.1
  refine ⟨v,w.1,w.2.1,g,t,u,a,?_⟩
  simp only [Moment.through_iff] at u a ⊢
  omega

theorem missing {r vs e p} (m : p∈names r)
    (absent : ∀ v, (v∈vs ∨ ∃ a∈r.signatures,legacy a=v) → v.yes=true → v.who=p →
      v.text=e → v.stamp.through e.deed.startAt≠true) : accepted r vs e=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨v,i,y,w,t,u,_⟩ := allThree h p m
  exact absent v i y w t u

theorem noVoice {r : Request} {v : Voice} (vs)
    (h : v.who∉names r ∨ v.yes=false) : material r (v::vs)=material r vs := by
  rcases h with m|m <;> simp [material,List.filter,m]

theorem creditor {r : Request} {v : Voice} (vs)
    (f : Frame (duty r)) (m : v.who∈(duty r).group.holders.ids) :
    material r (v::vs)=material r vs :=
  noVoice vs (.inl fun i => f.2.2.1 _ i m)

theorem independent {r : Request} {v : Voice} (vs e)
    (f : Frame (duty r)) (m : v.who∈(duty r).group.holders.ids) :
    accepted r (v::vs) e=accepted r vs e := by
  simp only [accepted,creditor vs f m]

end Dogma.Plural.InsideShare
