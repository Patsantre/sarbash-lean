import Dogma.Renewal
set_option autoImplicit false
namespace Dogma.Renewal



inductive Fallback where | noOther | amendment | inAddition
  deriving Repr, DecidableEq

inductive Effect where | original | revised | both | substituted
  deriving Repr, DecidableEq

def effect (r : Reading) (p : Pact) (c : Moment) (f : Fallback) :=
  if renew r p c then Effect.substituted else
  match f with
  | .noOther => Effect.original
  | .amendment => Effect.revised
  | .inAddition => Effect.both

def modified (p : Pact) :=
  {p.first with due:=p.second.due,kind:=p.second.kind,b:={p.first.b with
    units:=p.second.b.units,object:=p.second.b.object,conduct:=p.second.b.conduct}}

def enforce (p : Pact) : Effect → List Terms
  | .original => [p.first]
  | .revised => [modified p]
  | .both => [p.first,p.second]
  | .substituted => [p.second]

theorem effects (r p c f) :
    (effect r p c f=.substituted ↔ renew r p c=true) ∧
    (effect r p c f=.revised ↔ renew r p c=false ∧ f=.amendment) ∧
    (effect r p c f=.both ↔ renew r p c=false ∧ f=.inAddition) ∧
    (effect r p c f=.original ↔ renew r p c=false ∧ f=.noOther) := by
  cases h : renew r p c <;> cases f <;> simp [effect,h]

theorem superseded (p : Pact) (g : Different p.first p.second) :
    p.first≠modified p ∧ p.first≠p.second := by
  have h : Different p.first (modified p) := g
  have k (b : Terms) (w : Different p.first b) : p.first≠b := by
    intro e;rw [←e] at w;simp [Different] at w
  exact ⟨k _ h,k _ g⟩

theorem oldTerms (p a) (g : Different p.first p.second) :
    p.first ∉ enforce p a ↔ a=.revised ∨ a=.substituted := by
  obtain ⟨x,y⟩ := superseded p g
  cases a <;> simp [enforce,x,y]

theorem oldNumber (p a) (ne : p.first.b.key≠p.second.b.key) :
    p.first.b.key ∉ (enforce p a).map (fun z => z.b.key) ↔ a=.substituted := by
  cases a <;> simp [enforce,modified,ne]



namespace Trials
def old : Terms := ⟨(Cession.Trials.claim 100).b,.loan,⟨3,0⟩⟩
def after : Terms := {old with b:={old.b with key:=8},due:=⟨5,0⟩}
def signature (x : Person) (a b : Terms) : Speech := ⟨x,a,b,⟨2,1⟩,true,true,⟨2,0⟩⟩
def bothSign (a b : Terms) : Pact :=
  ⟨a,b,⟨2,1⟩,signature 2 a b,signature 3 a b,true,true,false,false⟩
def byTime := bothSign old after
def service := bothSign old {after with kind:=.service,b:={after.b with object:=.service 14,units:=1}}
def lease := bothSign
  {old with kind:=.ownership,b:={old.b with object:=.thing 9,units:=1}}
  {after with kind:=.use,b:={after.b with object:=.thing 9,units:=1},due:=old.due}
def silent (p : Pact) := {p with fromCreditor:={p.fromCreditor with displaces:=false}}
def cut := byTime.effective

theorem twoViews :
    effect .broad byTime cut .noOther=.substituted ∧
    effect .strict byTime cut .noOther=.original ∧
    effect .strict byTime cut .amendment=.revised ∧
    effect .broad (silent byTime) cut .amendment=.revised ∧
    effect .broad (silent service) cut .inAddition=.both ∧
    effect .strict service cut .noOther=.substituted ∧
    effect .strict lease cut .noOther=.substituted ∧
    effect .strict lease ⟨2,0⟩ .noOther=.original ∧
    renew .strict {lease with barred:=true} cut=false ∧
    renew .broad {lease with unsuitable:=true} cut=false ∧
    renew .broad {lease with second:={lease.second with b:={lease.second.b with creditor:=8}}} cut=false ∧
    renew .broad {byTime with second:={after with due:=old.due}} cut=false ∧
    renew .strict {service with first:={old with b:={old.b with units:=0}}} cut=false := by
  repeat' first | apply And.intro | rfl

theorem unknown :
    Evidence.conclude (scenarios .strict service cut .yes .unknown) id=.unknown ∧
    Evidence.conclude (scenarios .broad byTime cut .yes .no) id=.no ∧
    Evidence.conclude (scenarios .strict byTime cut .yes .unknown) id=.no ∧
    Evidence.conclude (scenarios .strict service cut .yes .yes) id=.yes ∧
    Evidence.conclude (scenarios .strict service cut .yes .conflict) id=.conflict := by
  repeat' first | apply And.intro | rfl



open Personal.Amend
def delay : Change := ⟨7,2,⟨100,after.due.day⟩,true,false⟩
theorem sameTerms :
    old ∉ enforce byTime (effect .strict byTime cut .amendment) ∧
    old ∉ enforce byTime (effect .broad byTime cut .amendment) ∧
    (enforce byTime .revised).map (·.b.key)=[7] ∧
    (enforce byTime .substituted).map (·.b.key)=[8] ∧
    terms .whole ⟨100,old.due.day⟩ delay {} [] 2 2=(⟨100,5⟩,⟨100,3⟩) := by
  have g : Different byTime.first byTime.second := Or.inr (Or.inr (Or.inr (Or.inr (by decide))))
  exact ⟨(oldTerms _ .revised g).mpr (Or.inl rfl),(oldTerms _ .substituted g).mpr (Or.inr rfl),
    rfl,rfl,rfl⟩
end Trials
end Dogma.Renewal
