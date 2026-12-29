import Dogma.WhoByConduct




set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Plural.Formation.Originating

structure Text where
  number : Key
  event : Episode
  terms : Statute
  people : List Person
  facts : List Fact
  deriving Repr, DecidableEq

structure Choice where
  who : Person
  text : Text
  accepts : Bool
  deriving Repr, DecidableEq

structure Case where
  facts : EvidenceFile
  law : Statute
  offer : Statute
  version : Key
  votes : List Choice

def text (c : Case) : Text :=
  ⟨c.version,c.facts.event,c.offer,c.facts.people,c.facts.record⟩

def proposal (c : Case) := enumerate c.facts c.offer
def included (c : Case) (p : Person) :=
  (proposal c).any (fun a => a.1 == p || a.2 == p)
def Participates (c : Case) (p : Person) :=
  ∃ d k, Selects c.facts c.offer d k ∧ (d = p ∨ k = p)

theorem included_iff (c p) : included c p = true ↔ Participates c p := by
  simp only [included,proposal,List.any_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨d,k⟩,a,m⟩
    exact ⟨d,k,(entries ..).mp a,m⟩
  · rintro ⟨d,k,s,t⟩
    exact ⟨(d,k),(entries ..).mpr s,t⟩

def signed (c : Case) :=
  Many.distinct (c.votes.map Choice.who) &&
    c.votes.all (fun x => included c x.who && x.accepts && x.text == text c) &&
    c.facts.people.all (fun p => !(included c p) || decide (p ∈ c.votes.map Choice.who))

def Agreed (c : Case) :=
  Many.Distinct (c.votes.map Choice.who) ∧
  (∀ x ∈ c.votes, Participates c x.who ∧ x.accepts = true ∧ x.text = text c) ∧
  ∀ p ∈ c.facts.people, Participates c p → p ∈ c.votes.map Choice.who

theorem agreed_iff (c) : signed c = true ↔ Agreed c := by
  have imp (a b : Bool) : ((!a || b)=true) ↔ (a=true → b=true) := by
    cases a <;> cases b <;> decide
  simp only [signed,Agreed,Many.distinct_iff,List.all_eq_true,Bool.and_eq_true,
    imp,included_iff,beq_iff_eq,decide_eq_true_eq,and_assoc]

structure Answer where
  imposed : Option (List Endpoints)
  chosen : Option (List Endpoints)
  deriving DecidableEq, Repr

def assess (c : Case) : Answer :=
  ⟨parties c.facts c.law,if signed c then parties c.facts c.offer else none⟩

theorem byRule (c d k) :
    (∃ ps, (assess c).imposed = some ps ∧ (d,k) ∈ ps) ↔
      Proper c.facts c.law ∧ Selects c.facts c.law d k := parties_iff ..

theorem byConsent (c d k) :
    (∃ ps, (assess c).chosen = some ps ∧ (d,k) ∈ ps) ↔
      Agreed c ∧ Proper c.facts c.offer ∧ Selects c.facts c.offer d k := by
  change (∃ ps, (if signed c then parties c.facts c.offer else none) = some ps ∧ _) ↔ _
  rw [← agreed_iff,← parties_iff]
  cases signed c <;> simp

theorem itsOwn {c ds} (h : (assess c).chosen = some ds) {d k}
    (m : (d,k) ∈ ds) {p} (side : d = p ∨ k = p) :
    Choice.mk p (text c) true ∈ c.votes := by
  obtain ⟨a,_,s⟩ := (byConsent c d k).mp ⟨_,h,m⟩
  have b : p ∈ c.facts.people := by
    rcases side with rfl|rfl
    · exact s.2.1
    · exact s.2.2.1
  obtain ⟨x,w,e⟩ := List.mem_map.mp (a.2.2 _ b ⟨d,k,s,side⟩)
  obtain ⟨_,f,g⟩ := a.2.1 x w
  rw [← e,← f,← g]
  exact w

theorem remove {c ds d k p} (h : (assess c).chosen = some ds) (m : (d,k) ∈ ds)
    (s : d = p ∨ k = p) (ys : List Choice) (no : Choice.mk p (text c) true ∉ ys) :
    let z := {c with votes:=ys}
    (assess z).imposed = (assess c).imposed ∧ (assess z).chosen = none := by
  let z := {c with votes:=ys}
  refine ⟨rfl,?_⟩
  have u : (assess z).chosen = none := by
    cases e : (assess z).chosen with
    | none => rfl
    | some ps =>
      have a := (byConsent c d k).mp ⟨_,h,m⟩
      have eq : parties c.facts c.offer = some ds := by
        simpa only [assess,if_pos ((agreed_iff ..).mpr a.1)] using h
      have t : signed z = true := by
        cases y : signed z
        · simp [assess,y] at e
        · rfl
      have w : (assess z).chosen = some ds := by
        change (if signed z then parties c.facts c.offer else none) = _
        rwa [if_pos t]
      exact False.elim (no (itsOwn w m s))
  exact u

theorem noWish (c wishes) :
    assess {c with facts:={c.facts with willing:=wishes}} = assess c := rfl

theorem sameLaw (c other changes edition) :
    (assess {c with votes:=changes,offer:=other,version:=edition}).imposed =
      (assess c).imposed := rfl

theorem creditSigned {z k f} (v : credit z k = some f) {d p}
    (w : external f d p = true) :
    (d,k.version) ∈ k.signatures ∧ (p,k.version) ∈ k.signatures := by
  obtain ⟨_,_,_,e,_,rfl⟩ := (voluntary ..).mp v
  obtain ⟨m,n⟩ := (endpoints ..).mp w
  exact ⟨e _ (Joint.append.mpr (.inl m)),e _ (Joint.append.mpr (.inr n))⟩

end Dogma.Plural.Formation.Originating
