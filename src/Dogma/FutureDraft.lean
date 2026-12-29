import Dogma.FutureDescriptionTitle





set_option autoImplicit false
namespace Dogma.Cession.Prospect.FutureDescription.Draft
open Individual Named.General.Sums

structure Origin where
  seller : Person
  project : Deal
  born : Moment

structure File where
  terms : Agreement
  project : Option Deal
  sources : List Origin
  sourcesComplete : Bool
  versions : List Version
  textComplete : Bool

def relevant (a : Agreement) (d : Deal) (b : Origin) :=
  b.seller == a.seller && b.project == d && b.born.through a.agreed

def rule (f : File) : Result Unit :=
  match f.project with
  | none => .stop (.ask .source)
  | some d =>
    if !f.sourcesComplete then .stop (.ask .origin) else
    match f.sources.filter (relevant f.terms d) with
    | [] => .ok ()
    | [b] => if b.born == f.terms.agreed then .stop (.ask .chronology) else .stop .outside
    | _::_::_ => .stop (.ask .chronology)

def Prospective (f : File) :=
  f.sourcesComplete = true ∧ ∃ d, f.project = some d ∧
    ∀ b ∈ f.sources, b.seller = f.terms.seller → b.project = d →
      b.born.through f.terms.agreed = false

theorem absent (f : File) (d : Deal) :
    f.sources.filter (relevant f.terms d) = [] ↔
    ∀ b ∈ f.sources, b.seller = f.terms.seller → b.project = d →
      b.born.through f.terms.agreed = false := by
  constructor
  · intro e b m s p
    apply Bool.eq_false_iff.mpr
    intro t
    have h : b ∈ f.sources.filter (relevant f.terms d) :=
      List.mem_filter.mpr ⟨m,by simp [relevant,s,p,t]⟩
    rw [e] at h
    exact List.not_mem_nil _ h
  · intro h
    cases e : f.sources.filter (relevant f.terms d) with
    | nil => rfl
    | cons b bs =>
      have m := List.mem_filter.mp (show b ∈ f.sources.filter (relevant f.terms d) by rw [e]; simp)
      have r := m.2
      simp only [relevant,Bool.and_eq_true,beq_iff_eq] at r
      rw [h b m.1 r.1.1 r.1.2] at r
      cases r.2

theorem rule_iff (f) : rule f = .ok () ↔ Prospective f := by
  unfold Prospective
  simp only [← absent]
  cases e : f.project with
  | none => simp [rule,e]
  | some d =>
    cases c : f.sourcesComplete <;> simp [rule,e,c]
    cases f.sources.filter (relevant f.terms d) with
    | nil => simp
    | cons b bs => cases bs <;> simp
                   split <;> simp

def signedWay (f : File) : Result Way :=
  if !f.textComplete then .stop (.ask .original) else
  match f.versions.filter (current f.terms) with
  | [] => .stop (.fails .missing)
  | [v] => if v.assented == some true then .ok v.way else .stop (.ask .assent)
  | _::_::_ => .stop (.ask .versions)

def Original (f : File) (w : Way) :=
  f.textComplete = true ∧ ∃ v, f.versions.filter (current f.terms) = [v] ∧
    v.assented = some true ∧ v.way = w

theorem signedWay_iff (f w) : signedWay f = .ok w ↔ Original f w := by
  cases h : f.textComplete <;> simp [signedWay,h,Original]
  cases f.versions.filter (current f.terms) with
  | nil => simp
  | cons v vs => cases vs <;> simp
                 split <;> simp_all



def stated : Way → Bool
  | .words d _ _ => decide (d ≠ {seller:=d.seller})
  | .onlyLive | .register _ _ => true

def examine (f : File) :=
  nextStep (rule f) fun _ => nextStep (signedWay f) fun w =>
    if stated w then .ok w else .stop (.fails .empty)

theorem examine_iff (f w) :
    examine f = .ok w ↔ Prospective f ∧ Original f w ∧ stated w = true := by
  simp only [examine,next_ok,signedWay_iff]
  constructor
  · rintro ⟨⟨⟩,r,v,s,e⟩
    split at e <;> simp_all [rule_iff]
  · rintro ⟨r,s,h⟩
    exact ⟨(),(rule_iff _).mpr r,w,s,by simp [h]⟩

def Continuation (f : File) (i : Input) :=
  f.terms = i.terms ∧ f.project = some i.target.right.b.deal ∧
  f.textComplete = i.textComplete ∧ f.versions.filter (current f.terms) = originals i

theorem preserves (f i) (h : Continuation f i) : signedWay f = signed i := by
  simp only [signedWay,signed,h.2.2.1,h.2.2.2]
  rfl



theorem can_check (f i r q) (h : Continuation f i) (p : Prospective f) :
    assess i r = .ok q ↔
    Applies i ∧ (∃ w, examine f = .ok w ∧ ∃ t,
      deadline i r = some t ∧ Prepared i r t w q) ∧
      Data i q.clause ∧ UniqueTarget i q := by
  rw [assess_iff]
  constructor
  · rintro ⟨⟨a,w,s,t,k,b⟩,x,y⟩
    refine ⟨a,⟨w,(examine_iff ..).mpr ⟨p,(signedWay_iff ..).mp ?_,?_⟩,t,k,b⟩,x,y⟩
    · rw [preserves _ _ h,signed_iff]
      exact s
    · cases w with
      | register | onlyLive => rfl
      | words d z c =>
        change q = form i r t .described d z c at b
        subst q
        exact decide_eq_true y.1.2
  · rintro ⟨a,⟨w,s,t,k,b⟩,x,y⟩
    refine ⟨⟨a,w,(signed_iff ..).mp ?_,t,k,b⟩,x,y⟩
    rw [← preserves _ _ h,signedWay_iff]
    exact ((examine_iff ..).mp s).2.1

theorem necessary (f i r q) (p : Prospective f) (h : Continuation f i)
    (done : Complies i r q) : ∃ w, examine f = .ok w ∧ Signed i w := by
  obtain ⟨_,⟨w,e,_⟩,_⟩ := (can_check f i r q h p).mp ((assess_iff ..).mpr done)
  refine ⟨w,e,(signed_iff ..).mp ?_⟩
  rw [← preserves _ _ h,signedWay_iff]
  exact ((examine_iff ..).mp e).2.1

theorem title_needs_text (f i r p u) (scope : Prospective f) (h : Continuation f i)
    (moved : title i r p = some u) : ∃ w, examine f = .ok w ∧ Signed i w := by
  obtain ⟨q,c,_⟩ := (title_iff ..).mp moved
  exact necessary f i r q scope h c

end Dogma.Cession.Prospect.FutureDescription.Draft
