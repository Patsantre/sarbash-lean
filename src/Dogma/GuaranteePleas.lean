import Dogma.GuaranteeAutonomy
import Dogma.GuaranteeAllKinds




set_option autoImplicit false
namespace Dogma.Guarantee.Autonomy.Pleas
open Certificate (Paper)

structure Plea where
  key : Key
  source : Origin
  pact : Key
  failure : Evidence
  principalPlea : Bool
  deriving DecidableEq, Repr

def asOne (d : Paper) (p : Plea) : Objection :=
  ⟨p.key,p.source,p.failure,decide (p.pact ∈ d.text.relatedAgreements),
    d.text.requiredFacts,p.principalPlea⟩
def mayUse (v : Reading) (d : Paper) (p : Plea) := eligible v (asOne d p)

theorem written (d p) :
    (mayUse .text d p=true ↔ p.key ∈ d.text.requiredFacts) ∧
    (mayUse .strictOrigin d p=true ↔ p.key ∈ d.text.requiredFacts ∧ p.source=.own) := by
  simp [mayUse,eligible,asOne]



def observed (ps : List Plea) (k : Key) (b : Bool) :=
  ps.all (fun p => p.key != k || p.failure.allows b)

theorem observed_iff (ps k b) : observed ps k b=true ↔
    ∀ p ∈ ps, p.key=k → p.failure.allows b=true := by
  simp only [observed,List.all_eq_true,Bool.or_eq_true,bne_iff_ne]
  constructor
  · exact fun h p m r => (h p m).resolve_left (fun u => u r)
  · intro h p m
    by_cases x : p.key=k
    · exact .inr (h p m x)
    · exact .inl x

def Consistent (ps : List Plea) (a : Key → Bool) :=
  ∀ p ∈ ps, p.failure.allows (a p.key)=true
def closed (ps : List Plea) :=
  ps.all fun p => observed ps p.key false || observed ps p.key true
def fill (ps : List Plea) (add : Option Key) (k : Key) :=
  add==some k || !observed ps k false

theorem anyValue {ps a} (h : Consistent ps a) (k) : observed ps k (a k)=true := by
  rw [observed_iff]
  rintro p m rfl; exact h p m

theorem construct {ps} (h : closed ps=true) (add)
    (force : ∀ k, add=some k → observed ps k true=true) :
    Consistent ps (fill ps add) := by
  intro p m
  have a := Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp h p m)
  have u : observed ps p.key (fill ps add p.key)=true := by
    by_cases k : add=some p.key
    · simp [fill,k,force _ k]
    · have m : (add==some p.key)=false := Bool.eq_false_iff.mpr (by simp [k])
      cases l : observed ps p.key false <;> simp [fill,m,l] at a ⊢ <;> assumption
  exact (observed_iff ..).mp u p m rfl

theorem closed_iff (ps) : closed ps=true ↔ ∃ a, Consistent ps a := by
  constructor
  · intro h; exact ⟨_,construct h none (by simp)⟩
  · rintro ⟨a,g⟩
    simp only [closed,List.all_eq_true,Bool.or_eq_true]
    intro p _
    have u := anyValue g p.key
    cases k : a p.key with
    | false => rw [k] at u;exact .inl u
    | true => rw [k] at u;exact .inr u

def bars (v : Reading) (d : Paper) (ps : List Plea) (a : Key → Bool) :=
  ps.any fun p => mayUse v d p && a p.key

def possible (v : Reading) (d : Paper) (ps : List Plea) (b : Bool) :=
  closed ps &&
  if b then ps.any (fun p => mayUse v d p && observed ps p.key true)
  else ps.all (fun p => !mayUse v d p || observed ps p.key false)

theorem bar_iff (v d ps a) :
    bars v d ps a=true ↔ ∃ p ∈ ps, mayUse v d p=true ∧ a p.key=true := by
  simp [bars,List.any_eq_true]

theorem possible_iff (v d ps b) :
    possible v d ps b=true ↔ ∃ a, Consistent ps a ∧ bars v d ps a=b := by
  cases b
  · simp only [possible,Bool.false_eq_true,if_false,Bool.and_eq_true,
      List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
    constructor
    · rintro ⟨u,h⟩
      refine ⟨_,construct u none (by simp),Bool.eq_false_iff.mpr ?_⟩
      rw [ne_eq,bar_iff]
      rintro ⟨p,m,k,y⟩
      have f := (h p m).resolve_left (by simp [k])
      simp [fill,f] at y
    · rintro ⟨a,r,g⟩
      refine ⟨(closed_iff ..).mpr ⟨a,r⟩,?_⟩
      intro p m
      cases k : mayUse v d p
      · exact .inl rfl
      · have u := anyValue r p.key
        cases y : a p.key with
        | false => rw [y] at u; exact .inr u
        | true => have h := (bar_iff ..).mpr ⟨p,m,k,y⟩;simp [g] at h
  · simp only [possible,if_true,Bool.and_eq_true,List.any_eq_true]
    constructor
    · rintro ⟨u,p,m,k,y⟩
      exact ⟨_,construct u (some p.key) (by intro l g;cases g;exact y),
        (bar_iff ..).mpr ⟨p,m,k,by simp [fill]⟩⟩
    · rintro ⟨a,r,g⟩
      obtain ⟨p,m,k,y⟩ := (bar_iff ..).mp g
      exact ⟨(closed_iff ..).mpr ⟨a,r⟩,p,m,k,by simpa [y] using anyValue r p.key⟩

def resolutions (v : Reading) (d : Paper) (ps : List Plea) (due : Nat) :=
  ([false,true].filter (possible v d ps)).map fun b => (b,if b then 0 else due)

theorem results (v d ps due b n) : (b,n) ∈ resolutions v d ps due ↔
    (∃ a, Consistent ps a ∧ bars v d ps a=b) ∧ n=(if b then 0 else due) := by
  simp only [resolutions,List.mem_map,List.mem_filter,Prod.mk.injEq,possible_iff]
  constructor
  · rintro ⟨_,⟨_,g⟩,rfl,rfl⟩;exact ⟨g,rfl⟩
  · rintro ⟨h,rfl⟩;exact ⟨b,⟨by cases b <;> simp,h⟩,rfl,rfl⟩

theorem notImported {d ps due n} (h : (true,n) ∈ resolutions .text d ps due) :
    ∃ p ∈ ps, p.key ∈ d.text.requiredFacts ∧ p.failure.allows true=true := by
  obtain ⟨⟨a,c,r⟩,_⟩ := (results ..).mp h
  obtain ⟨p,k,m,e⟩ := (bar_iff ..).mp r
  exact ⟨p,k,(written ..).1.mp m,by simpa [e] using c p k⟩

theorem single (v d p due n) :
    (p.principalPlea,n) ∈ outcomes v (asOne d p) due ↔
    ∃ b, (b,n) ∈ resolutions v d [p] due := by
  simp only [outcomes,List.mem_map,Prod.mk.injEq,Evidence.option_iff,asOne]
  constructor
  · rintro ⟨x,j,_,rfl⟩
    let a : Key → Bool := fun _ => x
    refine ⟨bars v d [p] a,(results ..).mpr ⟨⟨a,?_,rfl⟩,?_⟩⟩
    · simpa [Consistent,a] using j
    · simp [bars,mayUse,asOne,a]
  · rintro ⟨b,k⟩
    obtain ⟨⟨a,h,rfl⟩,rfl⟩ := (results ..).mp k
    exact ⟨a p.key,h p (by simp),True.intro,by simp [bars,mayUse,asOne]⟩

def checked (v : Reading) (d : Paper) (ps : List Plea) (issuer : Person)
    (marks : List Certificate.Attestation) (e : Evidence) (history : Obligations.IndependentGuarantee.Case Key Person)
    (t : Moment) :=
  match Certificate.inspect d issuer marks e history t with
  | some (.nominal n) => some (resolutions v d ps n)
  | _ => none

theorem check_iff (v d ps issuer marks e history t b n) :
    (∃ xs, checked v d ps issuer marks e history t=some xs ∧ (b,n) ∈ xs) ↔
    ∃ due, Certificate.inspect d issuer marks e history t=some (.nominal due) ∧
      (∃ a, Consistent ps a ∧ bars v d ps a=b) ∧ n=(if b then 0 else due) := by
  unfold checked
  cases Certificate.inspect d issuer marks e history t with
  | none => simp
  | some k => cases k <;> simp [results]

end Dogma.Guarantee.Autonomy.Pleas
