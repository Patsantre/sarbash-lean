import Dogma.Revival
set_option autoImplicit false
namespace Dogma.Edict.Revival

structure File where
  events : History
  debt : Bond
  due : Moment
  ways : List Way
  motives : List Trigger
  terms : Term
  nature : Bool
  refusals : List Refusal
  deriving Repr, DecidableEq

def before (f : File) (c : Moment) :=
  ongoing .inForce .debtor f.debt f.events.g f.ways f.motives c

def eligible (r : Rule) (f : File) (c s : Moment) :=
  f.refusals.any (accepted r f.events c s)

def result (v : Logic) (r : Rule) (f : File) (c s : Moment) :=
  follow v (before f c) (lifted f.events.g f.events.liftedBy c)
    (exclude f.terms f.nature) (eligible r f c s)

def Stopped (f : File) (c : Moment) :=
  PublicBar .inForce f.debt f.events.g f.ways c ∧
  ¬∃ x ∈ f.motives, Responsible .debtor f.events.g x

theorem ceased (f c) : before f c=.ceased ↔ Stopped f c := external ..

theorem addressed (r f c s) :
    eligible r f c s=true ↔ ∃ e ∈ f.refusals, Valid r f.events c s e := by
  simp only [eligible,List.any_eq_true,qualified]

theorem restored (v r f c s) :
    result v r f c s=.restored ↔ Stopped f c ∧
    lifted f.events.g f.events.liftedBy c=true ∧
    allow v (exclude f.terms f.nature) (eligible r f c s)=true := by
  rw [←ceased]
  have x : before f c=.ceased ∨ before f c=.retained ∨ before f c=.unaffected := by
    unfold before ongoing;split
    · exact .inr (.inr rfl)
    · split
      · exact .inr (.inl rfl)
      · exact .inl rfl
  unfold result
  cases lifted f.events.g f.events.liftedBy c <;>
    rcases x with x|x|x <;> simp [x,follow,verdict]
  split <;> simp

theorem bothConditions (r f c s) :
    result .each r f c s=.restored ↔ Stopped f c ∧
    lifted f.events.g f.events.liftedBy c=true ∧
    f.terms≠.bar ∧ f.nature=false ∧ ¬∃ e ∈ f.refusals,Valid r f.events c s e := by
  rw [restored,←addressed]
  cases a : f.terms <;> cases b : f.nature <;> cases d : eligible r f c s <;>
    simp [a,b,d,allow,exclude]

theorem exactly (r f c s) :
    result .each r f c s≠result .literal r f c s ↔ Stopped f c ∧
    lifted f.events.g f.events.liftedBy c=true ∧
    exclude f.terms f.nature≠eligible r f c s := by
  simp only [result,dispute,ceased]



def dueAfter (f : File) :=
  match f.terms with | .later x => x | _ => f.due

def content (f : File) (s : Status) :=
  if s.legal then some (f.debt,if s=.restored then dueAfter f else f.due) else none

theorem original (f b t) :
    content f .restored=some (b,t) ↔ b=f.debt ∧ t=dueAfter f := by
  simp [content,Status.legal]
  exact and_congr eq_comm eq_comm

inductive Finality where | revisable | unverified | fixed
  deriving Repr, DecidableEq



def mayMatter (v : Logic) (r : Rule) (f : File) (c s : Moment) :=
  before f c== .ceased && lifted f.events.g f.events.liftedBy c && !eligible r f c s &&
  decide (allow v (exclude f.terms f.nature) false≠allow v (exclude f.terms f.nature) true)

def finality (v : Logic) (r : Rule) (f : File) (c s : Moment) :=
  let endAt := deadline (first f.events r.startFrom) r.days
  if mayMatter v r f c s && r.asOf== .retrospective && s.earlier endAt
  then Finality.revisable else if mayMatter v r f c s then .unverified else .fixed

theorem contingency (v r f c s) :
    finality v r f c s=.revisable ↔
      Stopped f c ∧ lifted f.events.g f.events.liftedBy c=true ∧
      ¬(∃ e ∈ f.refusals,Valid r f.events c s e) ∧
      ((v=.each ∧ exclude f.terms f.nature=false) ∨ (v=.literal ∧ exclude f.terms f.nature=true)) ∧
      r.asOf=.retrospective ∧ s.earlier (deadline (first f.events r.startFrom) r.days)=true := by
  rw [←ceased,←addressed]
  have k (x : Bool) : allow v x false≠allow v x true ↔
      ((v=.each ∧ x=false) ∨ (v=.literal ∧ x=true)) := by
    cases v <;> cases x <;> decide
  have mark : finality v r f c s=.revisable ↔
      mayMatter v r f c s=true ∧ r.asOf=.retrospective ∧
        s.earlier (deadline (first f.events r.startFrom) r.days)=true := by
    cases h : mayMatter v r f c s <;> simp [finality,h]
  rw [mark]
  simp [mayMatter,Bool.and_eq_true,k,and_assoc]

theorem final_iff (v r f c s) :
    finality v r f c s=.fixed ↔ mayMatter v r f c s=false := by
  cases h : mayMatter v r f c s <;> simp [finality,h] <;> split <;> decide

theorem learned {r f c s u} (early : eligible r f c s=true)
    (after : s.through u=true) : eligible r f c u=true := by
  obtain ⟨e,h,a,b,d,k,l,m,n,i,j,o,p,q,x,y,z⟩ := (addressed ..).mp early
  have trans (g : Moment) (h : g.through s=true) : g.through u=true := by
    rw [Moment.through_iff] at h after ⊢; omega
  exact (addressed ..).mpr ⟨e,h,a,b,trans _ d,k,l,m,n,i,j,o,p,trans _ q,x,y,z⟩

theorem stable (v r f c s u) (final : finality v r f c s=.fixed) (later : s.through u=true) :
    result v r f c u=result v r f c s := by
  have h := (final_iff ..).mp final
  cases e : eligible r f c s
  · simp only [result,e]
    cases eligible r f c u
    · rfl
    simp only [mayMatter,e] at h
    cases p : before f c <;> cases l : lifted f.events.g f.events.liftedBy c <;>
      simp only [p,l] at h <;> try rfl
    cases v <;> cases w : exclude f.terms f.nature <;> rw [w] at h <;>
      first | rfl | contradiction | exact False.elim (by revert h; decide)
  · simp only [result,learned e later,e]



def Complete (r : Rule) (f : File) (c s : Moment) :=
  ∀ e ∈ f.refusals, ∀ u, s.through u=true → Valid r f.events c u e → e.known.through s=true

theorem certified (v r f c s u) (k : c.through s=true) (next : s.through u=true)
    (all : Complete r f c s) : result v r f c u=result v r f c s := by
  have e : eligible r f c u=eligible r f c s := by
    refine Bool.eq_iff_iff.mpr ⟨?_,fun h => learned h next⟩
    intro ok
    obtain ⟨x,mem,h⟩ := (addressed ..).mp ok
    have w := all x mem u next h
    obtain ⟨a,b,_,d,g,m,n,i,j,l,p,_,q,y,z⟩ := h
    exact (addressed ..).mpr ⟨x,mem,a,b,k,d,g,m,n,i,j,l,p,w,q,y,z⟩
  simp only [result,e]

def output (v : Logic) (r : Rule) (f : File) (c s : Moment) :=
  if c.through s && coherent f.events && valid f.events.g &&
    f.events.g.target==f.debt && f.events.g.id==f.events.liftedBy.order &&
    f.events.g.starts.earlier f.events.liftedBy.since
  then some (result v r f c s,content f (result v r f c s),finality v r f c s)
  else none
theorem answer (v r f c s z) :
    output v r f c s=some z ↔
    c.through s=true ∧ coherent f.events=true ∧ valid f.events.g=true ∧
    f.events.g.target=f.debt ∧ f.events.g.id=f.events.liftedBy.order ∧
    f.events.g.starts.earlier f.events.liftedBy.since=true ∧
    (result v r f c s,content f (result v r f c s),finality v r f c s)=z := by
  simp [output,and_assoc]
end Dogma.Edict.Revival
