import Dogma.CessionWithoutLetter
import Dogma.AuthorityThenPrior
import Dogma.CessionCopies
import Dogma.CessionAdditional

set_option autoImplicit false
namespace Dogma.Cession.CededRecords





structure Lot where
  r : Right
  m : Move
  c : Bargain
  revision : Key
  deriving DecidableEq, Repr

structure Grant where
  lot : Lot
  basis : Bargains.Voices
  byPact : Bargains.Rule
  byLaw : Option Bargains.Rule := none
  facts : Votes.Facts := {}

def calendar (g : Grant) :=
  AuthorityThen.legalTime g.basis g.byPact g.byLaw g.lot.m.date.pos

theorem calendar_iff (g) : calendar g = some g.lot.m.date ↔
    Bargains.day g.basis g.byPact g.byLaw = some g.lot.m.date.day := by
  simp only [calendar,AuthorityThen.legalTime,Functor.map,Option.map_eq_some]
  cases Bargains.day g.basis g.byPact g.byLaw <;> simp [Option.map]
  exact ⟨fun e => congrArg Moment.day e,fun e => by rw [e]⟩

def title (g : Grant) (cut : Moment) : Option Share :=
  let l := g.lot
  if calendar g = some l.m.date then
    match Votes.title l.r l.m cut l.c g.facts .prevent with
    | .shifted z => some z
    | _ => none
  else none

def Acquired (g : Grant) (cut : Moment) (s : Share) : Prop :=
  let l := g.lot
  (∃ a, (∃ p q, g.basis.give = some p ∧ g.basis.take = some q ∧ max p q = a) ∧
    Bargains.Trigger a l.m.date.day (g.byLaw.getD g.byPact)) ∧
  Votes.Permitted l.r l.m l.c.quantity g.facts ∧
  Change l.r ⟨l.m,.agreement l.c,some l.m.date⟩ cut true s

theorem title_iff (g cut s) : title g cut = some s ↔ Acquired g cut s := by
  have enough (h : Votes.Permitted g.lot.r g.lot.m g.lot.c.quantity g.facts) :
      Votes.lawfulSubject g.lot.r g.lot.m g.lot.c.quantity g.facts = true := by
    obtain ⟨a,_,⟨ps,b,_⟩,k⟩ := h
    exact (Votes.object_iff ..).mpr ⟨a,⟨ps,b⟩,k⟩
  have result (v : Result) :
      (match v with | .shifted z => some z | _ => none) = some s ↔
      v = .shifted s := by cases v <;> simp
  simp only [title,Acquired,← Bargains.passage,← calendar_iff]
  split
  · rename_i d
    rw [result,Votes.title_iff]
    simp [d]
    exact fun a _ => enough a
  · rename_i d
    simp [d]

theorem portion {g cut s} (h : Acquired g cut s) :
    Split g.lot.r g.lot.m g.lot.c.quantity s ∧
    s.acquired.b.units = g.lot.c.quantity ∧
    s.acquired.b.units + s.prior.b.units = g.lot.r.b.units ∧
    s.atDate = g.lot.m.date ∧ s.acquired.terms = g.lot.r.terms ∧
    (s.prior.b.units > 0 → Votes.Shareable g.lot.r g.facts) := by
  obtain ⟨_,⟨_,_,_,_,le,part⟩,_,_,_,_,_,_,_,_,sp⟩ := h
  change Split g.lot.r g.lot.m (min g.lot.r.b.units g.lot.c.quantity) s at sp
  rw [Nat.min_eq_right le] at sp
  have a := remains _ _ _ _ sp le
  refine ⟨sp,by rw [sp.2.1],a.1,sp.2.2.2,a.2.2.2.2.1,?_⟩
  intro pos
  rcases part with eq|part
  · rw [sp.1] at pos
    simp [eq] at pos
  exact part



structure Post where
  view : Mail.Reading := .writing
  letters : List (Lot × Mail.Letter) := []
  papers : List (Lot × Mail.Paper) := []
  complete : Evidence := .unknown

def selected {α : Type} (l : Lot) (xs : List (Lot × α)) :=
  (xs.filter fun z => z.1 == l).map Prod.snd

theorem selected_iff {α : Type} (l xs) (x : α) :
    x ∈ selected l xs ↔ (l,x) ∈ xs := by
  simp [selected,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩,⟨m,e⟩,k⟩
    change a = l at e
    change b = x at k
    exact e ▸ k ▸ m
  exact fun m => ⟨(l,x),⟨m,rfl⟩,rfl⟩

def box (l : Lot) (p : Post) : Mail.Box :=
  ⟨p.view,selected l p.letters,selected l p.papers⟩

def slice (l : Lot) : Right := {l.r with b := {l.r.b with units := l.c.quantity}}
def pass (l : Lot) : Item Mail.Action :=
  ⟨l.m.id,l.m.deal,l.m.date,.pass l.m (.agreement l.c) true⟩
def inquiry (l : Lot) (t : Moment) (p : Post) : Mail.WithoutLetter.Case :=
  ⟨slice l,box l p,t,[pass l],p.complete⟩
def state (l : Lot) (s : Share) : Mail.State :=
  {Mail.beginAt (slice l) with current := s.acquired, history := [l.m]}

theorem oneMove {g t s} (h : Acquired g t s) (b : Mail.Box) :
    Mail.review (slice g.lot) b t [pass g.lot] = some (state g.lot s) := by
  have sp := (portion h).1
  obtain ⟨_,⟨_,_,_,pos,_⟩,_,dt,same,_,kind,will,_⟩ := h
  have reflTime : g.lot.m.date.through g.lot.m.date = true := by simp [Moment.through_iff]
  have same' : Matches (slice g.lot) g.lot.m := same
  have grant : Change (slice g.lot) ⟨g.lot.m,.agreement g.lot.c,some g.lot.m.date⟩
      g.lot.m.date true (splitAt (slice g.lot) g.lot.m g.lot.c.quantity) := by
    refine ⟨⟨_,rfl,reflTime,reflTime⟩,reflTime,same',pos,kind,will,?_,rfl,?_⟩
    · exact Nat.lt_min.mpr ⟨pos,pos⟩
    · simp only [count,slice,Nat.min_self]
      exact (split_iff ..).mp rfl
  have changeOne : Mail.transfer (Mail.beginAt (slice g.lot)) g.lot.m
      (.agreement g.lot.c) true = some (state g.lot s) := by
    refine (Mail.step_iff ..).mpr ⟨_,grant,Nat.sub_self _,?_⟩
    rw [state,sp.2.1]
    rfl
  have step : Mail.next b (Mail.beginAt (slice g.lot)) (pass g.lot) =
      some (state g.lot s) := by
    have d : ((pass g.lot).deal != (Mail.beginAt (slice g.lot)).current.b.deal) = false := by
      change (g.lot.m.deal != g.lot.r.b.deal) = false
      simp [same.1]
    rw [Mail.next, d, if_neg (by decide)]
    simp only [pass,and_self,if_true]
    exact changeOne
  have time : (pass g.lot).time.through t = true := dt
  simp only [Mail.review,List.filter_cons,time,if_true,List.filter_nil]
  change Mail.run b (Mail.beginAt (slice g.lot)) [pass g.lot] = _
  rw [Mail.run,step]
  rfl

def debtor (l : Lot) (t : Moment) (p : Post) :=
  Mail.WithoutLetter.inspect (inquiry l t p)

theorem debtor_iff {g t s} (h : Acquired g t s) (p y) :
    debtor g.lot t p = some y ↔ p.complete = .yes ∧
      Mail.ConsistentDates (box g.lot p) g.lot.m t ∧
      y = Mail.WithoutLetter.answer (inquiry g.lot t p) (state g.lot s) g.lot.m := by
  have pos : 0 < s.acquired.b.units := by rw [(portion h).2.1]; exact h.2.1.2.2.2.1
  have dates : Mail.datesIn (box g.lot p) t [g.lot.m] = true ↔
      Mail.ConsistentDates (box g.lot p) g.lot.m t := by simp [Mail.chainDates]
  unfold debtor Mail.WithoutLetter.inspect
  simp only [inquiry,oneMove h,Option.some_bind]
  change (if p.complete = .yes ∧ 0 < s.acquired.b.units ∧
    Mail.datesIn (box g.lot p) t [g.lot.m] = true then
    some (Mail.WithoutLetter.answer (inquiry g.lot t p) (state g.lot s) g.lot.m)
    else none) = some y ↔ _
  rw [← dates]
  split
  · rename_i e
    exact ⟨fun w => ⟨e.1,e.2.2,(Option.some.inj w).symm⟩,
      fun w => congrArg some w.2.2.symm⟩
  · rename_i e
    exact ⟨(fun w => by cases w),fun w => (e ⟨w.1,pos,w.2.1⟩).elim⟩

theorem wait_iff {g t s p y} (h : Acquired g t s) (ans : debtor g.lot t p = some y) :
    y.mayWithhold = true ↔
    (¬∃ l, (g.lot,l) ∈ p.letters ∧ Mail.Effective p.view g.lot.m t l ∧
      l.fromParty = g.lot.m.old) ∧
    (¬∃ d, (g.lot,d) ∈ p.papers ∧ Mail.Proves g.lot.m t d) := by
  rw [((debtor_iff h ..).mp ans).2.2]
  change (!Mail.clear (box g.lot p) t g.lot.m) = true ↔ _
  simp only [Mail.WithoutLetter.delay,Mail.Demand.OldLetter,Mail.Demand.Shown,box,selected_iff]

end Dogma.Cession.CededRecords
