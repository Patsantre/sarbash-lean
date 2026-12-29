import Dogma.SignatureUseChange
import Dogma.Performance





set_option autoImplicit false
namespace Dogma.Faith.Negotiations.PriceUse
open SignatureUse (Together Outcome Realized Signed Cited Report)
open Interest (File Admissible Entered)

inductive Aim where
  | profitByReading | expediteSignature | helpAnother
  deriving DecidableEq, Repr

structure Price where
  original : Nat
  claimed : Nat
  beneficiary : Person
  deriving DecidableEq, Repr

def Price.extra (p : Price) (who : Person) : Nat :=
  if p.beneficiary = who then p.claimed - p.original else 0

theorem extra_iff (p : Price) (who : Person) (n : Nat) :
    p.extra who = n ↔
      (p.beneficiary = who ∧ p.original < p.claimed ∧ p.original + n = p.claimed) ∨
      ((p.beneficiary ≠ who ∨ p.claimed ≤ p.original) ∧ n = 0) := by
  unfold Price.extra
  split <;> rename_i e <;> simp [e] <;> omega







structure Input where
  file : File
  recognition : Evidence
  aims : List Aim
  permitted : Evidence
  price : Price
  payment : Option (Item Delivery)
  deriving DecidableEq, Repr


def planned (x : Input) := decide (Aim.profitByReading ∈ x.aims)
def own (x : Input) := decide (0 < x.price.extra x.file.c.left)
def ForWriter (x : Input) : Prop :=
  x.price.original < x.price.claimed ∧ x.price.beneficiary = x.file.c.left

theorem own_iff (x : Input) : own x = true ↔ ForWriter x := by
  simp only [own, decide_eq_true_eq, Price.extra, ForWriter]
  split <;> rename_i e <;> simp [e] <;> omega



def receipt (x : Input) : Option (Person × Nat) := do
  let t ← x.payment
  match t.what.object with
  | .money _ =>
    if t.deal = x.file.c.deal ∧ t.time.through x.file.cut = true ∧ 0 < t.what.units then
      some (t.what.recipient, t.what.units)
    else none
  | _ => none

theorem receipt_iff (x : Input) (p : Person) (n : Nat) :
    receipt x = some (p,n) ↔ ∃ t currency, x.payment = some t ∧
      t.what.object = .money currency ∧ t.deal = x.file.c.deal ∧
      t.time.through x.file.cut = true ∧ 0 < t.what.units ∧
      t.what.recipient = p ∧ t.what.units = n := by
  cases h : x.payment with
  | none => simp [receipt, h]
  | some t =>
    cases o : t.what.object <;> simp [receipt, h, o, and_assoc]



def edition (f : File) (k : Bool) : File :=
  {f with accepted := if k then f.accepted else none}

theorem entered_iff (f : File) (k : Bool) :
    Entered (edition f k) ↔ k = true ∧ Entered f := by
  cases k
  · simp [edition, Interest.Entered]
  · exact (and_iff_right rfl).symm

theorem linked_iff (f : File) (k : Bool) :
    Realized (edition f k) ↔ k = true ∧ Realized f := by
  cases k
  · simp [SignatureUse.Realized, entered_iff]
  · exact (and_iff_right rfl).symm

structure Answer where


  recognized : Bool
  hidden : Bool
  draft : Findings
  linked : Bool
  result : Outcome
  deriving DecidableEq, Repr

private def selectRows (x : Input) (s k : Bool) : List Answer :=
  ((SignatureUse.evaluate (edition x.file k) s).getD []).bind fun r =>
    (r.outcomes.filter fun v => v.gain == (r.linkedUse && own x)).map fun v =>
      ⟨k,r.hidden,r.draft,r.linkedUse,v⟩



def evaluate (x : Input) (s : Bool) : Option (List Answer) :=
  if Interest.usable x.file then some (x.recognition.options.bind (selectRows x s))
  else none

def Possible (x : Input) (s : Bool) (a : Answer) : Prop :=
  ∃ rows, evaluate x s = some rows ∧ a ∈ rows

private theorem selected (x : Input) (s k : Bool) (a : Answer) :
    a ∈ selectRows x s k ↔ a.recognized = k ∧
      Together (edition x.file k) s a.hidden a.draft a.linked a.result ∧
      a.result.gain = (a.linked && own x) := by
  unfold selectRows
  rw [Joint.collect]
  constructor
  · rintro ⟨⟨h,d,r,os⟩,hr,mem⟩
    obtain ⟨v,p,rfl⟩ := List.mem_map.mp mem
    obtain ⟨mv,ev⟩ := List.mem_filter.mp p
    cases eq : SignatureUse.evaluate (edition x.file k) s with
    | none => simp [eq] at hr
    | some rs => exact ⟨rfl, ⟨rs, os, eq, by simpa [eq] using hr, mv⟩, (beq_iff_eq ..).mp ev⟩
  · rintro ⟨rfl, ⟨rs,os,eq,mr,mv⟩, ev⟩
    exact ⟨⟨a.hidden,a.draft,a.linked,os⟩, by simpa [eq] using mr,
      List.mem_map.mpr ⟨a.result,List.mem_filter.mpr ⟨mv,(beq_iff_eq ..).mpr ev⟩,rfl⟩⟩


theorem old_iff (x : Input) (s : Bool) (a : Answer) :
    Possible x s a ↔ x.recognition.allows a.recognized = true ∧
      Together (edition x.file a.recognized) s a.hidden a.draft a.linked a.result ∧
      a.result.gain = (a.linked && own x) := by
  constructor
  · rintro ⟨rows,hr,m⟩
    unfold evaluate at hr
    split at hr
    · cases hr
      obtain ⟨k,hk,w⟩ := Joint.collect.mp m
      obtain ⟨rfl,t⟩ := (selected ..).mp w
      exact ⟨(Evidence.option_iff ..).mp hk,t⟩
    · contradiction
  · rintro ⟨hk,t,e⟩
    have ok : Admissible x.file := ((SignatureUse.together_iff ..).mp t).1
    exact ⟨_, if_pos ((Interest.usable_iff ..).mpr ok),
      Joint.collect.mpr ⟨a.recognized,(Evidence.option_iff ..).mpr hk,
        (selected ..).mpr ⟨rfl,t,e⟩⟩⟩



def Compatible (x : Input) (k : Bool) : Prop :=
  k = true → Realized x.file → ∀ y, x.file.reading = some y →
    y.ownAdvantage.allows (own x) = true

def World (x : Input) (k h : Bool) : Prop :=
  Admissible x.file ∧ x.recognition.allows k = true ∧
  x.file.clause.intention.allows h = true ∧ Compatible x k

theorem consistent (x : Input) (k r : Bool)
    (hr : r = true ↔ k = true ∧ Realized x.file) :
    SignatureUse.Allowed (edition x.file k) (r && own x) ↔ Compatible x k := by
  rw [SignatureUse.Allowed, linked_iff, ← hr]
  constructor
  · intro w hk use y hy
    have on := hr.mpr ⟨hk,use⟩
    rcases w with ⟨_, z, hz, ok⟩ | ⟨off,_⟩
    · have eq : z = y := Option.some.inj (hz.symm.trans hy)
      subst z
      simpa only [on, Bool.true_and] using ok
    · exact (off on).elim
  · intro agree
    cases er : r with
    | false => exact Or.inr ⟨Bool.noConfusion,rfl⟩
    | true =>
      obtain ⟨hk,use⟩ := hr.mp er
      obtain ⟨_,_,y,_,hy,_⟩ := use
      exact Or.inl ⟨rfl,y,hy,by simpa using agree hk (hr.mp er).2 y hy⟩


def answer (x : Input) (s k h : Bool) : Answer :=
  let f := edition x.file k
  let r := SignatureUse.realized f
  ⟨k,h,SignatureUse.draftOf f s h,r,SignatureUse.outcome f s h (r && own x)⟩

theorem world_iff (x : Input) (s : Bool) (a : Answer) :
    Possible x s a ↔ World x a.recognized a.hidden ∧
      a = answer x s a.recognized a.hidden := by
  obtain ⟨k,h,d,r,v⟩ := a
  rw [old_iff, SignatureUse.together_iff]
  have link := (SignatureUse.realized_iff _).trans (linked_iff x.file k)
  constructor
  · rintro ⟨pk, ⟨ok,ph,pa,hd,hr,hv⟩,eg⟩
    change v.gain = (r && own x) at eg
    change r = SignatureUse.realized (edition x.file k) at hr
    subst r
    rw [eg] at pa hv
    refine ⟨⟨ok,pk,ph,(consistent _ _ _ link).mp pa⟩, ?_⟩
    simp only [answer, Answer.mk.injEq, true_and]
    exact ⟨hd,hv⟩
  · rintro ⟨⟨ok,pk,ph,pa⟩,eq⟩
    simp only [answer, Answer.mk.injEq, true_and] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨pk,⟨ok,ph,(consistent _ _ _ link).mpr pa,rfl,rfl,rfl⟩,rfl⟩

end Dogma.Faith.Negotiations.PriceUse
