import Dogma.LastWords
set_option autoImplicit false
namespace Dogma.Destination.Early




structure Description where
  key : Key
  deal : Deal
  debtor : Person
  creditor : Person
  object : Object
  available : Moment
  deriving Repr, DecidableEq

def described (e : Entry) (m : Message) (x : Description) :=
  x.key==e.bond.key && x.deal==e.bond.deal && x.debtor==e.bond.debtor &&
    x.creditor==e.bond.creditor && x.object==e.bond.object && x.available.through m.sent

def scope (m : Message) (x : Description) :=
  x.key==m.forKey && x.available.through m.sent

def agrees (x y : Description) :=
  x.deal==y.deal && x.debtor==y.debtor && x.creditor==y.creditor && x.object==y.object

def born (m : Message) (es : List Entry) :=
  es.any fun e => e.bond.key==m.forKey && decide (e.born≤m.sent.day)

def clear (m : Message) (es : List Entry) (xs : List Description) :=
  let ys := xs.filter (scope m)
  born m es || ys.all fun x => ys.all (agrees x)

theorem clear_iff (m es xs) : clear m es xs=true ↔
    (∃ e ∈ es, e.bond.key=m.forKey ∧ e.born≤m.sent.day) ∨
    ∀ x ∈ xs, x.key=m.forKey → x.available.through m.sent=true →
    ∀ y ∈ xs, y.key=m.forKey → y.available.through m.sent=true →
      x.deal=y.deal ∧ x.debtor=y.debtor ∧ x.creditor=y.creditor ∧ x.object=y.object := by
  simp [clear,born,List.any_eq_true,List.all_eq_true,List.mem_filter,scope,agrees,and_assoc]

def identifiable (m : Message) (es : List Entry) (xs : List Description) :=
  clear m es xs && es.any fun e => e.bond.key==m.forKey && (decide (e.born≤m.sent.day) || xs.any (described e m))

theorem identify (m es xs) : identifiable m es xs=true ↔
    clear m es xs=true ∧ ∃ e ∈ es, e.bond.key=m.forKey ∧ (e.born≤m.sent.day ∨
      ∃ x ∈ xs, x.key=e.bond.key ∧ x.deal=e.bond.deal ∧ x.debtor=e.bond.debtor ∧
        x.creditor=e.bond.creditor ∧ x.object=e.bond.object ∧ x.available.through m.sent=true) := by
  simp [identifiable,described,List.any_eq_true,and_assoc]

structure File where
  heard : Knowledge
  papers : List Description
  deriving Repr, DecidableEq

def matched (v : View) (p : Payment) (es : List Entry) (m : Message) (f : File) :=
  chosen v p es m f.heard && identifiable m es f.papers

def admissible (v p es m) (f : File) :=
  decide (f.heard ∈ completions m) && (!chosen v p es m f.heard || clear m es f.papers)

def Compatible (v p es m) (f : File) :=
  Possible m f.heard ∧ (Manifest v p es m f.heard → clear m es f.papers=true)

theorem admissible_iff (v p es m f) :
    admissible v p es m f=true ↔ Compatible v p es m f := by
  rw [Compatible,←chosen_iff]
  cases h : chosen v p es m f.heard <;> simp [admissible,h,completions_iff]

def assess (v p es m) (fs : List File) :=
  Evidence.conclude (fs.filter (admissible v p es m)) (matched v p es m)

theorem possible (v p es m fs a) : (assess v p es m fs).allows a=true ↔
    ∃ f ∈ fs, Compatible v p es m f ∧ matched v p es m f=a := by
  simp [assess,Evidence.conclude_iff,List.mem_filter,admissible_iff,and_assoc]

theorem conflict (v p es m fs) : assess v p es m fs=.conflict ↔
    ¬∃ f ∈ fs, Compatible v p es m f := by
  have none (e : Evidence) : e=.conflict ↔ ¬∃ a, e.allows a=true := by
    cases e <;> decide
  rw [none]
  simp only [possible]
  apply not_congr
  exact ⟨fun ⟨_,f,h,q,_⟩ => ⟨f,h,q⟩,fun ⟨f,h,q⟩ => ⟨_,f,h,q,rfl⟩⟩

theorem permitted (v p es m fs) : (assess v p es m fs).allows true=true ↔
    ∃ f ∈ fs, Possible m f.heard ∧ Manifest v p es m f.heard ∧
      identifiable m es f.papers=true := by
  rw [possible]
  constructor
  · rintro ⟨f,h,⟨p,_⟩,u⟩
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp u
    exact ⟨f,h,p,(chosen_iff ..).mp a,b⟩
  rintro ⟨f,h,q,u,a⟩
  exact ⟨f,h,⟨q,fun _ => ((identify ..).mp a).1⟩,
    (Bool.and_eq_true ..).mpr ⟨(chosen_iff ..).mpr u,a⟩⟩

theorem necessary (v p es m fs) : assess v p es m fs=.yes ↔
    (∃ f ∈ fs, Compatible v p es m f) ∧
    ∀ f ∈ fs, Compatible v p es m f → Manifest v p es m f.heard ∧ identifiable m es f.papers=true := by
  simp [assess,Evidence.certain_iff,matched,List.mem_filter,admissible_iff,chosen_iff,and_assoc]




def Covers (m : Message) (fs : List File) :=
  ∀ k, Possible m k → ∃ f ∈ fs, f.heard=k


def covered (m : Message) (fs : List File) :=
  (completions m).all fun k => fs.any fun f => f.heard==k

theorem covers_iff (m fs) : covered m fs=true ↔ Covers m fs := by
  simp [covered,Covers,List.all_eq_true,List.any_eq_true,completions_iff]

theorem missingVersion (m fs) :
    covered m fs=false ↔ ∃ k, Possible m k ∧ ∀ f ∈ fs, f.heard≠k := by
  rw [← Bool.not_eq_true,covers_iff]
  simp [Covers]



def first (r : Rule) (p : Payment) (es : List Entry) (m : Message) (d : Departures) (fs : List File) :=
  if consistent (.only m) d then
    if enoughToAsk p es then
      if covered m fs then nominate es m (assess r.view p es m fs) (fallback r p es d)
      else .stop .missingDirection
    else .stop .accounts
  else .stop .contradiction

theorem credited (r p es m d fs ys) : first r p es m d fs=.target .appointed ys ↔
    Histories (.only m) d ∧ Pool p es ∧ 0<p.units ∧ p.units<principal es ∧ Covers m fs ∧
    (∃ f ∈ fs, Compatible r.view p es m f) ∧
    (∀ f ∈ fs, Compatible r.view p es m f → Manifest r.view p es m f.heard ∧ identifiable m es f.papers=true) ∧
    ys=directGroup es m.forKey := by
  have h : first r p es m d fs=.target .appointed ys ↔
      consistent (.only m) d=true ∧ enoughToAsk p es=true ∧ covered m fs=true ∧
      assess r.view p es m fs=.yes ∧ ys=directGroup es m.forKey := by
    unfold first
    cases consistent (.only m) d <;> cases enoughToAsk p es <;> cases covered m fs <;>
      cases assess r.view p es m fs <;> simp [nominate,residual,eq_comm (a:=ys)]
  rw [h,consistent_iff,applies_iff,covers_iff,necessary]
  simp [and_assoc]

theorem existing (v p es m f) (pool : Pool p es)
    (late : p.whenPaid.day≤m.sent.day) :
    matched v p es m f=chosen v p es m f.heard := by
  cases g : chosen v p es m f.heard with
  | false => simp [matched,g]
  | true =>
    obtain ⟨_,_,_,_,⟨e,a,s⟩,_⟩ := (chosen_iff ..).mp g
    have h := Nat.le_trans (pool.2.2.2 e a).2.2.1 late
    have c := (clear_iff m es f.papers).mpr (.inl ⟨e,a,s.symm,h⟩)
    exact (Bool.and_eq_true ..).mpr ⟨g,(identify ..).mpr ⟨c,e,a,s.symm,.inl h⟩⟩

theorem clashes (m es xs) (h : ¬∃ e ∈ es, e.bond.key=m.forKey ∧ e.born≤m.sent.day)
    (x y : Description) (p : x ∈ xs) (q : y ∈ xs) (i : x.key=m.forKey) (j : y.key=m.forKey)
    (t : x.available.through m.sent=true) (u : y.available.through m.sent=true)
    (bad : agrees x y=false) : identifiable m es xs=false := by
  rw [← Bool.not_eq_true,identify]
  rintro ⟨ok,_⟩
  have claim := ((clear_iff ..).mp ok).resolve_left h x p i t y q j u
  have same : agrees x y=true := by simpa [agrees,and_assoc] using claim
  rw [same] at bad; contradiction

namespace Trials
def before := {note 8 with sent:=⟨0,2⟩}
def future : Description := ⟨8,8,2,1,.money 1,⟨0,1⟩⟩
def known : File := ⟨⟨true,true,true,true⟩,[future]⟩
def missing := {known with papers:=[]}
def applied (fs : List File) (m := before) (v := explanation) :=
  let p := paid 100
  let r : Rule := {view:=v}
  amounts (run r usual pair.length p pair (first r p pair m usual fs))

theorem prior :
    observe before=toB ∧ applied [known]=toB ∧ applied [known] before quotation=toA ∧
    applied [missing]=toA ∧ applied [missing] {before with sent:=⟨2,0⟩}=toB ∧
    applied [missing,known]=(0,0,0,100,some .missingDirection) ∧
    applied []=(0,0,0,100,some .missingDirection) ∧
    applied [{known with papers:=[{future with available:=⟨0,3⟩}]}]=toA ∧
    applied [{known with papers:=[{future with creditor:=3}]}]=toA ∧
    applied [{known with papers:=[{future with deal:=7}]}]=toA := by
  repeat' first | apply And.intro | rfl

theorem notMixed :
    let unheard := {known with heard:={known.heard with heard:=false}}
    let m := {before with heard:=.unknown}
    applied [unheard,missing] m=toA ∧ applied [unheard,known] m=(0,0,0,100,some .missingDirection) := by
  intro unheard m; repeat' first | apply And.intro | rfl
def both (d : Description) := {known with papers:=[future,d]}
def collision := both {future with deal:=7}

theorem alternative :
    let conflict := (0,0,0,100,some Problem.contradiction)
    applied [collision]=conflict ∧
    applied [{collision with papers:=collision.papers.reverse}]=conflict ∧
    applied [both {future with creditor:=3}]=conflict ∧
    applied [both {future with debtor:=3}]=conflict ∧
    applied [both {future with object:=.money 2}]=conflict ∧
    applied [both {future with available:=⟨0,2⟩}]=toB ∧
    applied [both {future with deal:=7,available:=⟨0,2⟩}]=conflict ∧
    applied [both {future with deal:=7,available:=⟨0,3⟩}]=toB ∧
    applied [both {future with key:=7,deal:=7}]=toB ∧
    applied [collision,known]=toB ∧
    applied [collision,missing]=toA ∧
    applied [collision,known,missing]=(0,0,0,100,some .missingDirection) ∧
    applied [collision] before quotation=toA ∧
    applied [collision] {before with sent:=⟨2,0⟩}=toB := by
  intro z; repeat' first | apply And.intro | rfl
end Trials
end Dogma.Destination.Early
