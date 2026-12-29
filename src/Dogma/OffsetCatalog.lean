import Dogma.OffsetCoordinates
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Register.Audit.Catalog
structure Entry where
  right : Dates.Roles.Title
  born : Moment
  statute : Option (Bond × Term) := none
  setting : Option Early.Setting := none
  kind : Veto.Kind := .other

def clean (xs : List Entry) := Many.distinct (xs.map fun e => id e.right.b)
def find : List Entry → Key → Option Entry
  | [],_ => none
  | e::es,k => if serial e.right.b=k then some e else find es k

theorem found (xs i e) (h : find xs i=some e) :
    e∈xs ∧ serial e.right.b=i := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [find] at h
    split at h
    · cases Option.some.inj h
      exact ⟨.head _,by assumption⟩
    obtain ⟨a,b⟩ := ih h
    exact ⟨.tail _ a,b⟩

theorem complete (xs e) (ok : clean xs) (mem : e∈xs) :
    find xs (serial e.right.b)=some e := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [clean,List.map_cons,Many.distinct,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases mem with
    | head => simp [find]
    | tail _ mem =>
      have ne : serial x.right.b≠serial e.right.b := by
        intro eq
        have u := (distinct (id x.right.b) (id e.right.b)).mp eq
        exact ok.1 (List.mem_map.mpr ⟨e,mem,u.symm⟩)
      rw [find,if_neg ne]
      exact ih ok.2 mem

def query (xs : List Entry) (p : Name) := find xs (number p)
theorem listed (xs p e) (ok : clean xs) :
    query xs p=some e ↔ e∈xs ∧ id e.right.b=p := by
  constructor
  · intro h
    have q := found _ _ _ h
    exact ⟨q.1,(distinct ..).mp q.2⟩
  rintro ⟨m,rfl⟩
  exact complete xs e ok m

def setting (s : Early.Setting) : Early.Setting :=
  {s with claim:=bond s.claim,
          rules:=s.rules.map fun q => {q with debt:=code s.claim.deal q.debt}}

theorem rule (v s a) : Early.ground v (setting s) a=Early.ground v s a := by
  rw [Bool.eq_iff_iff]
  simp [Early.ground,List.any_eq_true,setting,List.mem_map,bond,serial,collision]
  constructor
  · rintro ⟨_,⟨q,m,rfl⟩,y⟩
    exact ⟨q,m,by simpa [collision] using y⟩
  rintro ⟨q,m,y⟩
  exact ⟨_,⟨q,m,rfl⟩,by simpa [collision] using y⟩

theorem allowed (v a s) : Early.right v a (setting s)=Early.right v a s := by
  have b : Early.business v (setting s)=Early.business v s := by
    cases v <;> rfl
  simp only [Early.right,b,Early.decideTime,Early.admitEarly,rule]
  rfl

def certificate (q : Bond × Term) := (bond q.1,q.2)
def grounds (xs : List Entry) (trade : Early.Scope) : Dates.Grounds :=
  ⟨trade,fun i => ((find xs i).bind Entry.setting).map setting,
    fun i => ((find xs i).bind Entry.statute).map certificate,true⟩

theorem statutory (xs v b t) (h : (grounds xs v).statute (serial b)=some (bond b,t)) :
    ∃ e∈xs, id e.right.b=id b ∧ e.statute=some (b,t) := by
  simp only [grounds] at h
  cases x : find xs (serial b) with
  | none => simp [x] at h
  | some e =>
    have u := found _ _ _ x
    refine ⟨e,u.1,(distinct ..).mp u.2,?_⟩
    cases z : e.statute with
    | none => simp [x,z] at h
    | some p =>
      rcases p with ⟨a,r⟩
      simp [x,z,certificate,preserves] at h
      rw [h.1,h.2]

theorem authority (xs v f b)
    (h : Dates.Sound (grounds xs v) f) (eq : f.d.passive.b=bond b)
    (known : (grounds xs v).setting f.d.passive.b.key≠none) :
    ∃ e∈xs, id e.right.b=id b ∧ ∃ a, e.setting=some a ∧ a.claim=b ∧
      Early.right v .illustration a≠.clash ∧
      (f.d.passive.permittedEarly=true ↔ Early.right v .illustration a=.yes) := by
  rcases h.2.2 with ⟨_,absent,_⟩|⟨y,q,r,s,t⟩
  · exact False.elim (known absent)
  rw [eq] at q r
  cases x : find xs (serial b) with
  | none => simp [grounds,bond,x] at q
  | some e =>
    have u := found _ _ _ x
    refine ⟨e,u.1,(distinct ..).mp u.2,?_⟩
    cases z : e.setting with
    | none => simp [grounds,bond,x,z] at q
    | some a =>
      simp [grounds,bond,x,z] at q
      subst y
      refine ⟨a,rfl,(preserves ..).mp r,?_,?_⟩
      · rw [←allowed v .illustration a];exact s
      rw [←allowed v .illustration a];exact t

structure Bar where
  statute : Evidence := .no
  agreement : Evidence := .no
  byParty : Option Person := none
  onClaim : Option Name := none
  above : Nat := 0
def common (xs : List Entry) (w : Bar) : Ban.Common :=
  ⟨w.statute,w.agreement,⟨w.byParty,w.onClaim.map number,w.above⟩,
   fun i => ((find xs i).map Entry.kind).getD .other⟩

def words (a b : Deal) (s : Statement) : Statement :=
  {s with active:=code a s.active,passive:=code b s.passive}

theorem scope (xs w a b s) :
    Veto.covers (common xs w).scope (words a b s)=true ↔
    (w.byParty=none ∨ w.byParty=some s.fromParty) ∧
    (w.onClaim=none ∨ w.onClaim=some (a,s.active) ∨ w.onClaim=some (b,s.passive)) ∧
    w.above<s.amount := by
  rw [Veto.covers_iff]
  cases h : w.onClaim with
  | none => simp [common,words,h]
  | some p =>
    rcases p with ⟨x,y⟩
    simp [common,words,h,number,collision]
end Dogma.Offset.Register.Audit.Catalog
