import Dogma.EveryGroup



set_option autoImplicit false
namespace Dogma.Destination.Order

def Higher (x y : Entry) :=
  (x.secured=false ∧ y.secured=true) ∨
  (x.secured=y.secured ∧ date x < date y)

def First (es : List Entry) (v : Selection) :=
  ∀ a ys, v=.target a ys → ∀ y ∈ ys, y ∈ es ∧ ∀ x ∈ es, ¬Higher x y

theorem earlier (es x y) (p : Preferred es y) (h : x ∈ es) (lt : Higher x y) :
    Preferred es x ∧ date x<date y := by
  rcases lt with ⟨a,b⟩|⟨a,b⟩
  · have c := p.2 b x h
    simp [a] at c
  · exact ⟨⟨h,fun g => p.2 (a.symm.trans g)⟩,b⟩

theorem minimal (r p es d) (v : r.path=Path.context) :
    First es (fallback r p es d) := by
  intro a ys ok y hy
  obtain ⟨_,_,w⟩ := (context_iff _ _ _ _ _ _ v).mp ok
  rcases w with ⟨one,_,rfl⟩|⟨_,_,_,rfl,_⟩
  · have g := (front_iff ..).mp hy
    refine ⟨g.1,?_⟩
    intro x hx u
    obtain ⟨b,c⟩ := earlier es x y g hx u
    have hx' := (front_iff ..).mpr b
    cases e : front es with
    | nil => simp [e] at hy
    | cons z zs =>
      have none : zs=[] := by
        rw [e,List.length_cons] at one
        exact List.length_eq_zero.mp (by omega)
      subst zs
      rw [e] at hx' hy
      have eq : x=y := by simp at hx' hy; exact hx'.trans hy.symm
      rw [eq] at c
      exact Nat.lt_irrefl _ c
  · obtain ⟨g,h⟩ := (filtered_iff ..).mp hy
    exact ⟨g.1,fun x hx u => let b := earlier es x y g hx u
           Nat.not_lt_of_le (h x b.1) b.2⟩

theorem next (r p es d) (v : r.path=Path.context) :
    First es (nextSelection r p es d) := by
  unfold nextSelection
  split
  · rename_i z
    intro a ys eq y hy
    have e : ys=[z] := by
      split at eq
      · exact (Selection.target.inj ((stage_iff ..).mp ((stage_iff ..).mp eq).2.2).2.2).2.symm
      · exact (Selection.target.inj eq).2.symm
    subst ys
    simp at hy
    subst y
    simp [Higher]
  · exact minimal _ _ _ _ v

theorem initial (r p es d) (v : r.path=Path.context) (i : r.isolatedTie=false) :
    First es (select r p es .absent d) := by
  simp only [select,priority,i,Bool.false_and,Bool.false_eq_true,↓reduceIte,assignment]
  repeat' first | split | exact minimal _ _ _ _ v | (intro a ys eq; contradiction)

theorem entire {p v a xs q} (h : Credit p v a xs q) (left : 0<q)
    (s : Share) (mem : s ∈ xs) : s.received=s.entry.bond.units := by
  obtain ⟨ys,_,⟨pos,_,part⟩,sum⟩ := h
  have cost := Nat.eq_of_mul_eq_mul_right pos part.volume
  have all : min p.units (principal ys) = principal ys := by omega
  have e := (part.row mem).2
  rw [all,Nat.mul_comm (principal ys)] at e
  exact Nat.eq_of_mul_eq_mul_right pos e

theorem frontRow {p v a xs q es} (h : Credit p v a xs q) (first : First es v)
    (s : Share) (mem : s ∈ xs) : s.entry ∈ es ∧ ∀ x ∈ es, ¬Higher x s.entry := by
  obtain ⟨ys,e,⟨_,_,part⟩,_⟩ := h
  exact first a ys e s.entry (part.row mem).1

theorem beforeAny {r d n p es v out}
    (path : PathOf r d n p es v out) (ord : r.path=.context)
    (un : Unique es) (first : First es v) :
    ∀ s ∈ out.rows, ∀ x ∈ es, Higher x s.entry → Share.mk x x.bond.units ∈ out.rows := by
  induction path with
  | zero => simp
  | halt => simp
  | done part | held part =>
    exact fun s hs x hx lt => False.elim ((frontRow part first s hs).2 x hx lt)
  | @next _ p es v a xs q out part l _ _ ih =>
    intro s hs x hx lt
    rcases Joint.append.mp hs with head|tail
    · exact False.elim ((frontRow part first s head).2 x hx lt)
    by_cases cut : ∃ z ∈ xs, z.entry.bond.key=x.bond.key
    · obtain ⟨z,u,k⟩ := cut
      have matchId := un.key (frontRow part first z u).1 hx k
      have eq : z=⟨x,x.bond.units⟩ := by
        rw [← matchId,← entire part l z u]
      exact Joint.append.mpr (Or.inl (eq ▸ u))
    have remain := (unpaid_iff es xs x).mpr ⟨hx,fun z m k => cut ⟨z,m,k⟩⟩
    have keep : Unique (unpaid es xs) := ((From.self un).filter _).unique
    exact Joint.append.mpr (Or.inr (ih keep (next _ _ _ _ ord) s tail x remain lt))

theorem honored (r p es d) (ord : r.path=Path.context) (tie : r.isolatedTie=false)
    (ok : Pool p es) (s : Share) (hs : s ∈ (report r p es .absent d).rows)
    (x : Entry) (hx : x ∈ es) (lt : Higher x s.entry) :
    credited (report r p es .absent d).rows x.bond.key=x.bond.units := by
  have full := beforeAny ((whole_report ..).mp rfl) ord ok.2.2.1
    (initial r p es d ord tie) s hs x hx lt
  exact accurate (once r p es .absent d ok).unique _ full

end Dogma.Destination.Order
