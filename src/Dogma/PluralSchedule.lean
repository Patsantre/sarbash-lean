import Dogma.PluralMail
import Dogma.PluralClock


set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Plural.External.Schedule
open Active

def marks (x : History) :=
  Window.cuts x.c.atDebt (letters x) (messages x) ++
    (x.c.atDebt.extensions.map Stay.given ++ x.asOf::(wires x).map Item.time)

theorem closed (x) : Window.Adequate x.c.atDebt (letters x) (messages x) (marks x) ∧
    (∀ s∈x.c.atDebt.extensions,s.given∈marks x) ∧ x.asOf∈marks x ∧
    (∀ w∈wires x,w.time∈marks x) := by
  obtain ⟨a,b,c,d,e,f⟩ := Window.sufficient x.c.atDebt (letters x) (messages x)
  have g (t) (m : t∈Window.cuts x.c.atDebt (letters x) (messages x)) :
      t∈marks x := (Window.member ..).mpr (.inl m)
  refine ⟨⟨g _ a,g _ b,fun u k => g _ (c u k),fun y k => g _ (d y k),
      fun p k => ⟨g _ (e p k).1,g _ (e p k).2⟩,fun y k => g _ (f y k)⟩,?_,?_,?_⟩
  · exact fun s h => (Window.member ..).mpr (.inr ((Window.member ..).mpr
      (.inl (List.mem_map.mpr ⟨s,h,rfl⟩))))
  · exact (Window.member ..).mpr (.inr ((Window.member ..).mpr (.inr (List.mem_cons_self ..))))
  · exact fun w h => (Window.member ..).mpr (.inr ((Window.member ..).mpr
      (.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,h,rfl⟩)))))

def possible (x : History) (p : Mail.Packet) (u : Moment) :=
  x.clock==.receipt && p.notice.what.received.isNone &&
  (p.delivery==.unknown || (p.delivery==.no && (after p.untilDate).through u)) &&
  p.notice.time.through u && u.through x.asOf

def May (x : History) (p : Mail.Packet) (u : Moment) :=
  x.clock=.receipt ∧ p.notice.what.received=none ∧
  (p.delivery=.unknown ∨ p.delivery=.no ∧ p.untilDate.earlier u=true) ∧
  p.notice.time.through u=true ∧ u.through x.asOf=true

theorem next (r s) : (after r).through s=r.earlier s := by
  apply Bool.eq_iff_iff.mpr
  simp only [after,Moment.through_iff,Moment.before_iff]
  omega

theorem applicable (x p u) : possible x p u=true ↔ May x p u := by
  cases h : p.notice.what.received <;> simp [possible,May,next,h,and_assoc]

inductive Permitted (x : History) : List Mail.Packet → List Letter → Prop
  | nil : Permitted x [] []
  | skip {p ps ys} : Permitted x ps ys → Permitted x (p::ps) ys
  | choose {p ps ys r} : May x p r → Permitted x ps ys →
      Permitted x (p::ps) (Mail.dated p r::ys)

def variants (x : History) (ds : List Moment) : List Mail.Packet → List (List Letter)
  | [] => [[]]
  | p::ps =>
    let rest := variants x ds ps
    rest ++ (ds.filter (possible x p)).bind fun t => rest.map (Mail.dated p t :: ·)


def distinctDates : List Moment → List Moment
  | [] => []
  | t::ts => if t∈ts then distinctDates ts else t::distinctDates ts

theorem retained (t ts) : t∈distinctDates ts ↔ t∈ts := by
  induction ts with
  | nil => simp [distinctDates]
  | cons u ts ih =>
    rw [distinctDates,List.mem_cons]
    by_cases h : u∈ts
    · rw [if_pos h,ih]
      exact ⟨Or.inr,fun p => p.elim (fun e => e.symm ▸ h) id⟩
    simp [h,ih]

def domain (x : History) := distinctDates (Clock.dates (marks x) (letters x).length)
def pool (x : History) := variants x (domain x) (letters x)
def Dated (x : History) := Permitted x (letters x)

theorem omitted (x ds ps) : []∈variants x ds ps := by
  induction ps with
  | nil => simp [variants]
  | cons p ps ih => exact (Window.member ..).mpr (.inl ih)

theorem sound (x ds ps ys) (m : ys∈variants x ds ps) : Permitted x ps ys := by
  induction ps generalizing ys with
  | nil =>
    have a : ys=[] := by simpa [variants] using m
    subst ys; exact .nil
  | cons p ps ih =>
    simp only [variants,Window.member,Joint.collect,List.mem_map,List.mem_filter,applicable] at m
    rcases m with k|⟨t,⟨_,a⟩,zs,b,rfl⟩
    · exact .skip (ih _ k)
    exact .choose a (ih _ b)

theorem size (x ps ys) (h : Permitted x ps ys) : ys.length≤ps.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | skip _ ih => simp only [List.length_cons];omega
  | choose _ _ ih => simp only [List.length_cons];omega

def change (x : History) (ts : List Moment) (e : Letter) :=
  {e with time:=Clock.encode (marks x) ts e.time}

theorem compare (x ts t u) (g : t∈marks x) (m : u∈ts) :
    t.through (Clock.encode (marks x) ts u)=t.through u ∧
    (Clock.encode (marks x) ts u).through t=u.through t := by
  have a := (Clock.order (marks x) ts t u (.inl g) (.inr m)).2.1
  have b := (Clock.order (marks x) ts u t (.inr m) (.inl g)).2.1
  rw [Clock.fixed _ _ _ g] at a b
  exact ⟨a,b⟩

theorem representative (x ts p t) (b : p∈letters x) (m : t∈ts) (h : May x p t) :
    May x p (Clock.encode (marks x) ts t) := by
  have e := (closed x).1.2.2.2.2.1 p b
  rw [←applicable] at h ⊢
  simpa only [possible,(compare x ts _ _ e.1 m).1,(compare x ts _ _ e.2 m).1,
    (compare x ts _ _ (closed x).2.2.1 m).2] using h

theorem offered (x ts ps ys) (h : Permitted x ps ys)
    (a : ∀ p∈ps,p∈letters x) (b : ∀ e∈ys,e.time∈ts) (k : ts.length≤(letters x).length) :
    ys.map (change x ts)∈variants x (domain x) ps := by
  induction h with
  | nil => simp [variants]
  | @skip p ps ys _u ih =>
    exact (Window.member ..).mpr (.inl (ih (fun q j => a q (List.mem_cons_of_mem _ j)) b))
  | @choose p ps ys r v _u ih =>
    have w := ih (fun q j => a q (List.mem_cons_of_mem _ j))
      (fun e m => b e (List.mem_cons_of_mem _ m))
    have j := representative _ ts _ _ (a p (by simp)) (b _ (List.mem_cons_self ..)) v
    simp only [List.map_cons,variants,Window.member,Joint.collect,List.mem_map,List.mem_filter,applicable]
    exact .inr ⟨_,⟨(retained ..).mpr (Clock.listed _ _ _ _ k),j⟩,_,w,rfl⟩

theorem comprehensive (x ys) (h : Dated x ys) :
    ys.map (change x (ys.map Item.time))∈pool x := by
  exact offered _ _ _ _ h (fun _ a => a) (fun e m => List.mem_map.mpr ⟨e,m,rfl⟩)
    (by simpa using size _ _ _ h)
end Dogma.Plural.External.Schedule
