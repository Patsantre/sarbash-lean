import Dogma.PluralLandmark
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Plural.External.Window
open Active

structure Point where
  a : FileAt
  d : Person
  t : Moment
  clock : DemandTime.Clock
  deriving Repr, DecidableEq




def operative (q : Point) (p : Mail.Packet) (r : Moment) :=
  q.clock==.receipt && p.notice.what.received.isNone &&
    (p.delivery==.unknown || (p.delivery==.no && p.untilDate.earlier r)) &&
    p.notice.time.through r && live q.a q.d (after q.t) (Mail.dated p r)

def Possible (q : Point) (p : Mail.Packet) (r : Moment) :=
  q.clock=.receipt ∧ p.notice.what.received=none ∧
    (p.delivery=.unknown ∨ (p.delivery=.no ∧ p.untilDate.earlier r=true)) ∧
    p.notice.time.through r=true ∧ live q.a q.d (after q.t) (Mail.dated p r)=true

theorem legitimate (q p r) : operative q p r=true ↔ Possible q p r := by
  have e : p.notice.what.received.isNone=true ↔ p.notice.what.received=none := by
    cases p.notice.what.received <;> simp
  simp [operative,Possible,e,and_assoc]

theorem rounded (q p r xs ps ys) (g : Adequate q.a ps ys xs) (m : p∈ps)
    (w : Possible q p r) : Possible q p (lower r xs) := by
  obtain ⟨c,none,delivery,start,a⟩ := w
  obtain ⟨u,v⟩ := g.2.2.2.2.1 p m
  refine ⟨c,none,delivery.imp_right (fun k => ⟨k.1,?_⟩),greatest _ _ _ u start,?_⟩
  · have y : (after p.untilDate).through r=true := by
      have b := k.2
      simp only [after,Moment.through_iff,Moment.before_iff] at b ⊢;omega
    have b := greatest _ _ _ v y
    simp only [after,Moment.through_iff,Moment.before_iff] at b ⊢;omega
  · obtain ⟨b,d,i,f,due,atTime,h⟩ := (live_iff ..).mp a
    refine (live_iff ..).mpr ⟨b,d,i,f,greatest _ _ _ g.2.1 due,?_,preserved _ _ _ _ _ _ _ g h⟩
    have l := below r xs
    simp only [Mail.dated,Moment.before_iff,Moment.through_iff] at atTime l ⊢;omega

inductive Allow (q : Point) : List Mail.Packet → List Letter → Prop
  | nil : Allow q [] []
  | skip {p ps ys} : Allow q ps ys → Allow q (p::ps) ys
  | choose {p ps ys r} : Possible q p r → Allow q ps ys →
      Allow q (p::ps) (Mail.dated p r::ys)

def options (q : Point) (xs : List Moment) : List Mail.Packet → List (List Letter)
  | [] => [[]]
  | p::ps =>
    let rest := options q xs ps
    rest ++ (xs.filter (operative q p)).bind fun t => rest.map (Mail.dated p t :: ·)

theorem omitted (q xs ps) : [] ∈ options q xs ps := by
  induction ps with
  | nil => simp [options]
  | cons p ps h => exact (member ..).mpr (.inl h)

theorem sound (q xs ps ys) (a : ys∈options q xs ps) : Allow q ps ys := by
  induction ps generalizing ys with
  | nil =>
    have b : ys=[] := by simpa [options] using a
    subst ys;exact .nil
  | cons p ps h =>
    simp only [options,member,Joint.collect,List.mem_map,List.mem_filter,legitimate] at a
    rcases a with b|⟨r,⟨_,v⟩,us,i,rfl⟩
    · exact .skip (h _ b)
    exact .choose v (h _ i)

theorem offered (q xs ps ys es) (g : Adequate q.a ps es xs) (a : Allow q ps ys) :
    ys.map (shift xs) ∈ options q xs ps := by
  induction a with
  | nil => simp [options]
  | @skip p ps ys _a ih =>
    exact (member ..).mpr (.inl (ih ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,
      fun u m => g.2.2.2.2.1 u (List.mem_cons_of_mem p m),g.2.2.2.2.2⟩))
  | @choose p ps ys r w _a ih =>
    have v := rounded _ _ _ _ _ _ g (List.mem_cons_self p ps) w
    have mem : lower r xs ∈ xs := (contained r xs).elim (fun k => k.symm ▸ g.1) id
    have m := ih ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,
      fun u l => g.2.2.2.2.1 u (List.mem_cons_of_mem p l),g.2.2.2.2.2⟩
    simp only [options,member,Joint.collect,List.mem_map,List.mem_filter,legitimate]
    exact .inr ⟨lower r xs,⟨mem,v⟩,_,m,rfl⟩

theorem active (q ps ys) (h : Allow q ps ys) (e) (m : e∈ys) :
    live q.a q.d (after q.t) e=true := by
  induction h with
  | nil => cases m
  | skip _ ih => exact ih m
  | choose p _ ih =>
    rcases List.mem_cons.mp m with rfl|i
    · exact p.2.2.2.2
    exact ih i
end Dogma.Plural.External.Window
