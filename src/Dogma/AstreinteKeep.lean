import Dogma.AstreintePreserve
set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Preserve

def omit (b : Bond) (xs : Cash) :=
  xs.filter (fun e => !b.direct e)

theorem unrelated (b u : Bond) (xs : Cash) (t lo : Moment) (h : b.key≠u.key) :
    volume b t ((omit u xs).filter fun e => lo.through e.time) =
    volume b t (xs.filter fun e => lo.through e.time) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases g : u.direct e with
    | false =>
      cases k : lo.through e.time <;> simp [omit,List.filter,g,k,volume] at ih ⊢ <;> rw [ih]
    | true =>
      have q : b.direct e=false := by
        cases r : b.direct e with
        | false => rfl
        | true =>
          exact (h (((direct_iff ..).mp r).2.1.symm.trans ((direct_iff ..).mp g).2.1)).elim
      cases k : lo.through e.time <;> simp [omit,List.filter,g,q,k,volume] at ih ⊢ <;> exact ih

theorem payment (i : Incident) (t : Moment) (x : Loss) (liability : Bool) (xs : Cash)
    (r : Record) (a : Trace.Admissible xs) (k : x.id≠r.x.case.number) :
    Redress.demand i t x liability (omit (duty r t) xs)=Redress.demand i t x liability xs := by
  have w := (Trace.ordered_iff ..).mpr (Trace.ordered_subset a (fun e => !(duty r t).direct e))
  have j : Trace.ordered (omit (duty r t) xs)=true := w
  cases f : consequence i t x liability with
  | none => simp [Redress.demand,f]
  | some b =>
    have p : b.key≠(duty r t).key := by rw [←((cause ..).mp f).2.2.2];exact k
    simp only [Redress.demand,f,bind,Option.bind,(Trace.ordered_iff ..).mpr a,j,if_true,
      unrelated _ _ _ _ _ p]

def ordinary (x : Loss) (g : Evidence) (m : Matter) :=
  g.options.map fun b => Redress.demand m.i m.t x b m.cash

def combined (p c) (m : Matter) (r : Record) (x : Loss) (g : Evidence) :=
  if x.id=r.x.case.number then [] else join p c (ordinary x g) m (.decided r)

theorem survives (p c m r x g a b) :
    (Report.decided a,b)∈combined p c m r x g ↔
    x.id≠r.x.case.number ∧ Original m ∧ Compatible p c m (.decided r) (.decided a) ∧
    ∃ l,g.allows l=true ∧ Redress.demand m.i m.t x l (omit (duty r m.t) m.cash)=b := by
  by_cases k : x.id=r.x.case.number
  · simp [combined,k]
  · by_cases h : Original m
    · have u (l) := payment m.i m.t x l m.cash r h.2.2.2.1 k
      simp [combined,k,paths,h,ordinary,List.mem_map,Evidence.option_iff,u]
    · simp [combined,k,paths,h]

theorem noCreation (p c m r x g a b)
    (h : (Report.decided a,some b)∈combined p c m r x g) :
    g.allows true=true ∧ Interest m.i m.t x ∧ x.id≠m.i.debt.key ∧ b≤x.units := by
  obtain ⟨_,_,_,l,u,w⟩ := (survives ..).mp h
  obtain ⟨j,f,_,n,_,v⟩ := (Redress.demand_iff ..).mp w
  obtain ⟨q,rfl,o,rfl⟩ := (cause ..).mp f
  change x.units-n=b at v
  exact ⟨u,q,o,by omega⟩

end Dogma.Redress.Nature.Choice.Act.Preserve
