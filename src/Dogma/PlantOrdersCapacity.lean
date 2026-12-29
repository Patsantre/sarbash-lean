import Dogma.PlantOrders






set_option autoImplicit false
namespace Dogma.Injury.Preparation.PlantOrders
open Production.Plan (Covers run covered)

structure Budget where
  joint : Nat
  limit : Nat
  deriving DecidableEq

inductive Route where
  | off
  | own
  | via (s : Sheet)
  deriving DecidableEq

structure Plan where
  left : Route
  right : Route
  deriving DecidableEq

def ownLine (b : Book) :=
  let p := b.order
  run p.seen [] p.equipment p.job p.switches

def routes (b : Book) (v : View) :=
  Route.off :: (if ownLine b then [Route.own] else []) ++
    ((b.sheets.filter (enabled b v)).map Route.via)

def Can (b : Book) (v : View) : Route → Prop
  | .off => True
  | .own => Covers b.order.seen [] b.order.equipment b.order.job b.order.switches
  | .via s => s ∈ b.sheets ∧ ∃ t, Applied b s t ∧ (v = .documented → Told b s t)

theorem routes_iff (b v r) : r ∈ routes b v ↔ Can b v r := by
  cases r <;> cases e : ownLine b <;>
    simp [routes, Can, e, ← covered, ← enabled_iff, List.mem_map, List.mem_filter] <;>
    simpa [ownLine] using e

def units : Route → Nat
  | .off => 0
  | _ => 1

def price : Route → Nat
  | .via s => s.fee
  | _ => 0

def capacity (z : Plan) := units z.left + units z.right
def charge (u : Budget) (z : Plan) :=
  price z.left + price z.right + if capacity z = 2 then u.joint else 0

def Independent (s t : Sheet) : Prop :=
  s.resource ≠ t.resource ∧ s.paper.number ≠ t.paper.number ∧ s.uid ≠ t.uid ∧
    (s.crew = none ∨ s.crew.map Action.uid ≠ t.crew.map Action.uid)

instance (s t) : Decidable (Independent s t) := by
  unfold Independent
  infer_instance

def separate : Route → Route → Bool
  | .own, .own => false
  | .via s, .via t => decide (Independent s t)
  | _, _ => true

def Separate (x y : Route) :=
  ¬ (x = .own ∧ y = .own) ∧ ∀ s t, x = .via s → y = .via t →
    Independent s t

theorem separate_iff (x y) : separate x y = true ↔ Separate x y := by
  cases x <;> cases y <;> simp [separate, Separate]

def FitsPlan (b : Book) (v : View) (u : Budget) (z : Plan) :=
  Can b v z.left ∧ Can b v z.right ∧ Separate z.left z.right ∧
  price z.left + price z.right + (if units z.left + units z.right = 2 then u.joint else 0) ≤ u.limit

def pairs (ys : List Route) : List Route → List Plan
  | [] => []
  | x::xs => ys.map (Plan.mk x) ++ pairs ys xs

theorem pairs_iff (ys xs z) : z ∈ pairs ys xs ↔ z.left ∈ xs ∧ z.right ∈ ys := by
  have append (l r : List Plan) : z ∈ l ++ r ↔ z ∈ l ∨ z ∈ r := by
    induction l with
    | nil => simp
    | cons a as ih => simp [List.mem_cons, ih, or_assoc]
  cases z with
  | mk x y =>
    induction xs with
    | nil => simp [pairs]
    | cons a xs ih =>
      simp [pairs, append, List.mem_map, ih, or_and_right, and_assoc, eq_comm, exists_and_left]
      rw [and_comm]

def plans (b : Book) (v : View) (u : Budget) :=
  let rs := routes b v
  (pairs rs rs).filter fun z => separate z.left z.right && decide (charge u z ≤ u.limit)

theorem plans_iff (b v u z) : z ∈ plans b v u ↔ FitsPlan b v u z := by
  simp only [plans, List.mem_filter, pairs_iff, routes_iff, Bool.and_eq_true,
    separate_iff, decide_eq_true_eq, FitsPlan, charge, capacity, and_assoc]

theorem noReuse (b v u s t) (h : (⟨.via s, .via t⟩ : Plan) ∈ plans b v u) :
    Independent s t :=
  ((plans_iff ..).mp h).2.2.1.2 _ _ rfl rfl

theorem sharedMeasure (b v u) (s t : Sheet) (a d : Action) (l : s.crew = some a)
    (r : t.crew = some d) (eq : a.uid = d.uid) :
    (⟨.via s,.via t⟩ : Plan) ∉ plans b v u := by
  intro h
  have k := (noReuse _ _ _ _ _ h).2.2.2
  simp [l,r,eq] at k

theorem jointCost (b v u s t) :
    (⟨.via s, .via t⟩ : Plan) ∈ plans b v u ↔
    Can b v (.via s) ∧ Can b v (.via t) ∧ Independent s t ∧
    s.fee + t.fee + u.joint ≤ u.limit := by
  simp [plans_iff, FitsPlan, Separate, units, price, and_assoc]



theorem two_iff (b v u) :
    (∃ z ∈ plans b v u, capacity z = 2) ↔
    (Can b v .own ∧ ∃ s, Can b v (.via s) ∧ s.fee + u.joint ≤ u.limit) ∨
    ∃ s t, Can b v (.via s) ∧ Can b v (.via t) ∧ Independent s t ∧
      s.fee + t.fee + u.joint ≤ u.limit := by
  constructor
  · rintro ⟨⟨x,y⟩,h,k⟩
    cases x <;> cases y <;>
      simp [plans_iff, FitsPlan, Separate, capacity, units, price] at h k
    · exact .inl ⟨h.1,_,h.2⟩
    · exact .inl ⟨h.2.1,_,h.1,h.2.2⟩
    · exact .inr ⟨_,_,h⟩
  · rintro (⟨own,s,can,lim⟩ | ⟨s,t,h⟩)
    · refine ⟨⟨.own,.via s⟩,?_,rfl⟩
      simpa [plans_iff, FitsPlan, Separate, units, price] using And.intro own (And.intro can lim)
    exact ⟨⟨.via s,.via t⟩,(jointCost ..).mpr h,rfl⟩

def idle : Plan := ⟨.off,.off⟩

theorem idle_mem (b v u) : idle ∈ plans b v u := by
  simp [plans_iff, FitsPlan, idle, Can, Separate, units, price]



def best (score : Plan → Nat) : List Plan → Plan
  | [] => idle
  | z::zs =>
    let old := best score zs
    if score old < score z then z else old

theorem optimum (score : Plan → Nat) (b v u) :
    let z := best score (plans b v u)
    FitsPlan b v u z ∧ ∀ y, FitsPlan b v u y → score y ≤ score z := by
  have aux (xs : List Plan) : (best score xs = idle ∨ best score xs ∈ xs) ∧
      ∀ y ∈ xs, score y ≤ score (best score xs) := by
    induction xs with
    | nil => simp [best]
    | cons x xs ih =>
      simp only [best, List.mem_cons]
      split
      · rename_i lt
        refine ⟨.inr (.inl rfl),?_⟩
        rintro y (rfl|m)
        · exact Nat.le_refl _
        exact Nat.le_trans (ih.2 _ m) (Nat.le_of_lt lt)
      · rename_i ge
        refine ⟨ih.1.imp_right (fun m => .inr m),?_⟩
        rintro y (rfl|m)
        · exact Nat.le_of_not_lt ge
        exact ih.2 _ m
  obtain ⟨k,l⟩ := aux (plans b v u)
  refine ⟨(plans_iff ..).mp ?_,fun y h => l y ((plans_iff ..).mpr h)⟩
  exact k.elim (fun e => e.symm ▸ idle_mem b v u) id

theorem ceiling (z : Plan) : capacity z ≤ 2 := by
  obtain ⟨x,y⟩ := z
  cases x <;> cases y <;> simp [capacity, units]

theorem liftPlan {b c : Book} {v w : View} (u z)
    (move : ∀ r, Can b v r → Can c w r) :
    z ∈ plans b v u → z ∈ plans c w u := by
  rw [plans_iff, plans_iff]
  exact fun h => ⟨move _ h.1,move _ h.2.1,h.2.2⟩

theorem documentedActual (b u z) :
    z ∈ plans b .documented u → z ∈ plans b .actual u := by
  apply liftPlan
  rintro (_|_|s) h
  · exact h
  · exact h
  obtain ⟨m,t,a,_⟩ := h
  exact ⟨m,t,a,by simp⟩

def atCuts (b : Book) (actions news : Moment) :=
  {b with file := {b.file with untilTime := actions, cut := news}}

theorem extend {a d c e : Moment} (act : a.through c = true) (news : d.through e = true)
    (b v u z) : z ∈ plans (atCuts b a d) v u → z ∈ plans (atCuts b c e) v u := by
  apply liftPlan
  rintro (_|_|s) h
  · exact h
  · exact h
  obtain ⟨m,t,⟨k,⟨i,j,l,n,o,p⟩,q,r,w,x⟩,y⟩ := h
  have trans (i j k : Moment) (h : i.through j = true) (g : j.through k = true) :
      i.through k = true := by
    simp only [Moment.through_iff] at *
    omega
  refine ⟨m,t,⟨k,⟨i,j,l,n,trans _ a c o act,trans _ d e p news⟩,q,r,trans _ a c w act,x⟩,?_⟩
  intro mode
  obtain ⟨info,msg,mem,f,g,h1,h2,h3,h4,h5,h6,h7,h8⟩ := y mode
  refine ⟨?_,msg,mem,f,g,h1,h2,h3,trans _ d e h4 news,h5,h6,trans _ d e h7 news,h8⟩
  cases k : s.crew <;> simp only [informed,k,atCuts] at info ⊢
  exact trans _ _ _ info news




theorem newsOnly (b : Book) (a d e : Moment)
    (hd : b.order.seen.through d = true) (he : b.order.seen.through e = true) (u z) :
    z ∈ plans (atCuts b a d) .actual u ↔ z ∈ plans (atCuts b a e) .actual u := by
  have move (x y : Moment) (hy : b.order.seen.through y = true) :
      ∀ r, Can (atCuts b a x) .actual r → Can (atCuts b a y) .actual r := by
    rintro (_|_|s) h
    · exact h
    · exact h
    obtain ⟨m,t,⟨k,⟨i,j,l,n,o,_⟩,q,r,w,crew,lineOK⟩,_⟩ := h
    refine ⟨m,t,⟨k,⟨i,j,l,n,o,?_⟩,q,r,w,crew,lineOK⟩,by simp⟩
    obtain ⟨_,_,_,_,_,useOK,_⟩ := lineOK.2
    simp only [Production.use,Bool.and_eq_true,atCuts] at useOK
    have known : s.paper.terms.known.through b.order.seen = true := useOK.1.2
    change s.paper.terms.known.through y = true
    simp only [Moment.through_iff] at known hy ⊢
    omega
  exact ⟨liftPlan u z (move d e he),liftPlan u z (move e d hd)⟩




theorem cover (b v r) (ok : Valid b) (h : Can b v r) (pos : 0 < units r) :
    Covers b.order.seen b.order.pact b.order.equipment b.order.job b.order.switches := by
  apply (Shift.chain_iff ..).mpr
  intro w mem
  have widen (ds : List Production.Pact) (sub : ∀ d ∈ ds, d ∈ b.order.pact)
      (h : ∃ a ∈ b.order.equipment, Production.accessible w b.order.seen ds a = true) :
      ∃ a ∈ b.order.equipment, Production.accessible w b.order.seen b.order.pact a = true := by
    obtain ⟨a,m,k⟩ := h
    refine ⟨a,m,?_⟩
    simp only [Production.accessible,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true] at k ⊢
    refine ⟨k.1,?_⟩
    rcases k.2 with own|⟨d,p,q⟩
    · exact .inl own
    exact .inr ⟨d,sub _ p,q⟩
  cases r with
  | off => exact False.elim ((Nat.lt_irrefl 0) pos)
  | own => exact widen [] (by simp) ((Shift.chain_iff ..).mp h w mem)
  | via s =>
    obtain ⟨m,t,app,_⟩ := h
    have path := app.2.2.2.2.2.2.1 w mem
    have d := (ok.2.2.2.2.2.2.2.1.2 _ m).1
    apply widen _ _ path
    split <;> simp [d]

end Dogma.Injury.Preparation.PlantOrders
