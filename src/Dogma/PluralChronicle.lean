import Dogma.PluralPriority
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Plural.External.Schedule
open Active

theorem subset (t es ys) (a : Order.Prior t es ys) (e) (m : e∈ys) : e∈es := by
  induction a with
  | nil => cases m
  | keep _ ih => exact List.mem_cons.mpr ((List.mem_cons.mp m).imp_right ih)
  | defer _ _ ih => exact List.mem_cons_of_mem _ (ih m)

theorem orderings (x ts t es) (h : t∈marks x) (b : Covered x ts es) :
    Order.ways t (es.map (change x ts))=(Order.ways t es).map (List.map (change x ts)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have g := ih (fun i u => b i (List.mem_cons_of_mem _ u))
    have u : (change x ts e).time=t ↔ e.time=t :=
      (atMark x ts _ _ (b e (by simp)) h).2.2.2
    simp only [Order.ways,List.map_cons,List.map_append,g,List.map_map]
    by_cases k : e.time=t <;> simp [u,k] <;> rfl

def dated (x : History) (es : List Letter) (w : Wire) :=
  if !toAll x.c || x.effect==.acceptance then some true
  else Order.agree w.time es (earlierResult x w)

theorem aligned (x ts es w) (a : (w : Wire)∈wires x) (b : Covered x ts es) :
    dated x (es.map (change x ts)) w=dated x es w := by
  have h := (closed x).2.2.2 w a
  have m (y) (all : y∈Order.ways w.time es) :
      earlierResult x w (y.map (change x ts))=earlierResult x w y := by
    have d := (Order.histories ..).mp all
    unfold earlierResult
    rw [address x ts _ _ _ _ h (fun e m => b e (subset _ _ _ d e m))]
  have same (i : Bool) :
      ((Order.ways w.time (es.map (change x ts))).all
        (fun z => earlierResult x w z==some i))=
      ((Order.ways w.time es).all (fun z => earlierResult x w z==some i)) := by
    rw [orderings _ _ _ _ h b,Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    constructor
    · intro k y u
      rw [←m y u]
      exact k _ (List.mem_map.mpr ⟨y,u,rfl⟩)
    · intro k z u
      obtain ⟨y,q,rfl⟩ := List.mem_map.mp u
      rw [m _ q]
      exact k _ q
  simp only [dated,Order.agree,same]

def trace (x : History) (ys : List Letter) := messages x++ys
def atEnd (x : History) (es : List Letter) (d : Person) :=
  target x.priority x.c.atDebt d (after x.asOf) es

def Equivalent (x : History) (es fs : List Letter) :=
  (∀ w∈wires x,dated x es w=dated x fs w) ∧ ∀ d,atEnd x es d=atEnd x fs d

theorem given (x ts) : (messages x).map (change x ts)=messages x := by
  have k : ∀ y∈messages x,y.time∈marks x := (closed x).1.2.2.2.2.2
  generalize messages x=ys at k ⊢
  induction ys with
  | nil => rfl
  | cons e es ih =>
    have eq : change x ts e=e := by simp [change,identity x ts _ (k e (by simp))]
    rw [List.map_cons,eq,ih (fun i a => k i (List.mem_cons_of_mem _ a))]

theorem sameHistory (x ys) (h : Dated x ys) :
    ∃ fs∈pool x,Equivalent x (trace x fs) (trace x ys) := by
  let ts := ys.map Item.time
  have a : Covered x ts (trace x ys) := by
    intro e m
    rcases (Window.member ..).mp m with u|u
    · exact .inl ((closed x).1.2.2.2.2.2 e u)
    exact .inr (List.mem_map.mpr ⟨e,u,rfl⟩)
  have k : trace x (ys.map (change x ts))=(trace x ys).map (change x ts) := by
    rw [trace,trace,List.map_append,given]
  refine ⟨_,comprehensive _ _ h,?_⟩
  rw [k]
  exact ⟨fun w e => aligned _ _ _ _ e a,fun d => address x ts _ d _ _ (closed x).2.2.1 a⟩

theorem universal (x) (P : List Letter → Prop)
    (g : ∀ es fs,Equivalent x es fs → P es → P fs) :
    (∀ ys∈pool x,P (trace x ys)) ↔ ∀ ys,Dated x ys → P (trace x ys) := by
  constructor
  · intro k ys m
    obtain ⟨zs,a,b⟩ := sameHistory x ys m
    exact g _ _ b (k _ a)
  · exact fun k ys h => k ys (sound _ _ _ _ h)
end Dogma.Plural.External.Schedule
