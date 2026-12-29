import Dogma.AgreementCap






set_option autoImplicit false
namespace Dogma.Redress.Cap.LaterBargain

structure Trial where
  file : Intent.File
  later : Moment

def Trial.first (x : Trial) := x.file.terms.signed
def Trial.event (x : Trial) := x.file.entry.incident.event
def Trial.second (x : Trial) : Intent.File :=
  {x.file with terms := {x.file.terms with signed := x.later}}

structure State where
  actual : Nat
  profit : Nat
  signal : Key
  deriving Repr, DecidableEq



structure Information where
  arrives : Moment
  observed : Key
  rest : List State
  deriving Repr, DecidableEq

def realized (x : Trial) (i : Information) : State :=
  ⟨x.file.entry.actual, x.file.entry.profit, i.observed⟩

def possible (x : Trial) (i : Information) (t : Moment) :=
  (realized x i :: i.rest).filter fun w => !i.arrives.through t || w.signal == i.observed

def Compatible (x : Trial) (i : Information) (t : Moment) (w : State) :=
  (w = realized x i ∨ w ∈ i.rest) ∧ (i.arrives.through t = true → w.signal = i.observed)

theorem possible_iff (x i t w) :
    w ∈ possible x i t ↔ Compatible x i t w := by
  rw [possible,List.mem_filter,List.mem_cons]
  cases h : i.arrives.through t <;> simp [Compatible,h]

theorem actual_possible (x i t) : realized x i ∈ possible x i t :=
  (possible_iff ..).mpr ⟨Or.inl rfl, fun _ => rfl⟩

theorem retained {x i a b w} (order : Moment.through a b = true)
    (h : w ∈ possible x i b) : w ∈ possible x i a := by
  obtain ⟨p,q⟩ := (possible_iff ..).mp h
  refine (possible_iff ..).mpr ⟨p,fun d => q ?_⟩
  simp only [Moment.through_iff] at order d ⊢
  omega

def damage (w : State) := w.actual + w.profit
def ceiling (x : Trial) (w : State) :=
  statutory {x.file.entry with actual := w.actual, profit := w.profit} x.file.statute



def stake (x : Trial) (w : State) := ceiling x w - x.file.terms.cap

theorem stake_iff (x w n) :
    stake x w = n ↔
      (ceiling x w ≤ x.file.terms.cap ∧ n = 0) ∨
      (x.file.terms.cap < ceiling x w ∧ x.file.terms.cap + n = ceiling x w) := by
  unfold stake
  omega

theorem stake_bound (x w) : stake x w ≤ ceiling x w ∧ ceiling x w ≤ damage w :=
  ⟨Nat.sub_le .., maximum {x.file.entry with actual := w.actual, profit := w.profit} x.file.statute⟩

def values (x i t) (g : State → Nat) := (possible x i t).map g

theorem values_iff (x i t g n) :
    n ∈ values x i t g ↔ ∃ w, Compatible x i t w ∧ g w = n := by
  simp only [values,List.mem_map,possible_iff]

def uncertain (x i t) (g : State → Nat) :=
  (possible x i t).any fun w => g w != g (realized x i)



theorem uncertain_iff (x i t g) :
    uncertain x i t g = true ↔
      ∃ w u, Compatible x i t w ∧ Compatible x i t u ∧ g w ≠ g u := by
  simp only [uncertain,List.any_eq_true,possible_iff,bne_iff_ne]
  constructor
  · rintro ⟨w,h,k⟩
    exact ⟨w,realized x i,h,(possible_iff ..).mp (actual_possible ..),k⟩
  · rintro ⟨w,u,h,k,d⟩
    by_cases e : g w = g (realized x i)
    · exact ⟨u,k,fun z => d (e.trans z.symm)⟩
    exact ⟨w,h,e⟩

theorem exact_iff (x i t g) :
    uncertain x i t g = false ↔
      ∀ w, Compatible x i t w → g w = g (realized x i) := by
  rw [← Bool.not_eq_true]
  simp [uncertain,List.any_eq_true,possible_iff]

theorem values_subset (x i g) (ord : x.first.through x.later = true) :
    ∀ n, n ∈ values x i x.later g → n ∈ values x i x.first g := by
  intro n h
  obtain ⟨w,p,rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨w,retained ord p,rfl⟩


def learns (x : Trial) (i : Information) (g : State → Nat) :=
  (values x i x.first g).any fun n => (values x i x.later g).all fun m => n != m

theorem learns_iff (x i g) (ord : x.first.through x.later = true) :
    learns x i g = true ↔
      (∀ n, n ∈ values x i x.later g → n ∈ values x i x.first g) ∧
      ∃ n, n ∈ values x i x.first g ∧ n ∉ values x i x.later g := by
  rw [and_iff_right (values_subset x i g ord)]
  simp only [learns,List.any_eq_true,List.all_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨n,h,p⟩
    exact ⟨n,h,fun k => p n k rfl⟩
  · rintro ⟨n,h,p⟩
    exact ⟨n,h,fun m k e => p (e.symm ▸ k)⟩

theorem resolution (x i g) (ord : x.first.through x.later = true)
    (known : uncertain x i x.later g = false) :
    learns x i g = true ↔ uncertain x i x.first g = true := by
  rw [learns_iff _ _ _ ord]
  rw [and_iff_right (values_subset x i g ord)]
  simp only [uncertain,List.any_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨n,h,p⟩
    obtain ⟨w,k,rfl⟩ := List.mem_map.mp h
    exact ⟨w,k,fun e => p (List.mem_map.mpr ⟨_,actual_possible ..,e.symm⟩)⟩
  · rintro ⟨w,k,d⟩
    refine ⟨_,List.mem_map.mpr ⟨w,k,rfl⟩,fun h => ?_⟩
    obtain ⟨u,b,e⟩ := (values_iff ..).mp h
    exact d (e.symm.trans ((exact_iff ..).mp known u b))

end Dogma.Redress.Cap.LaterBargain
