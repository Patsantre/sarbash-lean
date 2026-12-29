import Dogma.AfterBurdenCash




set_option autoImplicit false
namespace Dogma.Guarantee.Main.AfterBurden.Timing

structure Calendar where
  arose : Moment
  challenged : Moment
  found : Moment

def position (h : History) (k : Calendar) (t : Moment) : Position :=
  let a := h.position
  {a with
    plea:={a.plea with principalPlea:=a.plea.principalPlea && k.arose.through t}
    disputes:=a.disputes && k.challenged.through t}

def atCut (h : History) (k : Calendar) (t : Moment) :=
  {h with position:=position h k t, finding:=if k.found.through t then h.finding else none}

def assess (h : History) (k : Calendar) (t : Moment) := evaluate (atCut h k t) t

theorem valid (h k t) (z : Report) :
    assess h k t=some z ↔ Valid h.opening h.position t (window h.events t) ∧
      z=compute (atCut h k t) t (window h.events t) := by
  rw [assess,evaluation]
  rfl

theorem unchanged (h k t) :
    (∃ z, assess h k t=some z) ↔ ∃ z, evaluate h t=some z := by
  simp only [valid,evaluation]
  exact ⟨fun ⟨_,a,_⟩ => ⟨_,a,rfl⟩,fun ⟨_,a,_⟩ => ⟨_,a,rfl⟩⟩

theorem boundary {h k t z} (ok : assess h k t=some z) :
    (z.retained=true ↔ h.position.plea.source=.main ∧
       h.position.plea.principalPlea=true ∧ k.arose.through t=true) ∧
    (z.defense=true ↔ z.retained=true ∧ h.position.disputes=true ∧
       k.challenged.through t=true) ∧
    (∀ n, z.available=some n ↔ k.found.through t=true ∧
       Authorized h (window h.events t) n) := by
  have d := ((report_iff ..).mp ok).2
  refine ⟨d.kept.trans ?_,d.may.trans ?_,fun n => (d.limit n).trans ?_⟩
  · simp only [atCut,position,Bool.and_eq_true]
  · simp only [atCut,position,Bool.and_eq_true]
  · cases e : k.found.through t <;> simp [Authorized,atCut,position,e]

theorem active {h k t z} (ok : assess h k t=some z) :
    z.defense=true ↔ Opportunity h.opening h.position t ∧
      k.arose.through t=true ∧ k.challenged.through t=true := by
  obtain ⟨_,e⟩ := (valid ..).mp ok
  rw [e]
  change mayDefend h.opening (position h k t) t=true ↔ _
  rw [defense_iff]
  simp [Opportunity,position,Addresses,and_assoc,and_left_comm,and_comm]

theorem seek {h k t z} (ok : assess h k t=some z) (n) :
    maySeek z n=true ↔ Opportunity h.opening h.position t ∧
      k.arose.through t=true ∧ k.challenged.through t=true ∧ k.found.through t=true ∧
      ∃ cap, Authorized h (window h.events t) cap ∧ 0<n ∧ n≤cap := by
  simp only [maySeek,Bool.and_eq_true,active ok,any_iff,(boundary ok).2.2,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨o,a,b⟩,m,⟨f,c⟩,u⟩
    exact ⟨o,a,b,f,m,c,u⟩
  · rintro ⟨o,a,b,f,m,c,u⟩
    exact ⟨⟨o,a,b⟩,m,⟨f,c⟩,u⟩

theorem principal {h k t z} (ok : assess h k t=some z) (yes : z.retained=true)
    (due answer) (a : answer ∈ Autonomy.outcomes .text h.position.plea due) :
    answer.1=true ∧ (h.position.plea.fact ∉ h.position.plea.clause → answer.2=due) := by
  have b := (valid ..).mp ok
  obtain ⟨s,q,_⟩ := (boundary ok).1.mp yes
  exact separate_plea h.opening h.position due answer ((kept_iff ..).mpr ⟨b.1.2.1,s,q⟩) a

theorem cash {h k t z} (ok : assess h k t=some z) :
    ∃ a, evaluate h t=some a ∧ a.filing=z.filing ∧ a.initiation=z.initiation ∧
      a.bank=z.bank ∧ a.covered=z.covered ∧ a.recovered=z.recovered ∧ burden a=burden z := by
  obtain ⟨v,rfl⟩ := (valid ..).mp ok
  exact ⟨_,(evaluation ..).mpr ⟨v,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem past (h : History) (k : Calendar) (t : Moment) (a : k.arose.through t=true) (b : k.challenged.through t=true)
    (c : k.found.through t=true) : assess h k t=evaluate h t := by
  simp [assess,atCut,position,a,b,c]
theorem late {h k a b x y} (p : assess h k a=some x) (q : assess h k b=some y)
    (early : k.arose.through a=false) (later : k.arose.through b=true)
    (plea : k.challenged.through b=true) (o : Opportunity h.opening h.position b) :
    x.retained=false ∧ x.defense=false ∧ y.retained=true ∧ y.defense=true := by
  have m := (active q).mpr ⟨o,later,plea⟩
  refine ⟨?_,?_,((boundary q).2.1.mp m).1,m⟩
  · simp [←Bool.not_eq_true,(boundary p).1,early]
  · simp [←Bool.not_eq_true,active p,early]
end Dogma.Guarantee.Main.AfterBurden.Timing
