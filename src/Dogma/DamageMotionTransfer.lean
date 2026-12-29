import Dogma.DamageMotionDecision
set_option autoImplicit false
namespace Dogma.DamageMotion
open Redress



def Fails (m : Policy) (e : Evidence) := e = .no ∨ (m = .risk ∧ e = .unknown)

def Deduction (m : Policy) (x : Case) (t : Moment) (k : Nat) :=
  (weight x t .part = .yes ∧ k = x.harm.disputed) ∨
  (Fails m (weight x t .part) ∧ k = 0)

def residual (x : Case) (k : Nat) : Injury.Impact :=
  {impact x with loss := {x.harm.loss with units := x.harm.loss.units - k}}

def recovered (x : Case) (t : Moment) (k : Nat) :=
  Injury.recovery (residual x k) x.harm.cut (cutOff x t)



theorem recovered_iff (x t k b) :
    recovered x t k = some b ↔ k < x.harm.loss.units ∧
      ∃ a, Source x t a ∧ {a with units := x.harm.loss.units-k} = b := by
  rw [recovered,Injury.remedy]
  simp only [Source,liability,residual,impact,Interest,newDuty]
  constructor
  · rintro ⟨a,c,d,e,f,⟨g,h,i,j,l,o,p,u⟩,q,rfl⟩
    exact ⟨by omega,_,⟨a,c,d,e,f,⟨g,h,i,j,l,o,p,by omega⟩,q,rfl⟩,rfl⟩
  · rintro ⟨u,_,⟨a,c,d,e,f,⟨g,h,i,j,l,o,p,_⟩,q,rfl⟩,rfl⟩
    exact ⟨a,c,d,e,f,⟨g,h,i,j,l,o,p,by omega⟩,q,rfl⟩

theorem amount_grant_iff (x t k b) :
    amount x t k = .grant (.damages b) ↔
      proofAt x t .presence = .yes ∧ proofAt x t .causation = .yes ∧
      standardAt x t = some true ∧ recovered x t k = some b := by
  rw [amount_iff,recovered_iff]
  simp only [AmountRule,Balance,gross_iff]
  constructor
  · rintro (⟨_,e⟩ | ⟨a,ha,(⟨n,⟨p,c,s,_,rfl⟩,bal⟩ | ⟨_,e⟩)⟩)
    · cases e
    · rcases bal with (⟨_,e⟩ | ⟨_,e⟩ | ⟨u,hu,eq,e⟩)
      · cases e
      · cases e
      · rw [show x.harm.loss.units-k = u by omega]
        cases e
        exact ⟨p,c,s,by omega,a,ha,rfl⟩
    · cases e
  · rintro ⟨p,c,s,lt,a,ha,rfl⟩
    exact .inr ⟨a,ha,.inl ⟨_,⟨p,c,s,by omega,rfl⟩,
      .inr (.inr ⟨x.harm.loss.units-k,by omega,by omega,rfl⟩)⟩⟩

private theorem proof_pass (m p e y v) :
    weigh m (.proof p) e y (.negative p) = .grant v ↔ e = .yes ∧ y = .grant v := by
  cases e <;> cases m <;> simp [weigh]

private theorem defence_pass (m d e y v) :
    weigh m (.defence d) e (.excluded d) y = .grant v ↔ Fails m e ∧ y = .grant v := by
  cases e <;> cases m <;> simp [weigh,Fails]

private theorem file_pass (m e y v) :
    weigh m .file e y .notLiable = .grant v ↔ e = .yes ∧ y = .grant v := by
  cases e <;> cases m <;> simp [weigh]

private theorem part_pass (m x t b) :
    weigh m (.defence .part) (weight x t .part) (amount x t x.harm.disputed)
      (amount x t 0) = .grant (.damages b) ↔
    ∃ k, Deduction m x t k ∧ amount x t k = .grant (.damages b) := by
  cases h : weight x t .part <;> cases m <;> simp [weigh,Deduction,Fails,h]



theorem damages_iff (m x t b) :
    decideCase m x t .damages = .grant (.damages b) ↔
      phase x t = .decided ∧ Fails m (weight x t .liability) ∧ liability x t = .yes ∧
      proofAt x t .presence = .yes ∧ proofAt x t .causation = .yes ∧
      Fails m (weight x t .admissibility) ∧ standardAt x t = some true ∧
      ∃ k, Deduction m x t k ∧ recovered x t k = some b := by
  cases h : phase x t with
  | outside | pending => simp [decideCase,h]
  | decided =>
    simp [decideCase,h,defence_pass,file_pass,damages,proof_pass,part_pass,amount_grant_iff]
    intro _ _ p c _
    constructor
    · rintro ⟨k,d,_,_,s,r⟩
      exact ⟨s,k,d,r⟩
    · rintro ⟨s,k,d,r⟩
      exact ⟨k,d,p,c,s,r⟩

theorem penalty_grant_iff (m x t v) :
    decideCase m x t .penalty = .grant (.penalty v) ↔
      phase x t = .decided ∧ Fails m (weight x t .liability) ∧ liability x t = .yes ∧
      Forfeit.Covered x.title x.day (cutOff x t) ∧ x.title.chosen = v := by
  cases h : phase x t with
  | outside | pending => simp [decideCase,h]
  | decided =>
    simp [decideCase,h,defence_pass,file_pass,penalty_iff,PenaltyRule,Covered]
    exact fun _ a => by simp [a,eq_comm]


def Timely (x : Case) (t : Moment) :=
  x.harm.cut.through (cutOff x t) = true ∧ x.harm.known.through (cutOff x t) = true ∧
  x.harm.loss.atTime.through x.harm.cut = true ∧ x.harm.loss.atTime.through x.harm.known = true

theorem material_pair (x t k b) :
    Forfeit.Covered x.title x.day (cutOff x t) ∧ recovered x t k = some b ↔
      Timely x t ∧ Forfeit.pair .business .text x.title x.day (cutOff x t)
        (residual x k).loss = (.yes,some b) := by
  rw [recovered,Injury.remedy,Forfeit.both]
  simp only [Timely,residual,impact]
  exact ⟨fun ⟨c,a,d,e,f,r⟩ => ⟨⟨a,d,e,f⟩,c,r⟩,fun ⟨⟨a,d,e,f⟩,c,r⟩ => ⟨c,a,d,e,f,r⟩⟩




theorem paired_iff (m x t b v) :
    decideCase m x t .damages = .grant (.damages b) ∧
    decideCase m x t .penalty = .grant (.penalty v) ↔
    phase x t = .decided ∧ Fails m (weight x t .liability) ∧
    Fails m (weight x t .admissibility) ∧
    (∀ p, burden x t .damages p = some ((debt x).creditor,.yes)) ∧
    standardAt x t = some true ∧ x.title.chosen = v ∧
    ∃ k, Deduction m x t k ∧ Timely x t ∧
      Forfeit.pair .business .text x.title x.day (cutOff x t)
        (residual x k).loss = (.yes,some b) := by
  rw [damages_iff,penalty_grant_iff]
  constructor
  · rintro ⟨⟨h,w,_,e,c,g,s,k,d,r⟩,_,_,_,cover,z⟩
    refine ⟨h,w,g,?_,s,z,k,d,(material_pair ..).mp ⟨cover,r⟩⟩
    intro p
    apply (burden_iff ..).mpr
    refine ⟨rfl,?_,rfl,?_⟩
    · unfold phase at h
      split at h
      · assumption
      · contradiction
    · cases p
      · exact e
      · exact c
  · rintro ⟨h,w,g,both,s,z,k,d,pair⟩
    obtain ⟨cover,r⟩ := (material_pair ..).mpr pair
    obtain ⟨_,_,_,_,l,_⟩ := (Injury.remedy ..).mp r
    have ok (p) := ((burden_iff ..).mp (both p)).2.2.2
    exact ⟨⟨h,w,l,ok .presence,ok .causation,g,s,k,d,r⟩,h,w,l,cover,z⟩



theorem reduced_only_if (m x t b) (h : decideCase m x t .damages = .grant (.damages b))
    (lt : b.units < x.harm.loss.units) :
    finding x t .part = some .yes ∧ b.units + x.harm.disputed = x.harm.loss.units := by
  obtain ⟨p,_,_,_,_,_,_,k,d,r⟩ := (damages_iff ..).mp h
  obtain ⟨u,a,_,rfl⟩ := (recovered_iff ..).mp r
  change x.harm.loss.units - k < x.harm.loss.units at lt
  rcases d with (⟨w,rfl⟩ | ⟨_,rfl⟩)
  · exact ⟨by unfold weight at w; simp [finding,p,w],Nat.sub_add_cancel (Nat.le_of_lt u)⟩
  · omega

theorem confirmed_balance (m x t a r)
    (p : finding x t .part = some .yes) (l : Fails m (weight x t .liability))
    (g : Fails m (weight x t .admissibility)) (s : Source x t a)
    (u : proofAt x t .presence = .yes) (v : proofAt x t .causation = .yes)
    (q : standardAt x t = some true) :
    decideCase m x t .damages = r ↔ Balance a x.harm.loss.units x.harm.disputed r := by
  have f := (original_iff ..).mpr s
  obtain ⟨_,_,_,_,liable,⟨_,_,_,_,_,_,_,pos⟩,_,_⟩ := s
  have val := (gross_iff x t _).mpr ⟨u,v,q,pos,rfl⟩
  simp [finding] at p
  change phase x t = .decided ∧ weight x t .part = .yes at p
  rw [← subtract_iff]
  rcases l with l | ⟨ml,l⟩ <;> rcases g with g | ⟨mg,g⟩ <;> subst_vars <;>
    simp [decideCase,p.1,damages,p.2,l,g,liable,u,v,weigh,amount,f,val]

end Dogma.DamageMotion
