import RamasAltas

/-!
  En el parámetro original se recupera, para cada k, un conjunto
  de terminaciones disjuntas de igual peso con una visita alta.
-/
namespace TablaAlta
open Salidas Finset

variable {a b n y i k x d e f g m u : ℕ} {r : Bool}

def tramo (e : ℕ) (S : Finset ℕ) := S.image (fun i => e+2*i)

theorem largo (e : ℕ) (S : Finset ℕ) : (tramo e S).card=S.card := by
  apply card_image_of_injective
  intro x y h
  dsimp at h
  omega

theorem juntos (he : e≤1) (hf : f≤1) (h : e≠f) (S U : Finset ℕ) :
    (tramo e S ∪ tramo f U).card=S.card+U.card := by
  have d : Disjoint (tramo e S) (tramo f U) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    omega
  rw [card_union_of_disjoint d,largo,largo]

theorem todas (k a b n y : ℕ) (r : Bool)
    (ha : a%3=0) (ho : a%2=1) (hb : b%2=0) (hr : y%3=resto r) :
    ∃ S : Finset ℕ, S.card=visitas k a b r ∧ ∀ i∈S, Buena k a b n y i := by
  induction k generalizing a b n y r with
  | zero =>
    rw [visitas]
    by_cases h : a<b
    · exact ⟨∅,by simp [h],by simp⟩
    by_cases t : exito a b r
    · refine ⟨range (2^0),by simp [h,t],?_⟩
      intro i hi
      obtain ⟨rfl,ht⟩ := t
      exact directa (by omega) ht hr ha (mem_range.mp hi) n
    · exact ⟨∅,by simp [h,t],by simp⟩
  | succ k ih =>
    rw [visitas]
    by_cases h : a<b
    · exact ⟨∅,by simp [h],by simp⟩
    by_cases t : exito a b r
    · refine ⟨range (2^(k+1)),by simp [h,t],?_⟩
      intro i hi
      obtain ⟨rfl,ht⟩ := t
      exact directa (by omega) ht hr ha (mem_range.mp hi) n
    rw [ite_eq_right h,ite_eq_right t]
    have hab : b<a := by omega
    let e := y%2
    let f := 1-e
    have he : e≤1 := by unfold e;omega
    have hf : f≤1 := by unfold f;omega
    have hd : e≠f := by unfold f;omega
    have h0 : (y+a*e)%2=0 := by rw [Nat.add_mod,Nat.mul_mod,ho,one_mul];unfold e;omega
    have h1 : (y+a*f)%2=1 := by rw [Nat.add_mod,Nat.mul_mod,ho,one_mul];unfold f e;omega
    obtain ⟨rt,p⟩ := hijoPar hr ha h0
    obtain ⟨ru,q⟩ := hijoImpar h1
    obtain ⟨S,hS,bs⟩ := ih a (2*b) (n+b*e) _ _ ha ho (by omega) rt
    obtain ⟨U,hU,bu⟩ := ih (3*a) (2*b) (n+b*f) _ _ (by omega) (by omega) (by omega) ru
    refine ⟨tramo e S ∪ tramo f U,by rw [juntos he hf hd,hS,hU],?_⟩
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact traer hab he p (bs j hj)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact traer hab hf q (bu j hj)

/-- El error en la fracción es a lo sumo 1/u, con u>0 tan grande como se elija. -/
theorem piso (n : ℕ) (ha : a%3=0) (ho : a%2=1) (hb : b%2=0) (hp : 0<b)
    (hr : y%3=resto r) (hu : 15*u^2*a≤k) :
    ∃ S : Finset ℕ, (∀ i∈S, Buena k a b n y i) ∧
      u*valor a b r*2^k ≤ 29*(u*S.card+2^k) := by
  obtain ⟨S,hS,g⟩ := todas k a b n y r ha ho hb hr
  exact ⟨S,g,by rw [hS];exact garantia hp hu r⟩

theorem deDos (n : ℕ) (ha : a%3=0) (ho : a%2=1) (hb : b%2=0) (hp : 0<b)
    (hr : y%3=resto r) (hu : 15*u^2*a≤k) (hx : 2*b≤a) :
    ∃ S : Finset ℕ, (∀ i∈S, Buena k a b n y i) ∧
      u*4*2^k ≤ 29*(u*S.card+2^k) := by
  obtain ⟨S,g,hS⟩ := piso n ha ho hb hp hr hu
  have c := (limites a b r).2.2.1 hx
  exact ⟨S,g,le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u c)) hS⟩

#print axioms todas
#print axioms piso
#print axioms deDos
end TablaAlta
