/- Basta cualquiera de los dos conjuntos de clases de x, por separado. -/
import BandaRutas

namespace Banda
open Salidas Copa SieteRelojes

def Resto (p : Bool) (x : Nat) :=
  x%15=2 ∨ x%15=5 ∨ (p=true ∧ x%15=11) ∨
    (p=false ∧ (x%15=8 ∨ x%15=14))

theorem signos (i m : Nat) :
    (9^i*(3*m))%5=(3*m)%5 ∨ (9^i*(3*m)+3*m)%5=0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega

theorem clases {p : Bool} (m i : Nat) (hm : m%4=3)
    (hp : Permiso p m) : Resto p ((9^i*(3*m))/4) := by
  have hl := lugar m i hm
  have he := signos i m
  cases p <;> simp [Permiso,Resto] at hp ⊢ <;> omega

def Cubierta (p : Bool) (C Y : Nat) :=
  ∀ x, Resto p x → Y≤2*x → x≤C*Y → Acierto x

theorem recorte (B : Nat) (hb : ∀ i, i<2^74 → 9^i≤B)
    {Y : Nat} (hY : 0<Y) (p : Bool) (hs : Cubierta p (1769472*B) Y) :
    ∀ n, 0<n → n≤288*Y → Llega n := by
  have hc : Criba p Y := by
    intro m hm hl hu hp
    apply comun m hm
    intro hr i hi
    have hz := lugar m i hr
    have hq : 9^i*(3*m)≤4*(1769472*B*Y) := by
      have h1 := Nat.mul_le_mul (hb i hi) (show 3*m≤7077888*Y by omega)
      rw [Nat.mul_left_comm B 7077888,← Nat.mul_assoc 7077888] at h1
      rw [← Nat.mul_assoc 4,← Nat.mul_assoc 4]
      exact h1
    exact hs _ (clases m i hr hp) (by omega) (by omega)
  have ha : Impares (4*Y) := by
    cases p
    · exact cubre_false hc
    · exact cubre_true hc
  intro n hn hu
  exact hasta (by omega) (de_impares (by omega) ha) n hn (by omega)

#print axioms recorte

theorem fallos_por_clases : ∃ C, 0<C ∧
    ∀ n, 0<n → ¬ Llega n → ∀ Y, 0<Y → n≤288*Y → ∀ p,
      ∃ x, Resto p x ∧ Y≤2*x ∧ x≤C*Y ∧ ¬Acierto x := by
  obtain ⟨B,hB,hb⟩ := cota_potencia (2^74)
  refine ⟨1769472*B,by omega,?_⟩
  intro n hn he Y hY hu p
  apply Classical.byContradiction
  intro hh
  apply he
  apply recorte B hb hY p _ n hn hu
  intro x hx hl ht
  exact Classical.byContradiction (fun ha => hh ⟨x,hx,hl,ht,ha⟩)

theorem solo_tres : (∀ n, 0<n → Llega n) ↔
    ∀ x, (x%15=2 ∨ x%15=5 ∨ x%15=11) → Acierto x := by
  constructor
  · intro h x hx
    exact SieteRelojes.equivalencia.mp h x (by omega)
  intro h n hn
  obtain ⟨C,_,hf⟩ := fallos_por_clases
  apply Classical.byContradiction
  intro he
  obtain ⟨x,hx,_,_,ha⟩ := hf n hn he n hn (by omega) true
  simp [Resto] at hx
  exact ha (h x hx)

#print axioms fallos_por_clases
#print axioms solo_tres
end Banda
