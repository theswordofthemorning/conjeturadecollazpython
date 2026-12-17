/- De los índices impares a una proporción fija para las siete reuniones. -/
import BandaSiete
import BandaSeis

namespace Banda
open Salidas Copa SaltoTrece SieteRelojes

theorem de_impares {Y : Nat} (hY : 0<Y) (h : Impares Y) : Hipotesis Y := by
  intro n hl hu
  obtain ⟨k,v,he,hv⟩ := descomponer n (by omega)
  induction k generalizing n v with
  | zero =>
    simp at he
    exact h n (by omega) hl (by omega)
  | succ k ih =>
    let a := 2^k*v
    have hn : n=2*a := by rw [he,Nat.pow_succ',Nat.mul_assoc]
    by_cases hs : n≤256*Y
    · have ht : Une (3*a) (2*(3*a)) := by
        apply ih (n:=3*a) (v:=3*v) (by omega) (by omega) _ (by omega)
        exact Nat.mul_left_comm _ _ _
      rw [hn]
      have hb := doble_triple (2*a) (by omega)
      rw [show 3*(2*a)=2*(3*a) by omega] at hb
      exact (doble_triple a (by omega)).encadena (ht.encadena hb.inv)
    · have ht := ih (n:=a) (v:=v) (by omega) (by omega) rfl hv
      have hb := tres_cuatro (n:=4*a-1) hY h (by omega) (by omega) (by omega)
      rw [show 4*a-1+1=2*(2*a) by omega] at hb
      rw [hn]
      exact ht.inv.encadena ((baja a (by omega)).inv.encadena hb)

theorem escala_impar {Y : Nat} (hY : 0<Y)
    (hs : ∀ m, m%4=3 → Y≤m → m≤8192*Y →
      ∀ i, i<2^74 → Acierto ((9^i*(3*m))/4)) :
    ∀ n, 0<n → n≤72*Y → Llega n := by
  apply hasta hY (de_impares hY ?_)
  intro m hm hl hu
  exact comun m hm (fun hr => hs m hr hl hu)

#print axioms escala_impar

theorem cota_potencia (N : Nat) : ∃ B, 0<B ∧ ∀ i, i<N → 9^i≤B := by
  exact ⟨9^N,Nat.pow_pos (by decide),fun i hi =>
    Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hi)⟩

theorem lugar (m i : Nat) (hm : m%4=3) :
    (9^i*(3*m))%12=9 ∧ 3*m≤9^i*(3*m) := by
  induction i with
  | zero => simp only [Nat.pow_zero,Nat.one_mul]; omega
  | succ i ih =>
    rw [Nat.pow_succ', Nat.mul_assoc]
    omega

def Buena (C Y : Nat) := ∀ x, x%3=2 → Y≤2*x → x≤C*Y → Acierto x

theorem escala_fija (B : Nat) (hb : ∀ i, i<2^74 → 9^i≤B)
    {Y : Nat} (hY : 0<Y) (hs : Buena (6144*B) Y) :
    ∀ n, 0<n → n≤72*Y → Llega n := by
  apply escala_impar hY
  intro m hm hl hu i hi
  have hz := lugar m i hm
  have hq : 9^i*(3*m)≤4*(6144*B*Y) := by
    have h1 := Nat.mul_le_mul (hb i hi) (show 3*m≤24576*Y by omega)
    rw [Nat.mul_left_comm B 24576,←Nat.mul_assoc 24576] at h1
    rw [← Nat.mul_assoc 4,← Nat.mul_assoc 4]
    exact h1
  exact hs _ (by omega) (by omega) (by omega)

#print axioms escala_fija

theorem excepciones : ∃ C, 0<C ∧
    ∀ n, 0<n → ¬ Llega n → ∀ Y, 0<Y → n≤72*Y →
      ∃ x, x%3=2 ∧ Y≤2*x ∧ x≤C*Y ∧ ¬Acierto x := by
  obtain ⟨B,hB,hb⟩ := cota_potencia (2^74)
  refine ⟨6144*B,by omega,?_⟩
  intro n hn he Y hY hu
  apply Classical.byContradiction
  intro hh
  apply he
  apply escala_fija B hb hY _ n hn hu
  intro x hx hl ht
  exact Classical.byContradiction (fun ha => hh ⟨x,hx,hl,ht,ha⟩)

theorem equivalencia_bandas : (∀ n, 0<n → Llega n) ↔
    ∀ C : Nat, 0<C → ∀ A, ∃ Y, A≤Y ∧ Buena C Y := by
  constructor
  · intro h C _ A
    exact ⟨A,Nat.le_refl _,fun x hx _ _ => SieteRelojes.equivalencia.mp h x hx⟩
  intro h n hn
  obtain ⟨C,hC,hf⟩ := excepciones
  obtain ⟨Y,hy,hs⟩ := h C hC n
  apply Classical.byContradiction
  intro he0
  obtain ⟨x,hx,hl,hu,he⟩ := hf n hn he0 Y (by omega) (by omega)
  exact he (hs x hx hl hu)

#print axioms excepciones
#print axioms equivalencia_bandas

end Banda
