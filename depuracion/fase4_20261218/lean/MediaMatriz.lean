import MediaSesgo

/- Suma de las exposiciones, incluyendo el bit de borde. Si el dato
   de partida es un intervalo sin paridad fijada se amplía al doble. -/
namespace Visitas
open Salidas Reinicios Finset
noncomputable section
variable {L b h q : ℕ}

theorem media_matriz (a : Regla) (u : ℕ) (hb : b%2=1) (hl : q+h≤L) :
    (∑ i∈range (2^L), exposicion a q h (u+2*b*i)) ≤
    normaliza a * (2:ℝ)^L * vector a (u%2) := by
  induction q generalizing u b L with
  | zero =>
    simp only [sin_prefijo]
    apply (media_fija u hb (show h≤L by omega)).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (normaliza_vale a u) (by positivity)
  | succ q ih =>
    cases L with
    | zero => omega
    | succ L =>
      let c := 3^(u%2)*b
      have hc : c%2=1 := cambia_paso u hb
      let f := fun k => matriz a (u%2) k * vector a k
      have rama (e : ℕ) :
          (∑ i∈range (2^L), exposicion a (q+1) h (u+2*b*(2*i+e))) ≤
          normaliza a * 2^L * f ((T u+c*e)%2) := by
        have k := ih (T u+c*e) hc (show q+h≤L by omega)
        apply le_trans _ ((mul_le_mul_of_nonneg_left k
          (matriz_pos a (u%2) ((T u+c*e)%2)).le).trans_eq (by unfold f; ring))
        rw [mul_sum]
        apply le_of_eq
        apply sum_congr rfl
        intro i _
        have g := cambio u b (2*i+e)
        have l : T (u+2*b*(2*i+e))=T u+c*e+2*c*i := by
          rw [g.2]
          unfold c
          ring
        rw [paso_exposicion,g.1,l,(cambio (T u+c*e) c i).1]
      rw [pow_succ' 2,pares]
      apply (add_le_add (rama 0) (rama 1)).trans
      simp only [mul_zero,add_zero,mul_one]
      rw [←mul_add,misma_suma f (T u) hc]
      have r := normaliza_pos a
      apply (mul_le_mul_of_nonneg_left (domina a (u%2))
        (by positivity : 0≤normaliza a*2^L)).trans
      rw [pow_succ]
      exact le_of_eq (by ring)

def coef (a : Regla) := normaliza a * (vector a 0 + vector a 1)

theorem coef_pos (a : Regla) : 0<coef a :=
  mul_pos (normaliza_pos _) (add_pos (vector_pos _ _) (vector_pos _ _))

theorem media_intervalo (a : Regla) (u : ℕ) (hl : q+h≤L) :
    (∑ i∈range (2^L), exposicion a q h (u+i)) ≤ coef a * 2^L := by
  have h1 : range (2^L) ⊆ range (2*2^L) := range_mono (by omega)
  apply le_trans (sum_le_sum_of_subset_of_nonneg h1
    (fun i _ _ => (exposicion_pos a q h (u+i)).le))
  rw [pares]
  have z (e : ℕ) :
      (∑ i∈range (2^L), exposicion a q h (u+(2*i+e))) ≤
      normaliza a * (2:ℝ)^L * vector a ((u+e)%2) := by
    apply le_trans _ (media_matriz a (u+e) (b:=1) (by decide) hl)
    exact le_of_eq (sum_congr rfl (fun i _ => by rw [show u+(2*i+e)=u+e+2*1*i by omega]))
  apply (add_le_add (z 0) (z 1)).trans
  rw [Nat.add_zero,←mul_add,misma_suma (vector a) u (by decide : 1%2=1)]
  unfold coef
  exact le_of_eq (by ring)

end
end Visitas

#print axioms Visitas.media_matriz
#print axioms Visitas.media_intervalo
