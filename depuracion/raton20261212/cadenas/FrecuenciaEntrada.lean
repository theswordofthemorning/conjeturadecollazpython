/- Desigualdad finita para la fracción armónica de impares. El parámetro
   c se puede elegir después de conocer la lectura. -/
import MediaEntrada
namespace Camaleonas.Entradas
open Salidas Huecos Repeticiones Finset Real
variable {b n x : ℕ} {S : Finset Parte} {c : ℝ}

theorem pesos_usados (b : ℕ) (p : Parte) : usado (w b) p=solape b p := by
  simp [usado,solape,masa,suma,w,add_assoc]

noncomputable def sumaCuadrados (b : ℕ) (S : Finset Parte) :=
  ∑ p ∈ S, (solape b p)^2

theorem cuenta_media (hb : 0<b) (hx : x<2^b) (hl : Lectura x n S) (ha : Abierta x S)
    (c : ℝ) :
    (2+beta)*sumaCuadrados b S + dispersion x b n c + extremo x (w b) n ≤
      2*(1+beta-c)*area x (w b) n+c^2*masa b n+2*(1+beta)*beta+2 := by
  have hp := partida (w_mono hb) (fun i => (w_pos hb i).le) hl ha
  simp_rw [pesos_usados] at hp
  have ht := mul_le_mul_of_nonneg_left (w_dos hb n)
    (show 0≤(1+beta)*beta by have := beta_pos; positivity)
  unfold sumaCuadrados
  linarith only [variacion hb hx n c,hp,ht,(frontera hb hx).1]

theorem frecuencia (hb : 0<b) (hx : 0<x) (hx' : x<2^b) (hd : Distintos x n)
    (hl : Lectura x n S) (ha : Abierta x S) (hc : c≤1+beta) :
    (2+beta)*sumaCuadrados b S + dispersion x b n c + extremo x (w b) n ≤
      2*(1+beta-c)*((1+beta)*impares x b n-masa b n+5)+c^2*masa b n+2*(1+beta)*beta+2 := by
  have hu := mul_le_mul_of_nonneg_left (media hx hx' hb hd) (show 0≤2*(1+beta-c) by linarith)
  linarith only [cuenta_media hb hx' hl ha c,hu]

theorem solo_pesos (hb : 0<b) (hx : 0<x) (hx' : x<2^b) (hd : Distintos x n)
    (hl : Lectura x n S) (ha : Abierta x S) (hc : c≤1+beta) :
    (2+beta)*(∑ p ∈ S, solape b p)^2 ≤ (S.card:ℝ)*
      (2*(1+beta-c)*((1+beta)*impares x b n-masa b n+5)+c^2*masa b n+2*(1+beta)*beta+2) := by
  have hv := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (solape b)
  simp at hv
  have hr := mul_le_mul_of_nonneg_left hv (show 0≤2+beta by linarith [beta_pos])
  have hp := frecuencia hb hx hx' hd hl ha hc
  have ht : 0≤dispersion x b n c :=
    sum_nonneg (fun t _ => mul_nonneg (sq_nonneg _) (w_pos hb _).le)
  have he : 0≤extremo x (w b) n := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine hr.trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold sumaCuadrados at hp
  linarith only [ht,he,hp]

#check solo_pesos
#print axioms pesos_usados
#print axioms cuenta_media
#print axioms frecuencia
#print axioms solo_pesos
end Camaleonas.Entradas
