/- La equivalencia conserva sólo los perfiles baratos que pasan la división del numerador. -/
import FiltroMitades
namespace Camaleonas
open Salidas TresUnos

theorem bajo_filtro {u q d w c b e f k a y : Nat} (he : Escalon u q d w c b e f)
    (hk : 2≤k) (hp : Perfil u q d c b k a y) (hc : 3^(w*k)*y≤2^(d*k+4*k/5)) :
    PasaFiltro (u*k/2) (limite u*k) y := by
  have h₁ : 0<limite u*k := by cases he <;> simp [limite] <;> omega
  have h₂ : 2*(limite u*k)<u*k/2 := by cases he <;> simp [limite] <;> omega
  rw [filtro_por_palabras h₁ h₂]
  have ht := caja he hp hc
  have hd : ((y:Int)-iterar (u*k/2) y).natAbs < 2^(limite u*k) := by omega
  have hh : Centrado (u*k/2) ((y:Int)-iterar (u*k/2) y) := by
    have hu := Nat.pow_le_pow_right (by decide : 0<2)
      (show limite u*k+1≤u*k/2 by omega)
    rw [Nat.pow_succ'] at hu
    have hn : (0:Int)<2^(u*k/2) := Int.pow_pos (by decide)
    have hs : ((2:Int)^(u*k/2)).natAbs=2^(u*k/2) := by rw [Int.natAbs_pow]; rfl
    unfold Centrado
    omega
  rw [←unico_centro hh (show (2:Int)^(u*k/2) ∣
    ((y:Int)-iterar (u*k/2) y)-((y:Int)-iterar (u*k/2) y) by simp)]
  exact hd

structure Candidata (u q d w c b k a y : Nat) : Prop extends Perfil u q d c b k a y where
  corta : 3^(w*k)*y≤2^(d*k+4*k/5)
  filtro : PasaFiltro (u*k/2) (limite u*k) y
  pendiente : ¬ Resuelta (u*k) y

theorem candidata_de_perfil {u q d w c b e f k a y : Nat} (he : Escalon u q d w c b e f)
    (hk : 2≤k) (hp : Perfil u q d c b k a y) (hc : 3^(w*k)*y≤2^(d*k+4*k/5)) :
    Candidata u q d w c b k a y := by
  have hy : 0<y := by have := hp.unidad; omega
  exact ⟨hp,hc,bajo_filtro he hk hp hc,fun hh =>
    incompatible he hp.escala hc (debil_sin_perdida
      (resuelta_desde_uno (datos_escalon he).1 hp.escala hy hp.objetivo hh))⟩

def CrecenCandidatas :=
  ∀ A : Nat, ∃ K : Nat, ∀ u q d w c b e f k a y : Nat,
    Escalon u q d w c b e f → K≤k → Candidata u q d w c b k a y →
    2^a*A < 3^(peso a y)*y

theorem equivalente_candidatas : Universal ↔ CrecenCandidatas := by
  constructor
  · intro hu A
    obtain ⟨K,hk⟩ := crecimiento_necesario hu A
    exact ⟨K,fun _ _ _ _ _ _ _ _ _ _ _ he ht hp => hk _ _ _ _ _ _ _ _ _ _ _ he ht hp.toPerfil⟩
  intro hc
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,u,q,d,w,c,b,e,f,_,_,he,hs⟩ := testigos_fijos hn
  obtain ⟨K,hk⟩ := hc x
  obtain ⟨k,a,y,ht,hp,hy,hl⟩ := hs (K+2)
  have ha := hk _ _ _ _ _ _ _ _ k a y he (by omega) (candidata_de_perfil he (by omega) hp hl)
  have hb := (Dirigir.producto a y).1
  rw [hy] at hb
  exact Nat.not_lt_of_le hb ha

theorem basta_con_filtro (h : ∃ K : Nat, ∀ u q d w c b e f k a y : Nat,
    Escalon u q d w c b e f → K≤k → Perfil u q d c b k a y →
    PasaFiltro (u*k/2) (limite u*k) y → ¬ Resuelta (u*k) y → Debil u q k y) :
    Universal := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,u,q,d,w,c,b,e,f,_,_,he,hs⟩ := testigos_fijos hn
  obtain ⟨K,hk⟩ := h
  obtain ⟨k,a,y,ht,hp,_,hc⟩ := hs (K+2)
  have hy := candidata_de_perfil he (by omega) hp hc
  exact incompatible he hp.escala hc (hk _ _ _ _ _ _ _ _ k a y he (by omega) hp hy.filtro hy.pendiente)

#print axioms bajo_filtro
#print axioms equivalente_candidatas
#print axioms basta_con_filtro
end Camaleonas
