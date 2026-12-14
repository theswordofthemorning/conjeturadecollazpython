/- Se absorbe el coste en bits de la fase rotada en función del
   número de intervalos, también si el ancho crece con el período. -/
import GirarIntervalos
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset PasoGiro

theorem ciclos (hs : Concentracion) (hR : CotaRhin) (a : ℕ) (ha : 0<a) :
    ∃ E : ℕ, ∀ {n x h L : ℕ} {I : Finset ℕ},
      CicloPropio n x → 0<h → h<n → 0<L →
      Cubre (Distinta x (iterar h x)) n L I →
      a*(n/L).log2 ≤ I.card+E := by
  let r := 6*(2*a)
  have hr : 0<r := by unfold r; omega
  obtain ⟨C,hC,hp⟩ := prefijo hs r
  refine ⟨82+2*a*((17*(16*r+C)).log2+1),?_⟩
  intro n x h L I hc hh hu hL he
  let S := 2*I.card+82
  have hl : 82≤S*L := (show 82≤S by unfold S; omega).trans (Nat.le_mul_of_pos_right _ hL)
  have hv := (cuenta he).trans (Nat.mul_le_mul_right L (show I.card≤S by unfold S; omega))
  obtain ⟨i,hi,hx,hy⟩ := altura_giro hR hc hh hu hv hl
  have hf := hc.rotacion hh hu
  obtain ⟨J,hJ,hd⟩ := girar hf hi he
  have hg := (girar_sin_tope hf i).1
  have hq := longitud hp hC hr (iterado_positivo hc.positivo i)
    (iterado_positivo (iterado_positivo hc.positivo h) i) hx hy
    (by rw [hg.vuelta,vuelta_rotada hg]; exact hg.distinta)
    hL hd (show J.card≤S by unfold S; omega)
  rw [←mul_assoc 16,←add_mul] at hq
  have ht : 16*S+C≤(16*r+C)*(S/r+1) := by
    have he' : S≤r*(S/r+1) := by
      rw [Nat.mul_succ]
      have := Nat.div_add_mod S r
      have := Nat.mod_lt S hr
      omega
    rw [add_mul,mul_assoc 16]
    exact Nat.add_le_add (Nat.mul_le_mul_left 16 he')
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hm := absorber (show 0<2*a by omega) (dividir_ancho hL hq) ht
  rw [mul_assoc 2 a] at hm
  unfold S at hm
  omega

#check ciclos
#print axioms ciclos
end Camaleonas.Intervalos
