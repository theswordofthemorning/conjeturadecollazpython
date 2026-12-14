/- Hasta una décima parte de cada mitad puede quedar dentro de los intervalos. -/
import IntervalosRangos
namespace Camaleonas
open Salidas TresUnos CadenaDeCortes

def Cerca (D j x : Nat) :=
  ∃ m L, m≤D ∧ 10*L≤j/2 ∧ Cubre x (iterar (j/2) x) (j/2) m L

theorem intervalos_brecha {h x y D K m L : Nat} (he : Insumo D K)
    (ht : Distintas h x y) (hc : Cubre x y h m L) (hm : m≤D) :
    2^(29*h) ≤ K*2^(96*L)*brecha x y^30 := by
  obtain ⟨xs,hs,_,hp,hl,hz⟩ := expresar_intervalos ht hc (Nat.le_refl _)
  have ha := precio_total he (by omega) hs (by omega) hz
  have hb : 2^(29*h) ≤ K*(precio xs)^30 := by
    apply (Nat.pow_le_pow_iff_left (n:=4*(1+2*D)) (by omega)).mp
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_right_comm 29,
      ←Nat.mul_assoc,←Nat.mul_assoc]
    rw [show 120*(1+2*D)-4*(1+2*D)=29*4*(1+2*D) by omega] at ha
    exact Nat.le_trans ha (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right he.1 (by omega)))
  apply Nat.le_trans hb
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 30))
  rw [Nat.mul_pow,←Nat.pow_mul,show 2*L*30=60*L by omega,Nat.pow_mul 3 60,
    Nat.pow_mul 2 96,Nat.mul_assoc K ((2^96)^L),Nat.mul_comm (brecha x y ^ 30)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))

theorem margen_decima {h M x L K : Nat} (hl : 10*L≤h) (hk : K*2^50<2^h)
    (hm : M^6≤2^(7*h+6*L+4)) (ht : 2^(59*h)≤K*2^(96*L)*(M*x+3^h)^30) :
    2^(11*h) ≤ K*2^50*x^30 := by
  rcases alternativas hm ht with ha|ha
  · apply Nat.le_of_mul_le_mul_left (c:=2^(126*L)) _ (Nat.pow_pos (by decide))
    rw [←Nat.pow_add]
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
      (show 126*L+11*h≤24*h by omega))
    apply Nat.le_trans ha
    rw [Nat.mul_assoc K,←Nat.pow_add,
      show 96*L+(30+5*(6*L+4))=126*L+50 by omega,Nat.pow_add 2 (126*L)]
    exact Nat.le_of_eq (by ac_rfl)
  · have hn := Nat.mul_lt_mul_of_pos_right hk (Nat.pow_pos (n:=96*L) (by decide : 0<2))
    rw [←Nat.pow_add] at hn
    have : K*2^50*2^(96*L) < K*2^(96*L)*2^30 :=
      Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) ha)
    rw [Nat.mul_right_comm] at this
    have := Nat.lt_of_mul_lt_mul_left this
    exact False.elim ((by decide : ¬2^50<2^30) this)

theorem tamano_decima {j x D K : Nat} (hx : 0<x) (hn : NivelDePeso j (peso j x))
    (he : Insumo D K) (hk : K*2^50<2^(j/2)) (hc : Cerca D j x) :
    2^(11*(j/2)) ≤ K*2^50*x^30 := by
  obtain ⟨m,L,hm,hl,hc⟩ := hc
  have hs := intervalos_brecha he (mitades_distintas hx hn) hc hm
  have ha := Nat.mul_le_mul_left (2^((j/2)*30)) hs
  rw [←Nat.pow_add,show j/2*30+29*(j/2)=59*(j/2) by omega,Nat.mul_left_comm,
      Nat.pow_mul 2 (j/2) 30,←Nat.mul_pow] at ha
  have hb := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (comparar_brecha (j/2) x) 30))
  exact margen_decima hl hk (maximo_mitad hn (numero_errores hc)) hb

#print axioms intervalos_brecha
#print axioms margen_decima
#print axioms tamano_decima
end Camaleonas
